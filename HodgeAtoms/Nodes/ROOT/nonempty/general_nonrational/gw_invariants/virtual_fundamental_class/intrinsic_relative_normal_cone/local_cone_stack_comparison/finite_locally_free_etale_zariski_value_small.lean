module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import Mathlib.Algebra.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The Zariski fibre of a finite locally free étale module sheaf over an
open is the universe lift of a small module. -/
@[blueprint "finite_locally_free_etale_zariski_value_small"]
theorem finiteLocallyFreeEtaleZariskiValueSmall {P : Scheme.{u}}
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) M)
    (U : P.Opens) :
    ∃ S₀ : ModuleCat.{u} (P.ringCatSheaf.obj.obj (op U)),
      Nonempty ((ModuleCat.uliftFunctor.{u + 1, u}
        (P.ringCatSheaf.obj.obj (op U))).obj S₀ ≅
        (schemeEtaleZariskiModulePresheaf P M).obj (op U)) := by
  -- Work with the underlying abelian sheaf so that restrictions need no scalar transport.
  have smallSections (F : TopCat.Sheaf AddCommGrpCat.{u + 1} P)
      (hfin : ∀ W : P.Opens, IsAffineOpen W → Small.{u} (F.obj.obj (op W))) :
      Small.{u} (F.obj.obj (op U)) := by
    choose V hV hx hsub using fun x : U =>
      exists_isAffineOpen_mem_and_subset (X := P) (U := U) x.property
    let i : ∀ x : U, V x ⟶ U := fun x => homOfLE (hsub x)
    have cover : U ≤ iSup V := by
      intro x h
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩
    have : ∀ x : U, Small.{u} (F.obj.obj (op (V x))) := fun x => hfin _ (hV x)
    let res : F.obj.obj (op U) → ∀ x : U, F.obj.obj (op (V x)) :=
      fun a x => F.obj.map (i x).op a
    have hinj : Function.Injective res := by
      intro a b h
      apply F.eq_of_locally_eq' V U i cover a b
      intro x
      exact congrFun h x
    exact small_of_injective hinj
  have shrinkModule (R : RingCat.{u}) (N : ModuleCat.{u + 1} R) [Small.{u} N] :
      ∃ S : ModuleCat.{u} R, Nonempty ((ModuleCat.uliftFunctor.{u + 1, u} R).obj S ≅ N) := by
    let e : ULift.{u + 1} (Shrink.{u} N) ≃ₗ[R] N :=
      ULift.moduleEquiv.trans (Shrink.linearEquiv R N)
    refine ⟨ModuleCat.of R (Shrink.{u} N), ?_⟩
    rw [ModuleCat.uliftFunctor_obj]
    exact ⟨e.toModuleIso⟩
  let Z := schemeEtaleZariskiModulePresheaf P M
  have : Small.{u} (Z.obj (op U)) := by
    refine smallSections ⟨Z.presheaf, schemeEtaleZariskiModulePresheaf_isSheaf M⟩ ?_
    intro W hW
    have : Module.Finite (P.ringCatSheaf.obj.obj (op W)) (Z.obj (op W)) :=
      (etaleAffineSectionsFiniteProjective hM W hW).1
    exact Module.Finite.small (P.ringCatSheaf.obj.obj (op W)) (Z.obj (op W))
  exact shrinkModule _ (Z.obj (op U))

end HodgeAtoms.Stack
