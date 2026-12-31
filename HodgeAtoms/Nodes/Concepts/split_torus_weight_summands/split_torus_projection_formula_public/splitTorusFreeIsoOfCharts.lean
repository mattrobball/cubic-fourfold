module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusSingleChartIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeConstSheafification
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- A family of global sections indexed by the characters which is the family of Laurent
monomials on every affine étale chart is a basis: the map out of the free module is an
isomorphism. -/
@[blueprint "split_torus_free_iso_of_charts"]
theorem splitTorusFreeIsoOfCharts {S : Scheme.{u}} (r : ℕ) (Y : StackOver S)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))
    (σ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) → N.sections)
    (hσ : ∀ V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor, IsAffineEtaleObject V →
      ∃ (U : Scheme.{u}) (_ : IsAffine U) (_ : V.V ≅ AlgSpace.ofScheme.obj U) (f : U ⟶ S)
        (ρ : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V) ≃+*
          Γ(U, ⊤))
        (E : N.val.obj (op V) ≃+
          Scheme.Γ.obj (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f))),
        (∀ (a : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V))
            (x : N.val.obj (op V)),
          E (a • x) = (Scheme.Γ.map
            (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op) (ρ a) * E x) ∧
        ∀ i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)),
          E ((σ i).eval (op V)) =
            (Scheme.Γ.map (pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op)
              (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j))) :
    IsIso (N.freeHomEquiv.symm σ) := by
  have hcomp : ∀ V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor,
      IsAffineEtaleObject V →
      IsIso (((PresheafOfModules.toPresheaf
        (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
          (Stacks.PresheafOfModules.freeConstDesc σ)).app (op V)) := by
    intro V hV
    obtain ⟨U, hUaff, _hrepr, f, ρ, E, hsmul, hmon⟩ := hσ V hV
    have := hUaff
    exact splitTorusSingleChartIso f Y hsmul hmon
  have hinj := Stacks.Sites.isLocallyInjective_of_isIso_app
    (affineEtale_coversByProperty Y.X.toSchPseudofunctor)
    ((PresheafOfModules.toPresheaf
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
        (Stacks.PresheafOfModules.freeConstDesc σ)) hcomp
  have hsurj := Stacks.Sites.isLocallySurjective_of_isIso_app
    (affineEtale_coversByProperty Y.X.toSchPseudofunctor)
    ((PresheafOfModules.toPresheaf
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj).map
        (Stacks.PresheafOfModules.freeConstDesc σ)) hcomp
  exact Stacks.SheafOfModules.isIso_freeHomEquiv_symm_of_isLocallyBijective σ hinj hsurj

end HodgeAtoms
