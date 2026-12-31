module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.flasque_sections_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import Mathlib.Algebra.Category.Grp.EpiMono

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

universe u

namespace HodgeAtoms.Flasque

/-- A natural isomorphism of sheaves preserves and reflects flasqueness. -/
theorem isFlasqueSheaf_of_iso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {A : Type*} [Category* A] {F G : Sheaf J A} (e : F ≅ G) (hF : IsFlasqueSheaf F) :
    IsFlasqueSheaf G := by
  let e' : F.obj ≅ G.obj := (sheafToPresheaf J A).mapIso e
  refine (isFlasqueSheaf_iff _).2 ?_
  intro U V i
  have hnat := e'.hom.naturality i
  haveI : Epi (F.obj.map i) := hF.epi i
  haveI : IsIso (e'.hom.app V) := CategoryTheory.NatIso.hom_app_isIso e' V
  have hepi : Epi (F.obj.map i ≫ e'.hom.app V) := inferInstance
  rw [hnat] at hepi
  haveI : IsIso (e'.hom.app U) := CategoryTheory.NatIso.hom_app_isIso e' U
  exact (CategoryTheory.epi_comp_iff_of_epi (e'.hom.app U) (G.obj.map i)).mp hepi

/-- The module lift is isomorphic to the sheaf lift of the underlying presheaf. -/
noncomputable def nativeZariskiModuleLiftIsoSheafLift (X : Scheme.{u}) :
    nativeZariskiModuleLift X ≅ nativeZariskiSheafLift X :=
  Functor.isoWhiskerLeft (nativeZariskiSheafLift X)
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj)).counit)

/-- The underlying sheaf of the lift of an injective scheme module to the lifted
Zariski site is flasque. -/
theorem flasqueSheaf_nativeZariskiSheafLift_of_injective
    (X : Scheme.{u}) (M : X.Modules) [Injective M] :
    IsFlasqueSheaf ((SheafOfModules.toSheaf
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)).obj
        ((nativeZariskiSheafLift X).obj M)) := by
  refine (isFlasqueSheaf_iff _).2 ?_
  intro U V i
  rw [AddCommGrpCat.epi_iff_surjective]
  obtain ⟨ψ, φ, hsmul, hadd, hmap, hring⟩ := nativeZariskiPresheafLift_sections X M
  have hM : M.presheaf.IsFlasque := inferInstance
  have hsurj_native : Function.Surjective
      (M.presheaf.map (AsSmall.equiv.inverse.map i.unop).op) :=
    (AddCommGrpCat.epi_iff_surjective _).mp
      (hM.epi ((AsSmall.equiv.inverse.map i.unop).op))
  intro y
  obtain ⟨y0, hy0⟩ := (φ V).surjective y
  cases y0 with
  | up y1 =>
    obtain ⟨x0, hx0⟩ := hsurj_native y1
    refine ⟨φ U (ULift.up x0), ?_⟩
    rw [← hy0]
    change ((nativeZariskiPresheafLift X).obj M).map i (φ U (ULift.up x0)) =
      φ V (ULift.up y1)
    rw [hmap i x0]
    have hx0_val : M.val.map (AsSmall.equiv.inverse.map i.unop).op x0 = y1 := by
      have h : M.presheaf.map (AsSmall.equiv.inverse.map i.unop).op x0 =
          M.val.map (AsSmall.equiv.inverse.map i.unop).op x0 := rfl
      rw [← h]
      exact hx0
    exact congrArg (φ V) (congrArg ULift.up hx0_val)

/-- The underlying sheaf of the lift of an injective scheme module to the lifted
Zariski site is flasque, for the module lift. -/
theorem flasqueSheaf_nativeZariskiModuleLift_of_injective
    (X : Scheme.{u}) (M : X.Modules) [Injective M] :
    IsFlasqueSheaf ((SheafOfModules.toSheaf
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)).obj
        ((nativeZariskiModuleLift X).obj M)) := by
  have e := nativeZariskiModuleLiftIsoSheafLift X
  exact isFlasqueSheaf_of_iso
    (Functor.mapIso (SheafOfModules.toSheaf
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)) (e.app M).symm)
    (flasqueSheaf_nativeZariskiSheafLift_of_injective X M)

end HodgeAtoms.Flasque
