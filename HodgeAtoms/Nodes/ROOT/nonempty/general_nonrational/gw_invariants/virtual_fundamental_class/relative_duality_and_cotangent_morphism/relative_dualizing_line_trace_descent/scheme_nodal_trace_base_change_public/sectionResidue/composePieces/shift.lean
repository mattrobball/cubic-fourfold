module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.commShiftGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pushforward_base_change_shift.api
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback derivedPushforwardCompIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The shift by one of a composite along two morphisms is the composite of the shifts. -/
theorem shiftedPushforwardMap_comp {Z C P : Scheme.{u}} (s : Z ⟶ C) (i : C ⟶ P) (σ : Z ⟶ P)
    (hσ : s ≫ i = σ) {O : Z.Modules} {L : C.Modules} {T : P.Modules} {a a' b b' d d' : ℤ}
    (ha : 1 + a' = a) (hb : 1 + b' = b) (hd : 1 + d' = d)
    (ρ : R[s].obj ((D[Z, a]).obj O) ⟶ (D[C, b]).obj L)
    (κ : R[i].obj ((D[C, b]).obj L) ⟶ (D[P, d]).obj T) :
    shiftedPushforwardMap σ ha hd ((derivedPushforwardCompIso σ s i hσ).hom.app _ ≫ R[i].map ρ ≫ κ) =
      (derivedPushforwardCompIso σ s i hσ).hom.app _ ≫ R[i].map (shiftedPushforwardMap s ha hb ρ) ≫
        shiftedPushforwardMap i hb hd κ := by
  have hcComm := derivedPushforwardCompIso_commShift_gen σ s i hσ
  have hshift_c := congrArg (fun τ => τ.app ((D[Z, a]).obj O)) (hcComm.shift_comm (1 : ℤ))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app] at hshift_c
  rw [HodgeAtoms.rightDerivedPushforward_commShiftIso_eq_stacks σ 1] at hshift_c
  rw [HodgeAtoms.rightDerivedPushforward_commShiftIso_eq_stacks s 1,
    HodgeAtoms.rightDerivedPushforward_commShiftIso_eq_stacks i 1] at hshift_c
  have hcnat := (derivedPushforwardCompIso σ s i hσ).hom.naturality
    (((DerivedCategory.singleFunctors Z.Modules).shiftIso 1 a' a ha).inv.app O)
  simp only [Functor.comp_map] at hcnat
  have hnat_u := (R[i].commShiftIso (1 : ℤ)).hom.naturality ρ
  simp only [Functor.comp_map] at hnat_u
  have hcancel :
      R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 b' b hb).hom.app L) ≫
        R[i].map (((DerivedCategory.singleFunctors C.Modules).shiftIso 1 b' b hb).inv.app L) =
          𝟙 _ := by
    rw [← Functor.map_comp,
      Iso.hom_inv_id_app ((DerivedCategory.singleFunctors C.Modules).shiftIso 1 b' b hb) L]
    exact CategoryTheory.Functor.map_id R[i] _
  simp only [shiftedPushforwardMap_eq, Functor.map_comp, Category.assoc]
  dsimp only [DerivedCategory.singleFunctor] at hshift_c hcnat hnat_u ⊢
  simp only [Functor.comp_obj] at hcnat ⊢
  have hid : R[i].map (ρ⟦1⟧') ≫
      𝟙 (R[i].obj (((DerivedCategory.singleFunctors C.Modules).functor b ⋙
        shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).obj L)) =
      R[i].map (ρ⟦1⟧') := Category.comp_id _
  slice_lhs 2 3 => rw [hshift_c]
  slice_lhs 1 2 => rw [hcnat]
  slice_rhs 5 6 => rw [hcancel]
  slice_rhs 4 5 => rw [hid]
  slice_rhs 4 5 => rw [hnat_u]
  simp only [Category.assoc]

end HodgeAtoms
