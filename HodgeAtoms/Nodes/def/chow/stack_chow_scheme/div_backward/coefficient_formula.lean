module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.canonical_closure
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The divisor at the generic point of a closed integral subscheme of a scheme stack lifts
the pushforward of the scheme's principal cycle. -/
@[blueprint "coefficient_formula"]
theorem stackChowScheme_divBackward_coefficients (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    (n : ℤ) {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W] (i : W ⟶ U)
    [AlgebraicGeometry.IsClosedImmersion i]
    (hW : genericPoint W ∈ Chow.pointsOfDimension W (n + 1)) (r : W.functionFieldˣ) :
    let ξ := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
      (i (genericPoint W))
    ∃ f : (functionField (schemeStack U) ξ)ˣ,
      ∀ y : U, div (schemeStack U) ξ f (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y) =
        AlgebraicCycle.map i height height (AlgebraicCycle.div r) y := by
  intro ξ
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of k))
  let φ : U → StackPoints (schemeStack U) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)
  have hhomeo : IsHomeomorph φ := isHomeomorph_stackPointsOfScheme_id U
  let eHomeo : U ≃ₜ StackPoints (schemeStack U) := hhomeo.homeomorph
  let x : U := i (genericPoint W)
  have hξ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints (schemeStack U))) ξ = m ∧
      (m : ℤ) = n + 1 := by
    obtain ⟨m, hm, hmn⟩ := Chow.mem_pointsOfDimension.mp hW
    let _ : Preorder (StackPoints (schemeStack U)) :=
      specializationPreorder (StackPoints (schemeStack U))
    let eOrd : U ≃o StackPoints (schemeStack U) :=
      { toEquiv := eHomeo.toEquiv
        map_rel_iff' := by
          intro a b
          change eHomeo b ⤳ eHomeo a ↔ b ⤳ a
          rw [specializes_iff_mem_closure, specializes_iff_mem_closure]
          have hcl : closure ({eHomeo b} : Set (StackPoints (schemeStack U))) =
              eHomeo '' closure ({b} : Set U) := by
            rw [← Set.image_singleton, ← eHomeo.image_closure]
          rw [hcl, eHomeo.injective.mem_set_image] }
    have h1 : @height _ (specializationPreorder (StackPoints (schemeStack U))) ξ = height x :=
      Order.height_orderIso eOrd x
    refine ⟨m, ?_, hmn⟩
    rw [h1, i.height_apply_eq_height (genericPoint W), hm]
  obtain ⟨W', i', hInt', hNoeth', hCI', hW', hξi', hclosure', hξW', e', he'⟩ :=
    div_forward_canonical_closure k U n ξ hξ
  let Z : TopologicalSpace.Closeds U := ⟨closure {x}, isClosed_closure⟩
  have hrange_i : Set.range i = Z := by
    have hcl := i.isClosedEmbedding.closure_image_eq ({genericPoint W} : Set W)
    rw [Set.image_singleton, genericPoint_spec W, Set.image_univ] at hcl
    exact hcl.symm
  have hrange_i' : Set.range i' = Z := by
    have hcomp : ∀ w : W', StackPoints.ofScheme (schemeStackMap i') w = φ (i' w) := by
      intro w
      refine Quot.sound ⟨Spec (W'.residueField w),
        ⟨W'.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (i'.residueFieldMap w), ⟨eqToIso (ULift.ext (Discrete.ext (by
          change 𝟙 _ ≫ (W'.fromSpecResidueField w ≫ (𝟙 W' ≫ i')) =
            Spec.map (i'.residueFieldMap w) ≫ (U.fromSpecResidueField (i' w) ≫ 𝟙 U)
          simp)))⟩⟩
    apply hhomeo.injective.image_injective
    have h1 : φ '' Set.range i' = Set.range (StackPoints.ofScheme (schemeStackMap i')) := by
      rw [← Set.range_comp]
      congr 1
      ext w
      exact (hcomp w).symm
    rw [h1, ← hclosure']
    change closure {φ x} = φ '' closure {x}
    rw [hhomeo.image_closure, Set.image_singleton]
  let gW_hom : W ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    AlgebraicGeometry.IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι i
      (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hrange_i.le)
  have : IsIso gW_hom := Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal i hrange_i
  let gW'_hom : W' ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    AlgebraicGeometry.IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι i'
      (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i' hrange_i'.le)
  have : IsIso gW'_hom := Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal i' hrange_i'
  let g : W ≅ W' := asIso gW_hom ≪≫ (asIso gW'_hom).symm
  have hg_comp : g.hom ≫ i' = i := by
    have h1 : gW_hom ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = i :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    have h2 : gW'_hom ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = i' :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    change gW_hom ≫ inv gW'_hom ≫ i' = i
    rw [← h2, IsIso.inv_hom_id_assoc, h1]
  have hrange_eq : Set.range i' = Set.range i := hrange_i'.trans hrange_i.symm
  let r' : W'.functionFieldˣ :=
    Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap g.inv).hom.toMonoidHom r
  let f : (functionField (schemeStack U) ξ)ˣ := Units.map e'.toMonoidHom r'
  have hf_back : Units.map e'.symm.toMonoidHom f = r' := by
    ext
    exact e'.symm_apply_apply (r' : W'.functionField)
  refine ⟨f, fun y => ?_⟩
  rw [← div_forward_coeff_eq k U n ξ hξ f W' i' hW' hξi' hclosure' hξW' e' he' y, hf_back]
  by_cases hy : y ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hy
    have hiw : i w = i' (g.hom w) := by
      rw [← hg_comp, Scheme.Hom.comp_apply]
    rw [hiw, AlgebraicCycle.map_height_apply_of_isClosedImmersion i',
      ← hiw, AlgebraicCycle.map_height_apply_of_isClosedImmersion i,
      AlgebraicCycle.div_apply, AlgebraicCycle.div_apply]
    change W'.ord (AlgebraicGeometry.Scheme.Hom.functionFieldMap g.inv (r : W.functionField)) (g.hom w) =
      W.ord (r : W.functionField) w
    rw [Scheme.ord_functionFieldMap g.inv, ← Scheme.Hom.comp_apply g.hom g.inv, g.hom_inv_id]
    rfl
  · have hy' : y ∉ Set.range i' := by rwa [hrange_eq]
    rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range i' _ _ _ hy',
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range i _ _ _ hy]

end HodgeAtoms.Stack
