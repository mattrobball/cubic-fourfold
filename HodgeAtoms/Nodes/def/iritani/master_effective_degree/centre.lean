module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.over_tensor_is_pullback
import StacksFrontier.AlgebraicGeometry.FunctionField.ProductFunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.projective_space_is_projective_variety

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" =>
  Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
local notation "C[" X "," I "]" => masterBlowupCentre X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (n : ℕ) [SmoothOfRelativeDimension n X.over.hom]

/-- The centre of the master blowup, viewed in the product `X × ℙ¹`, is a smooth
connected closed subvariety. -/
theorem masterCentre_smoothConnected
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    SmoothConnectedClosedSubvariety (X.over ⊗ Pline).hom C[X.over, I].subschemeι
      (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) := by
  haveI : IsIntegral C[X.over, I].subscheme :=
    AlgebraicGeometry.IsIntegral.of_isIso g.centerIso.inv
  haveI : ConnectedSpace C[X.over, I].subscheme := by
    let h : C[X.over, I].subscheme ≃ₜ I.subscheme :=
      { toFun := g.centerIso.hom
        invFun := g.centerIso.inv
        left_inv := fun x => by
          rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
          rfl
        right_inv := fun x => by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
          rfl
        continuous_toFun := Scheme.Hom.continuous _
        continuous_invFun := Scheme.Hom.continuous _ }
    exact h.connectedSpace_iff.mpr inferInstance
  have hmap : C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom =
      g.centerIso.hom ≫ (I.subschemeι ≫ X.over.hom) := by
    have hleft : g.centerIso.hom ≫ I.subschemeι ≫
        (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2))).left = C[X.over, I].subschemeι :=
      g.centerIso_over
    have hcomp : (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2)) ≫ fst X.over Pline) = 𝟙 X.over := by
      simp
    have hsFst : (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2))).left ≫ (fst X.over Pline).left = 𝟙 X.scheme := by
      have hh := congrArg (fun hh : X.over ⟶ X.over => hh.left) hcomp
      simpa using hh
    calc C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X.over)
              (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                (0 : Fin 2))).left) ≫ (X.over ⊗ Pline).hom := by rw [hleft]
      _ = g.centerIso.hom ≫ I.subschemeι ≫
            ((CartesianMonoidalCategory.lift (𝟙 X.over)
              (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                (0 : Fin 2))).left ≫ (X.over ⊗ Pline).hom) := by
          simp only [Category.assoc]
      _ = g.centerIso.hom ≫ (I.subschemeι ≫ X.over.hom) := by
          have hfst : (CartesianMonoidalCategory.lift (𝟙 X.over)
                (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                  (0 : Fin 2))).left ≫ (X.over ⊗ Pline).hom = X.over.hom := by
            rw [← Over.w (fst X.over Pline), ← Category.assoc, hsFst]
            simp
          simp only [Category.assoc, hfst]
  haveI : Smooth (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) := by
    rw [hmap]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  haveI : IsIntegral X.scheme := X.isIntegral
  haveI : IsProjective X.over.hom := X.projective
  haveI : IsProjective (Pline).hom :=
    (HodgeAtoms.projectiveSpace_is_projective_variety 1).2
  haveI : IsIntegral (Pline).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  haveI : IsSeparated (X.over ⊗ Pline).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst X.over.hom (Pline).hom ≫ X.over.hom))
  haveI : LocallyOfFiniteType (X.over ⊗ Pline).hom :=
    inferInstanceAs (LocallyOfFiniteType
      (Limits.pullback.fst X.over.hom (Pline).hom ≫ X.over.hom))
  haveI : QuasiCompact (X.over ⊗ Pline).hom :=
    inferInstanceAs (QuasiCompact
      (Limits.pullback.fst X.over.hom (Pline).hom ≫ X.over.hom))
  haveI : FiniteType (X.over ⊗ Pline).hom := FiniteType.mk
  haveI : IsSeparated (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) := by
    rw [hmap]; infer_instance
  haveI : QuasiCompact (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) := by
    rw [hmap]; infer_instance
  haveI : FiniteType (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) :=
    FiniteType.mk
  haveI : IsIntegral (X.over ⊗ Pline).left :=
    AlgebraicGeometry.IsIntegral.of_isIso
      (HodgeAtoms.isPullback_overTensor X.over Pline).isoPullback.symm.hom
  exact SmoothConnectedClosedSubvariety.of_isClosedImmersion rfl

/-- The product `X × ℙ¹` of a variety of relative dimension `n` has relative
dimension `n + 1`. -/
theorem masterProduct_smoothOfRelativeDimension :
    SmoothOfRelativeDimension (n + 1) (X.over ⊗ Pline).hom := by
  haveI : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  rw [← Over.w (fst X.over Pline), Nat.add_comm n 1]
  haveI : SmoothOfRelativeDimension 1 (fst X.over Pline).left :=
    inferInstanceAs (SmoothOfRelativeDimension 1
      (Limits.pullback.fst X.over.hom (Pline).hom))
  infer_instance

/-- The centre of the master blowup has relative dimension `n - r` over the
complex numbers, where `n` is the relative dimension of `X`. -/
theorem masterCentre_smoothOfRelativeDimension (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    SmoothOfRelativeDimension (n - r)
      (C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom) := by
  have hclosed (z : I.subscheme) (hz : IsClosed ({z} : Set I.subscheme)) :
      ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧ m + r = n := by
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hzX : IsClosed ({I.subschemeι z} : Set X.scheme) := by
      simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
    have hcoX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
      TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.over.hom) hzX
    exact ⟨m, hm, Nat.cast_injective (hmr.trans hcoX)⟩
  have hZdim : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := by
    rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
    refine ⟨inferInstance, fun z hz => ?_⟩
    obtain ⟨m, hm, hmr⟩ := hclosed z hz
    have hmn : m = n - r := by omega
    rw [ringKrullDim_stalk_eq_coheight, ← hm, hmn]
    rfl
  have hmap : C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom =
      g.centerIso.hom ≫ (I.subschemeι ≫ X.over.hom) := by
    have hleft : g.centerIso.hom ≫ I.subschemeι ≫
        (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2))).left = C[X.over, I].subschemeι :=
      g.centerIso_over
    have hcomp : (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2)) ≫ fst X.over Pline) = 𝟙 X.over := by
      simp
    have hsFst : (CartesianMonoidalCategory.lift (𝟙 X.over)
          (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
            (0 : Fin 2))).left ≫ (fst X.over Pline).left = 𝟙 X.scheme := by
      have hh := congrArg (fun hh : X.over ⟶ X.over => hh.left) hcomp
      simpa using hh
    calc C[X.over, I].subschemeι ≫ (X.over ⊗ Pline).hom
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X.over)
              (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                (0 : Fin 2))).left) ≫ (X.over ⊗ Pline).hom := by rw [hleft]
      _ = g.centerIso.hom ≫ I.subschemeι ≫
            ((CartesianMonoidalCategory.lift (𝟙 X.over)
              (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                (0 : Fin 2))).left ≫ (X.over ⊗ Pline).hom) := by
          simp only [Category.assoc]
      _ = g.centerIso.hom ≫ (I.subschemeι ≫ X.over.hom) := by
          have hfst : (CartesianMonoidalCategory.lift (𝟙 X.over)
                (toUnit X.over ≫ scalingActionEndpoint (B := Spec (CommRingCat.of ℂ))
                  (0 : Fin 2))).left ≫ (X.over ⊗ Pline).hom = X.over.hom := by
            rw [← Over.w (fst X.over Pline), ← Category.assoc, hsFst]
            simp
          simp only [Category.assoc, hfst]
  rw [hmap]
  haveI : SmoothOfRelativeDimension 0 g.centerIso.hom := inferInstance
  haveI : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom) := hZdim
  have hcomp := smoothOfRelativeDimension_comp 0 (n - r) g.centerIso.hom
    (I.subschemeι ≫ X.over.hom)
  simpa using hcomp

end HodgeAtoms
