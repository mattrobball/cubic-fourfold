module

public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Composition
public import StacksFrontier.AlgebraicGeometry.Chow.SmoothChowCohomology
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.ChowCohomologyOverFieldUnconditional
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ExcessIntersection

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]
local notation "C₀" => fieldChowSituation K
local notation "G₀" => gysinSystemOfInvertible C₀

/-- Evaluation on the field fundamental class is surjective even before
identifying the pullback with the original scheme. -/
theorem capBaseSurjective {X : Scheme.{0}} (s : X ⟶ (C₀).S) [LocallyOfFiniteType s]
    (f : X ⟶ (C₀).S) [LocallyOfFiniteType f] (hf : f ≫ 𝟙 (C₀).S = s) (p : ℤ)
    (z : chowGroup C₀ (pullback.fst f (𝟙 (C₀).S) ≫ s) (0 - p)) :
    ∃ c : BivariantClass C₀ G₀ s (𝟙 (C₀).S) f hf p, c.cap (𝟙 (C₀).S) 0 (baseFundamentalClass C₀) = z := by
  have e : f = s := (Category.comp_id f).symm.trans hf
  subst f
  obtain ⟨c,h⟩ := (bivariantToBaseEval_bijective_of_field s p).2 (chowGroupBaseUnitCollapse C₀ s p z)
  exact ⟨c, (chowGroupBaseUnitCollapse C₀ s p).injective h⟩

/-- Over a smooth scheme, every integral class on the pullback against the
base identity is a cap with the fundamental class of that test scheme. -/
theorem capSmoothSurjective {X Y : Scheme.{0}} (s : X ⟶ (C₀).S) [LocallyOfFiniteType s]
    (t : Y ⟶ (C₀).S) [Smooth t] [LocallyOfFiniteType t]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ t = s)
    (n : ℕ) (ht : Stacks.AlgebraicGeometry.RelativeDimension t n) (p : ℤ)
    (z : chowGroup C₀ (pullback.fst f (pullback.fst t (𝟙 (C₀).S)) ≫ s) (0 + (n : ℤ) - p)) :
    ∃ c : BivariantClass C₀ G₀ s t f hf p,
      c.cap (pullback.fst t (𝟙 (C₀).S)) (0 + (n : ℤ))
        (fundamentalChowClass C₀ _ _) = z := by
  let j := (pullbackRightPullbackFstIso t (𝟙 (C₀).S) f).hom
  have hj := pullbackRightPullbackFstIso_hom_comp_fst_comp s f t (𝟙 (C₀).S)
  let y := chowPushforwardOfIso C₀ _ _ j hj (0 + (n : ℤ) - p) z
  have e : 0 + (n : ℤ) - p = 0 - (p - n) := by omega
  obtain ⟨a,ha⟩ := capBaseSurjective s (f ≫ t) ((Category.comp_id _).trans hf) (p - n)
    (chowGroupDegreeEquiv C₀ _ e y)
  obtain ⟨c,hc⟩ := (smoothShiftForward_bijective C₀ s t (𝟙 (C₀).S) f t hf
    (Category.comp_id _) n ht p).2 a
  subst a
  refine ⟨c, chowPushforwardOfIso_injective C₀ _ _ j hj _ ?_⟩
  have H := smoothShiftForward_cap C₀ s t (𝟙 (C₀).S) f t hf (Category.comp_id _) n ht p
    c (𝟙 (C₀).S) 0 (baseFundamentalClass C₀)
  rw [ha] at H
  unfold baseFundamentalClass at H
  rw [flatPullbackChow_fundamentalChowClass _ _ _ _ _ _ _ _ _
    (schemeDeltaDimension_fieldChowSituation_base K)] at H
  exact eq_of_heq (H.symm.trans (chowGroupDegreeEquiv_heq C₀ _ e y))

end HodgeAtoms.Stack
