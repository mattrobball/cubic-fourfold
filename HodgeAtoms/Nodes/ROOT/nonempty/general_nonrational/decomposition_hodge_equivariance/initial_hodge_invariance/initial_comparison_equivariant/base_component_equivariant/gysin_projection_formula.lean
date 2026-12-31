module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection

public section

open CategoryTheory MonoidalCategory
open AlgebraicTopology.Singular

namespace HodgeAtoms

variable {K : Type} [Field K]

/-- Projection formula with the pulled-back class on the right, in any degree. -/
theorem bettiOrientedGysinPushforward_cup_right
    {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D]
    [CompactSpace D] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X]
    [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m q t : ℕ) (hshift : m + x = t + d)
    (c : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) q)
    (α : (TopCat.of D).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) m) :
    bettiOrientedGysinPushforward K d x D X oD oX j (m + q) (t + q)
        (by omega)
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom m q (m + q) rfl α
          (TopCat.singularCohomologyMap j q c)) =
      (TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom t q (t + q) rfl
        (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) c := by
  by_cases hm2 : m + q ≤ d
  · have hm : m ≤ d := by omega
    have hd : m + (d - m) = d := by omega
    have hx : t + (d - m) = x := by omega
    have hd2 : m + q + (d - (m + q)) = d := by omega
    have hx2 : t + q + (d - (m + q)) = x := by omega
    have hmid : q + (d - (m + q)) = d - m := by omega
    have cap_eq (a b : ℕ) (hs : a + x = b + d) (ha : a ≤ d)
        (u : (TopCat.of D).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) a) :
        ((TopCat.of X).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv
          (λ_ (𝟙_ (ModuleCat K))).hom b (d - a) x (by omega)
          (bettiOrientedGysinPushforward K d x D X oD oX j a b hs u)).hom
          (coefficientFundamentalClass K x X oX) =
        homologyMap K (d - a) j
          (((TopCat.of D).singularCap K (λ_ (𝟙_ (ModuleCat K))).inv
            (λ_ (𝟙_ (ModuleCat K))).hom a (d - a) d (by omega) u).hom
            (coefficientFundamentalClass K d D oD)) := by
      rw [tauCap_capFundamentalClass_modelFun, tauCap_capFundamentalClass_modelFun]
      have h : cohomologyModelFun K (TopCat.of X) b
          (bettiOrientedGysinPushforward K d x D X oD oX j a b hs u) =
          complexOrientedGysinPushforwardNat K d x D X oD oX j a b hs
            (cohomologyModelFun K (TopCat.of D) a u) :=
        bettiOrientedGysinPushforward_eq_nat K d x D X oD oX j a b hs u
      rw [h]
      exact complexOrientedGysinPushforwardNat_cap (R := K) d x D X oD oX j a b hs ha _
    apply (tauCap_capFundamentalClass_bijective (K := K) (M := X) (t + q)
      (d - (m + q)) hx2 oX).injective
    dsimp only
    rw [cap_eq (m + q) (t + q) (by omega) hm2]
    have hnat := congrArg (fun φ => φ.hom ((TopCat.singularCap (TopCat.of D) K
        (λ_ (𝟙_ (ModuleCat K))).inv (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD)))
      (TopCat.singularCap_naturality (X := TopCat.of D) (Y := TopCat.of X) j K
        (u := (λ_ (𝟙_ (ModuleCat K))).inv) (μ := (λ_ (𝟙_ (ModuleCat K))).hom)
        (p := q) (q := d - (m + q)) (n := d - m) hmid c)
    have hD := singularCap_assoc_field K (X := TopCat.of D) hd hmid α
      (TopCat.singularCohomologyMap j q c) (coefficientFundamentalClass K d D oD)
    have hX := singularCap_assoc_field K (X := TopCat.of X) hx hmid
      (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) c
      (coefficientFundamentalClass K x X oX)
    have hu : (λ_ (ModuleCat.of K K)).hom = (ρ_ (ModuleCat.of K K)).hom := unitors_equal
    rw [← hu] at hD hX
    rw [← unitors_equal]
    erw [← hD, ← hX, cap_eq m t hshift hm]
    exact hnat
  · have hz := cohomology_eq_zero_of_gt (K := K) (B := X) x (k := t + q) (by omega)
    exact (hz _).trans (hz _).symm

end HodgeAtoms
