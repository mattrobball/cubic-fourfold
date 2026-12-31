module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Algebra.Category.ModuleCat.Algebra

public section

open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- For a map between compact connected manifolds, changing the homological orientations
rescales the rational Gysin maps by one nonzero scalar in all degrees. -/
@[blueprint "signed_self_intersection_orientation_comparison"]
theorem rationalGysin_orientation_comparison
    (nD nB : ℕ) (D B : Type) [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ConnectedSpace D] [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    (j : TopCat.of D ⟶ TopCat.of B)
    (chartD chartD' : ChartedSpace (Fin nD → ℝ) D)
    (chartB chartB' : ChartedSpace (Fin nB → ℝ) B)
    (oD : @TauCeti.HomologicalOrientation D _ _ _ _ _ _ chartD nD)
    (oD' : @TauCeti.HomologicalOrientation D _ _ _ _ _ _ chartD' nD)
    (oB : @TauCeti.HomologicalOrientation B _ _ _ _ _ _ chartB nB)
    (oB' : @TauCeti.HomologicalOrientation B _ _ _ _ _ _ chartB' nB) :
    ∃ u : ℚ, u ≠ 0 ∧ ∀ m : ℤ,
      @complexOrientedGysinPushforward ℚ _ nD nB D B _ _ chartD _ _ _ chartB _
        oD oB j m =
      u • @complexOrientedGysinPushforward ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
        oD' oB' j m := by
  have hD : ∃ c : ℚ, c ≠ 0 ∧
      @coefficientFundamentalClass ℚ _ nD D _ _ chartD _ oD =
        c • @coefficientFundamentalClass ℚ _ nD D _ _ chartD' _ oD' := by
    have hFund :
        @TauCeti.HomologicalOrientation.fundamentalClass D (Fin nD → ℝ)
          _ _ _ _ _ chartD' nD oD' (Module.finrank_fin_fun ℝ) _ =
          @TauCeti.HomologicalOrientation.fundamentalClass D (Fin nD → ℝ)
            _ _ _ _ _ chartD nD oD (Module.finrank_fin_fun ℝ) _ ∨
        @TauCeti.HomologicalOrientation.fundamentalClass D (Fin nD → ℝ)
          _ _ _ _ _ chartD' nD oD' (Module.finrank_fin_fun ℝ) _ =
          -@TauCeti.HomologicalOrientation.fundamentalClass D (Fin nD → ℝ)
            _ _ _ _ _ chartD nD oD (Module.finrank_fin_fun ℝ) _ := by
      exact (@TauCeti.HomologicalOrientation.isFundamentalClass_iff_eq_or_eq_neg
          D (Fin nD → ℝ) _ _ _ _ _ chartD nD oD (Module.finrank_fin_fun ℝ) _ _
          (@TauCeti.HomologicalOrientation.fundamentalClass D (Fin nD → ℝ)
            _ _ _ _ _ chartD' nD oD' (Module.finrank_fin_fun ℝ) _)).mp
        (@TauCeti.HomologicalOrientation.isFundamentalClass_fundamentalClass
          D (Fin nD → ℝ) _ _ _ _ _ chartD' nD oD' (Module.finrank_fin_fun ℝ) _)
    rcases hFund with h | h
    · refine ⟨1, by norm_num, ?_⟩
      simp only [coefficientFundamentalClass_value]
      rw [h]
      simp
    · refine ⟨-1, by norm_num, ?_⟩
      simp only [coefficientFundamentalClass_value]
      rw [h, map_neg, neg_one_smul]
      exact ((congrArg Neg.neg (map_neg
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of D) nD)
        _)).trans (neg_neg _)).symm
  have hB : ∃ c : ℚ, c ≠ 0 ∧
      @coefficientFundamentalClass ℚ _ nB B _ _ chartB _ oB =
        c • @coefficientFundamentalClass ℚ _ nB B _ _ chartB' _ oB' := by
    have hFund :
        @TauCeti.HomologicalOrientation.fundamentalClass B (Fin nB → ℝ)
          _ _ _ _ _ chartB' nB oB' (Module.finrank_fin_fun ℝ) _ =
          @TauCeti.HomologicalOrientation.fundamentalClass B (Fin nB → ℝ)
            _ _ _ _ _ chartB nB oB (Module.finrank_fin_fun ℝ) _ ∨
        @TauCeti.HomologicalOrientation.fundamentalClass B (Fin nB → ℝ)
          _ _ _ _ _ chartB' nB oB' (Module.finrank_fin_fun ℝ) _ =
          -@TauCeti.HomologicalOrientation.fundamentalClass B (Fin nB → ℝ)
            _ _ _ _ _ chartB nB oB (Module.finrank_fin_fun ℝ) _ := by
      exact (@TauCeti.HomologicalOrientation.isFundamentalClass_iff_eq_or_eq_neg
          B (Fin nB → ℝ) _ _ _ _ _ chartB nB oB (Module.finrank_fin_fun ℝ) _ _
          (@TauCeti.HomologicalOrientation.fundamentalClass B (Fin nB → ℝ)
            _ _ _ _ _ chartB' nB oB' (Module.finrank_fin_fun ℝ) _)).mp
        (@TauCeti.HomologicalOrientation.isFundamentalClass_fundamentalClass
          B (Fin nB → ℝ) _ _ _ _ _ chartB' nB oB' (Module.finrank_fin_fun ℝ) _)
    rcases hFund with h | h
    · refine ⟨1, by norm_num, ?_⟩
      simp only [coefficientFundamentalClass_value]
      rw [h]
      simp
    · refine ⟨-1, by norm_num, ?_⟩
      simp only [coefficientFundamentalClass_value]
      rw [h, map_neg, neg_one_smul]
      exact ((congrArg Neg.neg (map_neg
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 (TopCat.of B) nB)
        _)).trans (neg_neg _)).symm
  obtain ⟨a, ha, hD⟩ := hD
  obtain ⟨b, hb, hB⟩ := hB
  let u : ℚ := a / b
  have hu : u * b = a := by
    dsimp [u]
    exact div_mul_cancel₀ a hb
  have hu0 : u ≠ 0 := div_ne_zero ha hb
  have hNat (p t : ℕ) (hshift : p + nB = t + nD) (hp : p ≤ nD)
      (α : Cohomology ℚ (TopCat.of D) p) :
      @complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD _ _ _ chartB _
          oD oB j p t hshift α =
        u • @complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
          oD' oB' j p t hshift α := by
    let k := nD - p
    have hpk : p + k = nD := Nat.add_sub_cancel' hp
    have htk : t + k = nB := by dsimp [k]; omega
    have cast_smul_homology (X : TopCat) {i j : ℕ} (e : i = j) (r : ℚ)
        (x : Homology ℚ X i) :
        cast (congrArg (fun n => (Homology ℚ X n : Type)) e) (r • x) =
          r • cast (congrArg (fun n => (Homology ℚ X n : Type)) e) x := by
      cases e
      rfl
    have hcastD :
        cast (congrArg (fun i => (Homology ℚ (TopCat.of D) i : Type)) hpk.symm)
            (a • @coefficientFundamentalClass ℚ _ nD D _ _ chartD' _ oD') =
          a • cast (congrArg (fun i => (Homology ℚ (TopCat.of D) i : Type)) hpk.symm)
            (@coefficientFundamentalClass ℚ _ nD D _ _ chartD' _ oD') :=
      cast_smul_homology (TopCat.of D) hpk.symm a _
    have hcastB :
        cast (congrArg (fun i => (Homology ℚ (TopCat.of B) i : Type)) htk.symm)
            (b • @coefficientFundamentalClass ℚ _ nB B _ _ chartB' _ oB') =
          b • cast (congrArg (fun i => (Homology ℚ (TopCat.of B) i : Type)) htk.symm)
            (@coefficientFundamentalClass ℚ _ nB B _ _ chartB' _ oB') :=
      cast_smul_homology (TopCat.of B) htk.symm b _
    have hcapD :
        @capFundamentalClass ℚ _ nD D _ _ chartD _ oD p k hpk α =
          a • @capFundamentalClass ℚ _ nD D _ _ chartD' _ oD' p k hpk α := by
      simp only [capFundamentalClass]
      rw [hD, hcastD, map_smul]
      rfl
    have hcapB (β : Cohomology ℚ (TopCat.of B) t) :
        @capFundamentalClass ℚ _ nB B _ _ chartB _ oB t k htk β =
          b • @capFundamentalClass ℚ _ nB B _ _ chartB' _ oB' t k htk β := by
      simp only [capFundamentalClass]
      rw [hB, hcastB, map_smul]
      rfl
    apply (@capFundamentalClass_bijective ℚ _ nB B _ _ chartB _ oB t k htk).injective
    calc
      @capFundamentalClass ℚ _ nB B _ _ chartB _ oB t k htk
          (@complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD _ _ _ chartB _
            oD oB j p t hshift α) =
        homologyMap ℚ k j
          (@capFundamentalClass ℚ _ nD D _ _ chartD _ oD p k hpk α) := by
            simpa only [k] using
              (@complexOrientedGysinPushforwardNat_cap ℚ _ nD nB D B _ _ chartD _ _ _ chartB _
                oD oB j p t hshift hp α)
      _ = a • homologyMap ℚ k j
          (@capFundamentalClass ℚ _ nD D _ _ chartD' _ oD' p k hpk α) := by
            rw [hcapD]
            simp
      _ = u • (b • homologyMap ℚ k j
          (@capFundamentalClass ℚ _ nD D _ _ chartD' _ oD' p k hpk α)) := by
            rw [← hu]
            simp [smul_smul]
      _ = u • (b • @capFundamentalClass ℚ _ nB B _ _ chartB' _ oB' t k htk
          (@complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
            oD' oB' j p t hshift α)) := by
            exact congrArg (u • ·) <| congrArg (b • ·) <| by
              simpa only [k] using
                (@complexOrientedGysinPushforwardNat_cap ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
                  oD' oB' j p t hshift hp α).symm
      _ = u • (@capFundamentalClass ℚ _ nB B _ _ chartB _ oB t k htk
          (@complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
            oD' oB' j p t hshift α)) := by
            rw [hcapB]
      _ = @capFundamentalClass ℚ _ nB B _ _ chartB _ oB t k htk
          (u • @complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
            oD' oB' j p t hshift α) := by simp
  refine ⟨u, hu0, ?_⟩
  intro m
  by_cases hm : 0 ≤ m
  · by_cases ht : 0 ≤ m - ((nD : ℤ) - (nB : ℤ))
    · let p := m.toNat
      let t := (m - ((nD : ℤ) - (nB : ℤ))).toNat
      have hshift : p + nB = t + nD := by
        dsimp [p, t]
        omega
      have hdim : (nD : ℤ) ≤ m + nB := by omega
      by_cases hp : p ≤ nD
      · have hNatMap :
            @complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD _ _ _ chartB _
                oD oB j p t hshift =
              u • @complexOrientedGysinPushforwardNat ℚ _ nD nB D B _ _ chartD' _ _ _ chartB' _
                oD' oB' j p t hshift := by
          ext α
          exact hNat p t hshift hp α
        simp [complexOrientedGysinPushforward, hm, hdim, p, t, hNatMap,
          LinearMap.comp_smul, LinearMap.smul_comp]
      · ext α
        simp [complexOrientedGysinPushforward, complexOrientedGysinPushforwardNat,
          hm, hdim, hp, p]
    · have hdim : ¬ (nD : ℤ) ≤ m + nB := by omega
      ext α
      simp [complexOrientedGysinPushforward, hm, hdim]
  · ext α
    simp [complexOrientedGysinPushforward, hm]

end HodgeAtoms
