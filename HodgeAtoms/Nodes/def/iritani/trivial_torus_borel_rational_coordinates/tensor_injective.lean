module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_component
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  [ContinuousSMul (Bool → ℂˣ) Y]
  (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)
  [∀ j : ℕ, Module.Finite ℚ (Cohomology ℚ (TopCat.of Y) j : Type)]

/-- A cast class is zero only if the class is zero. -/
theorem cast_eq_zero_stageCoh {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : stageCoh (TopCat.of Y) d₁)
    (hx : cast (congrArg (stageCoh (TopCat.of Y)) h) x = 0) : x = 0 := by
  subst h
  exact hx

/-- Every tensor is a finite sum of grouped terms, with coefficient tensors
vanishing outside the finite support. -/
theorem exists_grouped (t : MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ) :
    ∃ (S : Finset (ℕ × ℕ × ℕ)) (γ : ∀ i j f : ℕ, ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f),
      t = ∑ T ∈ S, groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2) ∧
      ∀ i j f : ℕ, (i, j, f) ∉ S → γ i j f = 0 := by
  classical
  obtain ⟨S₀, hS₀⟩ := TensorProduct.exists_finset (R := ℚ) t
  have hexp : ∀ x : MvPolynomial Bool ℂ × OrdinaryCohomologyRing Y ℚ,
      x.1 ⊗ₜ[ℚ] x.2 = ∑ d ∈ x.1.support, ∑ f ∈ x.2.support,
        groupTerm Y (d true) (d false) f (x.1.coeff d ⊗ₜ[ℚ] x.2 f) := by
    intro x
    have hp : x.1 = ∑ d ∈ x.1.support,
        MvPolynomial.C (x.1.coeff d) * monomialB (d true) (d false) := by
      calc x.1 = ∑ d ∈ x.1.support, MvPolynomial.monomial d (x.1.coeff d) :=
            MvPolynomial.as_sum x.1
        _ = ∑ d ∈ x.1.support,
              MvPolynomial.C (x.1.coeff d) * monomialB (d true) (d false) :=
            Finset.sum_congr rfl fun d _ =>
              MvPolynomial.monomial_eq.trans
                (congrArg (MvPolynomial.C (x.1.coeff d) * ·)
                  ((Finsupp.prod_fintype d _ (fun i => pow_zero (MvPolynomial.X i))).trans
                    ((Fintype.prod_bool _).trans (monomialB_eq (d true) (d false)).symm)))
    have ha : x.2 = ∑ f ∈ x.2.support,
        DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f (x.2 f) := by
      have h1 := DFinsupp.sum_of_support_subset (Finset.Subset.refl (x.2.support))
        (g := fun f a => DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f a)
        (fun f _ => DFinsupp.single_zero f)
      exact DFinsupp.sum_single.symm.trans h1
    calc x.1 ⊗ₜ[ℚ] x.2 =
        (∑ d ∈ x.1.support, MvPolynomial.C (x.1.coeff d) * monomialB (d true) (d false)) ⊗ₜ[ℚ]
          (∑ f ∈ x.2.support, DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f (x.2 f)) :=
        congrArg₂ (fun a b => a ⊗ₜ[ℚ] b) hp ha
      _ = ∑ d ∈ x.1.support, (MvPolynomial.C (x.1.coeff d) * monomialB (d true) (d false)) ⊗ₜ[ℚ]
            (∑ f ∈ x.2.support, DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f (x.2 f)) :=
          TensorProduct.sum_tmul _ _ _
      _ = ∑ d ∈ x.1.support, ∑ f ∈ x.2.support,
            (MvPolynomial.C (x.1.coeff d) * monomialB (d true) (d false)) ⊗ₜ[ℚ]
              DirectSum.of (fun t => ratCoh (TopCat.of Y) t) f (x.2 f) :=
          Finset.sum_congr rfl fun d _ => TensorProduct.tmul_sum _ _ _
      _ = ∑ d ∈ x.1.support, ∑ f ∈ x.2.support,
            groupTerm Y (d true) (d false) f (x.1.coeff d ⊗ₜ[ℚ] x.2 f) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
            rw [groupTerm_tmul]
            congr 1
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  set φ : (Σ x : MvPolynomial Bool ℂ × OrdinaryCohomologyRing Y ℚ, (Bool →₀ ℕ) × ℕ) →
      ℕ × ℕ × ℕ :=
    fun q => (q.2.1 true, q.2.1 false, q.2.2) with hφ
  set Sbig := S₀.sigma (fun x => x.1.support ×ˢ x.2.support) with hSbig
  refine ⟨Sbig.image φ, fun i j f => ∑ q ∈ Sbig,
    if h : φ q = (i, j, f) then
      cast (congrArg (fun f => ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f)
        (congrArg Prod.snd (congrArg Prod.snd h)))
        ((q.1.1).coeff q.2.1 ⊗ₜ[ℚ] q.1.2 q.2.2)
    else 0, ?_, ?_⟩
  · calc t = ∑ x ∈ S₀, x.1 ⊗ₜ[ℚ] x.2 := hS₀
      _ = ∑ x ∈ S₀, ∑ d ∈ x.1.support, ∑ f ∈ x.2.support,
            groupTerm Y (d true) (d false) f ((x.1).coeff d ⊗ₜ[ℚ] x.2 f) :=
          Finset.sum_congr rfl fun x _ => hexp x
      _ = ∑ q ∈ Sbig, groupTerm Y (φ q).1 (φ q).2.1 (φ q).2.2
            ((q.1.1).coeff q.2.1 ⊗ₜ[ℚ] q.1.2 q.2.2) := by
          rw [hSbig, Finset.sum_sigma]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_product]
      _ = ∑ T ∈ Sbig.image φ, groupTerm Y T.1 T.2.1 T.2.2
            (∑ q ∈ Sbig, if h : φ q = (T.1, T.2.1, T.2.2) then
              cast (congrArg (fun f => ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f)
                (congrArg Prod.snd (congrArg Prod.snd h)))
                ((q.1.1).coeff q.2.1 ⊗ₜ[ℚ] q.1.2 q.2.2)
            else 0) := by
          have hmaps : ∀ q ∈ Sbig, φ q ∈ Sbig.image φ :=
            fun q hq => Finset.mem_image_of_mem φ hq
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply Finset.sum_congr rfl
          intro T _
          rw [groupTerm_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro q _
          by_cases h : φ q = T
          · rw [if_pos h, dif_pos h]
            subst h
            rfl
          · rw [if_neg h, dif_neg h, groupTerm_zero]
  · intro i j f hmem
    show (∑ q ∈ Sbig, if h : φ q = (i, j, f) then
        cast (congrArg (fun f => ℂ ⊗[ℚ] ratCoh (TopCat.of Y) f)
          (congrArg Prod.snd (congrArg Prod.snd h)))
          ((q.1.1).coeff q.2.1 ⊗ₜ[ℚ] q.1.2 q.2.2)
      else 0) = 0
    exact Finset.sum_eq_zero fun q hq =>
      dif_neg (fun h : φ q = (i, j, f) => hmem (h ▸ Finset.mem_image_of_mem φ hq))

/-- The tensor map from polynomials times rational cohomology to Borel
cohomology is injective. -/
theorem tensorMapC_injective :
    Function.Injective (trivialTorusBorelTensorMapC Y htrivial) := by
  classical
  have hker : ∀ t : MvPolynomial Bool ℂ ⊗[ℚ] OrdinaryCohomologyRing Y ℚ,
      trivialTorusBorelTensorMapC Y htrivial t = 0 → t = 0 := by
    intro t ht
    obtain ⟨S, γ, htS, hγout⟩ := exists_grouped Y t
    choose E hE using fun f : ℕ =>
      rationalTensorComplexEquiv_exists Y
        (inferInstance : ∀ j, Module.Finite ℚ
          (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of Y) j)) f
    have hγ : ∀ i j f : ℕ, γ i j f = 0 := by
      intro i j f
      set n := S.sup (fun T => max T.1 T.2.1) + i + j with hn
      have hnS : ∀ T ∈ S, T.1 ≤ n ∧ T.2.1 ≤ n := by
        intro T hT
        have hle := Finset.le_sup (f := fun T => max T.1 T.2.1) hT
        constructor
        · exact le_trans (le_max_left _ _) (le_trans hle (by omega))
        · exact le_trans (le_max_right _ _) (le_trans hle (by omega))
      have hni : i ≤ n := by omega
      have hnj : j ≤ n := by omega
      have hcomp0 : ((trivialTorusBorelTensorMapC Y htrivial t).val n)
          (2 * i + 2 * j + f) = 0 := by
        rw [ht]
        simp
      have hexp : ((trivialTorusBorelTensorMapC Y htrivial t).val n) (2 * i + 2 * j + f) =
          ∑ T ∈ S, ((trivialTorusBorelTensorMapC Y htrivial
            (groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2))).val n) (2 * i + 2 * j + f) := by
        rw [htS, map_sum]
        have hcoe : (∑ T ∈ S, trivialTorusBorelTensorMapC Y htrivial
              (groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2))).val =
            ∑ T ∈ S, (trivialTorusBorelTensorMapC Y htrivial
              (groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2))).val :=
          map_sum (Subalgebra.val (torusBorelCohomology Bool Y)) _ _
        rw [hcoe, Finset.sum_apply, DFinsupp.finsetSum_apply]
      set p0 : stageIndex n (2 * i + 2 * j + f) := ⟨(i, j), hni, hnj, by omega⟩ with hp0
      have hexp0 : (stageKunnethEquiv Y htrivial n (2 * i + 2 * j + f)).symm
          (((trivialTorusBorelTensorMapC Y htrivial t).val n) (2 * i + 2 * j + f)) = 0 := by
        rw [hcomp0, map_zero]
      rw [hexp, map_sum] at hexp0
      have hcomp_p0 : DFinsupp.lapply (R := ℂ) p0
          (∑ T ∈ S, (stageKunnethEquiv Y htrivial n (2 * i + 2 * j + f)).symm
            (((trivialTorusBorelTensorMapC Y htrivial
              (groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2))).val n)
              (2 * i + 2 * j + f))) = 0 := by
        have h1 := congrArg (fun z => DFinsupp.lapply (R := ℂ) p0 z) hexp0
        rwa [map_zero] at h1
      rw [map_sum] at hcomp_p0
      have hterm : ∀ T ∈ S, DFinsupp.lapply (R := ℂ) p0
            ((stageKunnethEquiv Y htrivial n (2 * i + 2 * j + f)).symm
              (((trivialTorusBorelTensorMapC Y htrivial
                (groupTerm Y T.1 T.2.1 T.2.2 (γ T.1 T.2.1 T.2.2))).val n)
                (2 * i + 2 * j + f))) =
          if T = (i, j, f) then
            cast (congrArg (stageCoh (TopCat.of Y))
              (by omega : f = (2 * i + 2 * j + f) - 2 * i - 2 * j))
              ((E f) (γ i j f))
          else 0 := by
        intro T hT
        rw [groupTerm_component_tot Y htrivial T.1 T.2.1 T.2.2 n (2 * i + 2 * j + f)
          (E T.2.2) (hE T.2.2) (γ T.1 T.2.1 T.2.2)]
        by_cases hT2 : T = (i, j, f)
        · subst hT2
          have hcond : 2 * i + 2 * j + f = 2 * i + 2 * j + f ∧ i ≤ n ∧ j ≤ n :=
            ⟨rfl, hni, hnj⟩
          rw [dif_pos hcond, if_pos rfl, LinearEquiv.symm_apply_apply,
            DFinsupp.lapply_apply, DirectSum.of_eq_same]
        · rw [if_neg hT2]
          by_cases hcond : 2 * T.1 + 2 * T.2.1 + T.2.2 = 2 * i + 2 * j + f ∧
              T.1 ≤ n ∧ T.2.1 ≤ n
          · rw [dif_pos hcond, LinearEquiv.symm_apply_apply, DFinsupp.lapply_apply,
              DirectSum.of_eq_of_ne]
            intro hpeq
            apply hT2
            have hval : (i, j) = (T.1, T.2.1) := congrArg Subtype.val hpeq
            have h1 : T.1 = i := (congrArg Prod.fst hval).symm
            have h2 : T.2.1 = j := (congrArg Prod.snd hval).symm
            have hcond1 := hcond.1
            have h3 : T.2.2 = f := by omega
            exact Prod.ext h1 (Prod.ext h2 h3)
          · rw [dif_neg hcond, map_zero, map_zero]
      rw [Finset.sum_congr rfl hterm] at hcomp_p0
      by_cases hmem : (i, j, f) ∈ S
      · rw [Finset.sum_eq_single (i, j, f)
          (fun T _ hT => if_neg hT) (fun h => absurd hmem h)] at hcomp_p0
        rw [if_pos rfl] at hcomp_p0
        have hE0 : (E f) (γ i j f) = 0 :=
          cast_eq_zero_stageCoh Y (by omega : f = (2 * i + 2 * j + f) - 2 * i - 2 * j)
            ((E f) (γ i j f)) hcomp_p0
        calc γ i j f = (E f).symm ((E f) (γ i j f)) :=
              ((E f).symm_apply_apply _).symm
          _ = (E f).symm 0 := congrArg _ hE0
          _ = 0 := map_zero _
      · exact hγout i j f hmem
    rw [htS]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [hγ T.1 T.2.1 T.2.2]
    exact groupTerm_zero Y T.1 T.2.1 T.2.2
  intro t₁ t₂ h
  have hh : (trivialTorusBorelTensorMapC Y htrivial).toLinearMap t₁ =
      (trivialTorusBorelTensorMapC Y htrivial).toLinearMap t₂ := h
  have h0 : (trivialTorusBorelTensorMapC Y htrivial).toLinearMap (t₁ - t₂) = 0 := by
    rw [sub_eq_add_neg, map_add, ← neg_one_smul ℂ t₂, map_smul, hh]
    nth_rewrite 1 [← one_smul ℂ ((trivialTorusBorelTensorMapC Y htrivial).toLinearMap t₂)]
    rw [← add_smul, add_neg_cancel, zero_smul]
  exact sub_eq_zero.mp (hker _ h0)

end HodgeAtoms
