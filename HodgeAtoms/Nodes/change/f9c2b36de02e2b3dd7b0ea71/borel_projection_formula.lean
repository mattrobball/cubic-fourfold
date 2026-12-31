module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1.api
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public section

open CategoryTheory MonoidalCategory
open AlgebraicTopology.Singular

namespace HodgeAtoms

variable {K : Type} [Field K]

/-- The canonical comparison from Tau Ceti's cohomology to HodgeConjecture's. -/
noncomputable def bettiHcDegree (p : ℕ) (Y : TopCat.{0}) :
    Y.singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p →
      Cohomology K Y p :=
  ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) p).mapIso
    (bettiHcCochainIso K Y)).hom.hom

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- Capping with the fundamental class in Tau Ceti's model is the standard cap transported
along the canonical cochain comparison, at the degree where the two agree. -/
theorem tauCap_coefficientFundamentalClass (p q : ℕ) [ChartedSpace (Fin (p + q) → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin (p + q) → ℝ) (p + q))
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p) :
    (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q (p + q) rfl α).hom
        (coefficientFundamentalClass K (p + q) M o) =
      capFundamentalClass K (p + q) M o p q rfl (bettiHcDegree p (TopCat.of M) α) := by
  rw [capFundamentalClass_standard]
  exact singularCapCohomologyModelComparison_bettiHcCochainIso K (TopCat.of M) p q α _

/-- Capping with the fundamental class in Tau Ceti's model is bijective at the degree where
the two agree. -/
theorem tauCap_coefficientFundamentalClass_bijective (p q : ℕ)
    [ChartedSpace (Fin (p + q) → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin (p + q) → ℝ) (p + q)) :
    Function.Bijective (fun α : (TopCat.of M).singularCohomology
        (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p =>
      (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q (p + q) rfl α).hom
        (coefficientFundamentalClass K (p + q) M o)) := by
  have hc := capFundamentalClass_bijective K (p + q) M o p q rfl
  have he : Function.Bijective (bettiHcDegree (K := K) (p := p) (TopCat.of M)) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) p).mapIso
      (bettiHcCochainIso K (TopCat.of M))).toLinearEquiv.bijective
  have hcomp : (fun α => capFundamentalClass K (p + q) M o p q rfl
        (bettiHcDegree p (TopCat.of M) α)) =
      fun α => (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q (p + q) rfl α).hom
        (coefficientFundamentalClass K (p + q) M o) := by
    funext α
    exact (tauCap_coefficientFundamentalClass (p := p) (q := q) o α).symm
  have hbi : Function.Bijective (fun α => capFundamentalClass K (p + q) M o p q rfl
        (bettiHcDegree p (TopCat.of M) α)) := hc.comp he
  rw [hcomp] at hbi
  exact hbi

/-- Capping with the fundamental class in Tau Ceti's model is the standard cap transported
along the canonical cochain comparison, in any degree. -/
theorem tauCap_capFundamentalClass (p q : ℕ) {n : ℕ} (h : p + q = n)
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p) :
    (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q n h α).hom
        (coefficientFundamentalClass K n M o) =
      capFundamentalClass K n M o p q h (bettiHcDegree p (TopCat.of M) α) := by
  subst h
  exact tauCap_coefficientFundamentalClass (p := p) (q := q) o α

/-- Capping with the fundamental class in Tau Ceti's model is bijective, in any degree. -/
theorem tauCap_capFundamentalClass_bijective (p q : ℕ) {n : ℕ} (h : p + q = n)
    [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) :
    Function.Bijective (fun α : (TopCat.of M).singularCohomology
        (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) p =>
      (TopCat.singularCap (TopCat.of M) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom p q n h α).hom
        (coefficientFundamentalClass K n M o)) := by
  subst h
  exact tauCap_coefficientFundamentalClass_bijective (p := p) (q := q) o

/-- The oriented Gysin pushforward is linear over the cohomology of the target: the
projection formula at the level of finite complex manifolds. -/
theorem complexOrientedGysinPushforwardNat_cup
    {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D]
    [CompactSpace D] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X]
    [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d)
    (hm : m ≤ d) (hm2 : m + 2 ≤ d)
    (c : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) 2)
    (α : (TopCat.of D).singularCohomology (𝟙_ (ModuleCat K)) K (𝟙_ (ModuleCat K)) m) :
    bettiOrientedGysinPushforward K d x D X oD oX j (m + 2) (t + 2)
        (by omega)
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α) =
      (TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
        (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) := by
  have hd : m + (d - m) = d := Nat.add_sub_cancel' hm
  have hdm : d - m + m = d := Nat.sub_add_cancel hm
  have hx : t + (d - m) = x := by
    rw [← Nat.add_sub_assoc hm t]
    omega
  have hd2 : m + 2 + (d - (m + 2)) = d := Nat.add_sub_cancel' (by omega)
  have hdm2 : d - (m + 2) + (m + 2) = d := Nat.sub_add_cancel (by omega)
  have hx2 : t + 2 + (d - (m + 2)) = x := by
    have h2 : d - (m + 2) = d - m - 2 := (Nat.sub_sub d m 2).symm
    rw [h2, add_assoc, Nat.add_sub_cancel' (by omega : 2 ≤ d - m)]
    exact hx
  -- Step 1: compare both sides after the canonical comparison, as caps with the
  -- fundamental class.
  have h1 : bettiHcDegree (K := K) (t + 2) (TopCat.of X)
      (bettiOrientedGysinPushforward K d x D X oD oX j (m + 2) (t + 2)
        (by omega)
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α)) =
    complexOrientedGysinPushforwardNat K d x D X oD oX j (m + 2) (t + 2)
      (by omega)
      (bettiHcDegree (K := K) (m + 2) (TopCat.of D)
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α)) :=
    bettiOrientedGysinPushforward_eq_nat K d x D X oD oX j (m + 2) (t + 2)
      (by omega) _
  have h2 : capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2
      (complexOrientedGysinPushforwardNat K d x D X oD oX j (m + 2) (t + 2)
        (by omega)
        (bettiHcDegree (K := K) (m + 2) (TopCat.of D)
          ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
            (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
            (TopCat.singularCohomologyMap j 2 c) α))) =
    homologyMap K (d - (m + 2)) j
      (capFundamentalClass K d D oD (m + 2) (d - (m + 2)) hd2
        (bettiHcDegree (K := K) (m + 2) (TopCat.of D)
          ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
            (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
            (TopCat.singularCohomologyMap j 2 c) α))) :=
    complexOrientedGysinPushforwardNat_cap (R := K) d x D X oD oX j (m + 2) (t + 2)
      (by omega) (by omega) _
  have h3 : capFundamentalClass K d D oD (m + 2) (d - (m + 2)) hd2
      (bettiHcDegree (K := K) (m + 2) (TopCat.of D)
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α)) =
    (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom (m + 2) (d - (m + 2)) d hd2
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α)).hom
      (coefficientFundamentalClass K d D oD) :=
    (tauCap_capFundamentalClass (K := K) (M := D) (p := m + 2) (q := d - (m + 2))
      hd2 oD _).symm
  have hmid : 2 + (d - (m + 2)) = d - m := by
    rw [← Nat.sub_sub]
    exact Nat.add_sub_cancel' (by omega : 2 ≤ d - m)
  have h4 : (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom (m + 2) (d - (m + 2)) d hd2
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
          (TopCat.singularCohomologyMap j 2 c) α)).hom
      (coefficientFundamentalClass K d D oD) =
    (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid
        (TopCat.singularCohomologyMap j 2 c)).hom
      ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD)) := by
    rw [show (λ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom from unitors_equal]
    have hμ : (β_ (𝟙_ (ModuleCat K)) (𝟙_ (ModuleCat K))).hom ≫
        (ρ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom := by
      rw [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact unitors_equal
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit (X := TopCat.of D) K
      (μ := (ρ_ (𝟙_ (ModuleCat K))).hom) hμ (p := m) (q := 2) (n := m + 2) rfl
      α (TopCat.singularCohomologyMap j 2 c)
    have hsign : ((-1 : ℤ) ^ (m * 2)) = 1 := by
      rw [mul_comm m 2, pow_mul]
      norm_num
    rw [hsign, one_zsmul] at hcomm
    have hcup : (TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
        (TopCat.singularCohomologyMap j 2 c) α =
      (TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom m 2 (m + 2) (by omega) α
        (TopCat.singularCohomologyMap j 2 c) := hcomm
    have hA := congrArg (fun z => (TopCat.singularCap (TopCat.of D) K
        (λ_ (𝟙_ (ModuleCat K))).inv (ρ_ (𝟙_ (ModuleCat K))).hom (m + 2) (d - (m + 2)) d
        hd2 z).hom (coefficientFundamentalClass K d D oD)) hcup
    have hB : (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom (m + 2) (d - (m + 2)) d hd2
        ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom m 2 (m + 2) (by omega) α
          (TopCat.singularCohomologyMap j 2 c))).hom
      (coefficientFundamentalClass K d D oD) =
      (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid
        (TopCat.singularCohomologyMap j 2 c)).hom
      ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (ρ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD)) := by
      have hassoc := congrArg (fun φ => φ.hom (coefficientFundamentalClass K d D oD))
        (TopCat.singularCap_assoc (X := TopCat.of D) (k := K) (p := m) (q := 2)
          (r := d - (m + 2)) (m := d - m) (n := d) hd hmid α
          (TopCat.singularCohomologyMap j 2 c))
      exact hassoc.symm
    exact hA.trans hB
  have h5 : homologyMap K (d - (m + 2)) j
      ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid
        (TopCat.singularCohomologyMap j 2 c)).hom
        ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
          (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
          (coefficientFundamentalClass K d D oD))) =
    (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
      (λ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid c).hom
      (homologyMap K (d - m) j
        ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
          (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
          (coefficientFundamentalClass K d D oD))) :=
    congrArg (fun φ => φ.hom ((TopCat.singularCap (TopCat.of D) K
        (λ_ (𝟙_ (ModuleCat K))).inv (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD)))
      (TopCat.singularCap_naturality (X := TopCat.of D) (Y := TopCat.of X) j K
        (u := (λ_ (𝟙_ (ModuleCat K))).inv) (μ := (λ_ (𝟙_ (ModuleCat K))).hom)
        (p := 2) (q := d - (m + 2)) (n := d - m) hmid c)
  have h6 : homologyMap K (d - m) j
      ((TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD)) =
    (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
      (λ_ (𝟙_ (ModuleCat K))).hom t (d - m) x hx
      (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α)).hom
      (coefficientFundamentalClass K x X oX) := by
    have ha : (TopCat.singularCap (TopCat.of D) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom m (d - m) d hd α).hom
        (coefficientFundamentalClass K d D oD) =
      capFundamentalClass K d D oD m (d - m) hd
        (bettiHcDegree (K := K) m (TopCat.of D) α) :=
      tauCap_capFundamentalClass (M := D) (p := m) (q := d - m) hd oD α
    have hb : homologyMap K (d - m) j
        (capFundamentalClass K d D oD m (d - m) hd
          (bettiHcDegree (K := K) m (TopCat.of D) α)) =
      capFundamentalClass K x X oX t (d - m) hx
        (complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift
          (bettiHcDegree (K := K) m (TopCat.of D) α)) :=
      (complexOrientedGysinPushforwardNat_cap (R := K) d x D X oD oX j m t hshift hm
        (bettiHcDegree (K := K) m (TopCat.of D) α)).symm
    have hc : complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift
        (bettiHcDegree (K := K) m (TopCat.of D) α) =
      bettiHcDegree (K := K) t (TopCat.of X)
        (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) :=
      (bettiOrientedGysinPushforward_eq_nat K d x D X oD oX j m t hshift α).symm
    rw [ha, hb, hc]
    exact (tauCap_capFundamentalClass (M := X) (p := t) (q := d - m) hx oX
      (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α)).symm
  have hR : capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2
      (bettiHcDegree (K := K) (t + 2) (TopCat.of X)
        ((TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α))) =
    (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
      (λ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid c).hom
      ((TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom t (d - m) x hx
        (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α)).hom
        (coefficientFundamentalClass K x X oX)) := by
    have hb1 : capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2
        (bettiHcDegree (K := K) (t + 2) (TopCat.of X)
          ((TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
            (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
            (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α))) =
      (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom (t + 2) (d - (m + 2)) x hx2
        ((TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α))).hom
        (coefficientFundamentalClass K x X oX) :=
      (tauCap_capFundamentalClass (M := X) (p := t + 2) (q := d - (m + 2)) hx2 oX _).symm
    have hp2 : t + (x - t) = x := by omega
    have hq2 : 2 + (x - t - 2) = x - t := by omega
    have hμ : (β_ (𝟙_ (ModuleCat K)) (𝟙_ (ModuleCat K))).hom ≫
        (ρ_ (𝟙_ (ModuleCat K))).hom = (ρ_ (𝟙_ (ModuleCat K))).hom := by
      rw [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact unitors_equal
    have hcomm2 := TopCat.singularCup_gradedComm_tensorUnit (X := TopCat.of X) K
      (μ := (ρ_ (𝟙_ (ModuleCat K))).hom) hμ (p := t) (q := 2) (n := t + 2) rfl
      (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) c
    have hsign2 : ((-1 : ℤ) ^ (t * 2)) = 1 := by
      rw [mul_comm t 2, pow_mul]
      norm_num
    rw [hsign2, one_zsmul] at hcomm2
    have hb2 : (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
        (λ_ (𝟙_ (ModuleCat K))).hom (t + 2) (d - (m + 2)) x hx2
        ((TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α))).hom
        (coefficientFundamentalClass K x X oX) =
      ((TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
          (λ_ (𝟙_ (ModuleCat K))).hom t (d - m) x hx
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α)) ≫
        (TopCat.singularCap (TopCat.of X) K (λ_ (𝟙_ (ModuleCat K))).inv
          (λ_ (𝟙_ (ModuleCat K))).hom 2 (d - (m + 2)) (d - m) hmid c)).hom
        (coefficientFundamentalClass K x X oX) := by
      have hassoc := congrArg (fun φ => φ.hom (coefficientFundamentalClass K x X oX))
        (TopCat.singularCap_assoc (X := TopCat.of X) (k := K) (p := t) (q := 2)
          (r := d - (m + 2)) (m := d - m) (n := x) hx hmid
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) c)
      rw [hcomm2]
      convert hassoc.symm using 2
      all_goals rw [MonoidalCategory.unitors_equal]
    exact hb1.trans hb2
  have hcapX2 : Function.Injective (capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2) :=
    (capFundamentalClass_bijective K x X oX (t + 2) (d - (m + 2)) hx2).injective
  have heX2 : Function.Injective (bettiHcDegree (K := K) (t + 2) (TopCat.of X)) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) (t + 2)).mapIso
      (bettiHcCochainIso K (TopCat.of X))).toLinearEquiv.injective
  have key : capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2
      (bettiHcDegree (K := K) (t + 2) (TopCat.of X)
        (bettiOrientedGysinPushforward K d x D X oD oX j (m + 2) (t + 2)
          (by omega)
          ((TopCat.of D).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
            (ρ_ (𝟙_ (ModuleCat K))).hom 2 m (m + 2) (by omega)
            (TopCat.singularCohomologyMap j 2 c) α))) =
    capFundamentalClass K x X oX (t + 2) (d - (m + 2)) hx2
      (bettiHcDegree (K := K) (t + 2) (TopCat.of X)
        ((TopCat.of X).singularCup K (λ_ (𝟙_ (ModuleCat K))).inv
          (ρ_ (𝟙_ (ModuleCat K))).hom 2 t (t + 2) (by omega) c
          (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α))) := by
    rw [h1, h2, h3, h4, h5, h6]
    exact hR.symm
  exact heX2 (hcapX2 key)

end HodgeAtoms
