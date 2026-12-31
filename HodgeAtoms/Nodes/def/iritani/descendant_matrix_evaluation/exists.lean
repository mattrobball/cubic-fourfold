module

public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_vanish_above_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import TauCeti.Data.Finsupp.Multiset
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical Polynomial

namespace HodgeAtoms

/-- The descendant fundamental solution of `Y` has a matrix at every bulk series `u` of positive
order at the origin whose components have the parity of the basis classes, when each curve class of
`Y` has an exponent in `D`, only finitely many classes share the first component of their exponent,
and only the class `0` has exponent `0`. -/
theorem isDescendantMatrixEvaluation_exists
    {J K Λ : Type} [Fintype J] [LinearOrder K] [Nonempty K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (hpos : ∀ x : D, x ≠ 0 → 0 < energy x)
    (hfin : ∀ B : ℝ, {x : D | energy x < B}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D) (hexp : ∀ x : Λ, {d | (exponent d).1 = x}.Finite)
    (h00 : exponent 0 = 0) (h0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (hpar : ∀ a d m k, (((u a).coeff d).coeff m).coeff k ≠ 0 →
      (δ a : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2)) :
    ∃ M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy),
      IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M := by
  classical
  haveI hproper : IsProper (Y.over.left ↘ Spec (.of Complex)) :=
    AlgebraicGeometry.IsProjective.isProper (f := Y.structureMap) (h := Y.projective)
  haveI hdim_struct : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral (f := Y.structureMap)
  haveI hsmooth_over : Smooth (Y.over.left ↘ Spec (.of Complex)) := by
    change Smooth Y.structureMap
    exact Y.smooth
  haveI hdim_over : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex)) :=
    SmoothOfRelativeDimension.of_isIntegral (f := Y.over.left ↘ Spec (.of Complex))
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let L := Λ × ℤ
  let A1 := LaurentSeries (LaurentPolynomial ℂ)
  -- finite decompositions and no opposite pairs in D
  have hD_fin : ∀ x ∈ D,
      {fs : List Λ | (∀ y ∈ fs, y ∈ D ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    finite_decompositions_of_energy D energy hpos hfin
  have hD0 : ∀ a b, a ∈ D → b ∈ D → a + b = 0 → a = 0 := by
    intro a b ha hb hab
    by_contra ha0
    have hpa : 0 < energy ⟨a, ha⟩ := hpos ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
    have hnb : 0 ≤ energy ⟨b, hb⟩ := by
      by_cases hb0 : (⟨b, hb⟩ : D) = 0
      · rw [hb0, map_zero]
      · exact (hpos ⟨b, hb⟩ hb0).le
    have hsum0 : (⟨a, ha⟩ : D) + ⟨b, hb⟩ = 0 := Subtype.ext hab
    have he0 : energy ⟨a, ha⟩ + energy ⟨b, hb⟩ = 0 := by
      rw [← map_add, hsum0, map_zero]
    linarith
  -- elementary integer bounds
  have neg_toNat_le : ∀ a : ℤ, -(((-a).toNat : ℕ) : ℤ) ≤ a := by
    intro a
    by_cases ha : 0 ≤ a
    · have h0 : (-a).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [h0]
      simpa using ha
    · have hpos : 0 ≤ -a := by omega
      have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg hpos
      rw [h1, neg_neg]
  have neg_toNat_neg_le : ∀ a : ℤ, -((a.toNat : ℕ) : ℤ) ≤ -a := by
    intro a
    simpa using neg_toNat_le (-a)
  -- lower bound c0 for the Laurent series coefficients of u and for the curve exponents
  let c0 : D × (K →₀ ℕ) → ℕ := fun x =>
    max (Finset.univ.sup fun a : J =>
          (-HahnSeries.order (((u a).coeff x.1).coeff x.2)).toNat)
        (if x.2 = 0 then
          ((hexp x.1.1).toFinset.sup fun β : effectiveNumericalCurveClasses Y.structureMap =>
            (-(exponent β).2).toNat)
         else 0)
  have hc0_zero : c0 (0, 0) = 0 := by
    refine le_antisymm ?_ (Nat.zero_le _)
    dsimp only [c0]
    refine max_le ?_ ?_
    · rw [Finset.sup_le_iff]
      intro a _
      have hord : (0 : ℤ) ≤
          HahnSeries.order (((u a).coeff (0 : D)).coeff (0 : K →₀ ℕ)) := by
        by_cases hf : ((u a).coeff (0 : D)).coeff (0 : K →₀ ℕ) = 0
        · rw [hf, HahnSeries.order_zero]
        · rw [HahnSeries.le_order_iff_forall hf]
          intro j hj
          exact hu a j (by omega)
      rw [Int.toNat_eq_zero.mpr (by omega)]
    · rw [if_pos rfl, Finset.sup_le_iff]
      intro β hβ
      have hβprop : (exponent β).1 = ((0 : D).1) := (Set.Finite.mem_toFinset _).mp hβ
      have hβ0 : β = 0 := h0 β (by simpa using hβprop)
      subst hβ0
      rw [h00]
      simp
  obtain ⟨C, Au, hC0, hc0_le, hC_super, hAu_iff, hAu_fin⟩ :=
    exists_superadditive_cone_of_lowerBound D hD_fin hD0 c0 hc0_zero
  -- twist data and the family series
  let T := familyTwist degree Au hAu_fin
  let E := novikovSeries degree Au hAu_fin exponent character
  let bulk : L → (K →₀ ℕ) → H := fun l m =>
    if h : l.1 ∈ D then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
    else 0
  let v (j : J) : L → (K →₀ ℕ) → Polynomial H := fun l m =>
    if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0
  -- support of bulk inside Au
  have hτsupp : ∀ l m, (l, m) ∉ Au → bulk l m = 0 := by
    intro l m hnot
    by_cases hl : l.1 ∈ D
    · have hnotle : ¬ (-((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) ≤ l.2) := by
        intro hle
        exact hnot ((hAu_iff (l, m)).mpr ⟨hl, hle⟩)
      have hlt : l.2 < -((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) := not_le.mp hnotle
      dsimp only [bulk]
      rw [dif_pos hl]
      refine Finset.sum_eq_zero fun a _ => ?_
      let f : LaurentSeries ℂ := ((u a).coeff ⟨l.1, hl⟩).coeff m
      have hle_c0 : ((-HahnSeries.order f).toNat : ℕ) ≤ c0 (⟨l.1, hl⟩, m) := by
        dsimp only [c0]
        exact (Finset.le_sup (f := fun a : J =>
            (-HahnSeries.order (((u a).coeff (⟨l.1, hl⟩ : D)).coeff m)).toNat)
            (Finset.mem_univ a)).trans (le_max_left _ _)
      have hleC : ((-HahnSeries.order f).toNat : ℕ) ≤ C (⟨l.1, hl⟩, m) :=
        hle_c0.trans (hc0_le _)
      have hleZ : -((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) ≤
          -(((-HahnSeries.order f).toNat : ℕ) : ℤ) := by
        exact neg_le_neg (by exact_mod_cast hleC)
      have hord_le : -(((-HahnSeries.order f).toNat : ℕ) : ℤ) ≤ HahnSeries.order f :=
        neg_toNat_le (HahnSeries.order f)
      have hk_lt : l.2 < HahnSeries.order f := by linarith
      have hfzero : f.coeff l.2 = 0 := HahnSeries.coeff_eq_zero_of_lt_order hk_lt
      show f.coeff l.2 • b a = 0
      rw [hfzero, zero_smul]
    · dsimp only [bulk]
      rw [dif_neg hl]
  -- bulk vanishes at the origin
  have hτ00 : bulk 0 0 = 0 := by
    dsimp only [bulk]
    have hcond : ((0 : L).1 ∈ D) := by
      simpa using D.zero_mem
    rw [dif_pos hcond]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hsub : (⟨(0 : L).1, hcond⟩ : D) = 0 := Subtype.ext rfl
    have hscalar : (((u a).coeff (⟨(0 : L).1, hcond⟩ : D)).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ) = 0 := by
      rw [hsub]
      exact hu a 0 le_rfl
    show ((((u a).coeff (⟨(0 : L).1, hcond⟩ : D)).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ)) • b a = 0
    rw [hscalar, zero_smul]
  -- support of v inside Au
  have hv_zero : ∀ (j : J) l m, (l, m) ∉ Au → v j l m = 0 := by
    intro j l m hnot
    dsimp only [v]
    by_cases hcond : l = 0 ∧ m = 0
    · rw [if_pos hcond]
      exfalso
      apply hnot
      have : ((0 : L), (0 : K →₀ ℕ)) ∈ Au := Au.zero_mem
      simpa [hcond.1, hcond.2] using this
    · rw [if_neg hcond]
  -- parity relation between degree and p
  have hp_odd : ∀ k : K, p k = 1 ↔ Odd (degree k) := by
    intro k
    rw [← hp k]
    exact ZMod.intCast_eq_one_iff_odd
  -- parity of oddDegree and of the weighted degree
  have hodd_mod : ∀ (m : K →₀ ℕ),
      ((TauCeti.oddDegree p m : ℕ) : ZMod 2) =
        (((m.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simp [TauCeti.oddDegree_apply]
    | add m₁ m₂ ih₁ ih₂ =>
        have hdeg : TauCeti.oddDegree p (m₁ + m₂) =
            TauCeti.oddDegree p m₁ + TauCeti.oddDegree p m₂ := map_add _ _ _
        have hL : ((TauCeti.oddDegree p (m₁ + m₂) : ℕ) : ZMod 2) =
            ((TauCeti.oddDegree p m₁ : ℕ) : ZMod 2) +
            ((TauCeti.oddDegree p m₂ : ℕ) : ZMod 2) := by
          rw [hdeg, Nat.cast_add]
        have hR : ((((m₁ + m₂).sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) =
            (((m₁.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) +
            (((m₂.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) := by
          rw [Finsupp.sum_add_index' (h := fun (j : K) (c : ℕ) => (c : ℤ) * degree j)
            (by intro a; simp) (by intro a b₁ b₂; push_cast; ring), Int.cast_add]
        rw [hL, hR, ih₁, ih₂]
    | single j c =>
        rw [TauCeti.oddDegree_single, Finsupp.sum_single_index (by simp)]
        by_cases hj : p j = 1
        · have hjd : (degree j : ZMod 2) = 1 := by rw [hp j, hj]
          rw [if_pos hj]
          push_cast
          rw [hjd]
          ring
        · have hpj : p j = 0 := by
            have hlt : (p j).val < 2 := ZMod.val_lt (p j)
            have hv0 : (p j).val = 0 := by
              by_contra hne
              have hv1 : (p j).val = 1 := by omega
              apply hj
              rw [← ZMod.natCast_zmod_val (p j), hv1]
              norm_num
            rw [← ZMod.natCast_zmod_val (p j), hv0]
            norm_num
          have hjd : (degree j : ZMod 2) = 0 := by rw [hp j, hpj]
          rw [if_neg hj]
          push_cast
          rw [hjd]
          ring
  have hodd_iff : ∀ (m : K →₀ ℕ),
      ((TauCeti.oddDegree p m : ℕ) : ZMod 2) = 1 ↔
        Odd (m.sum fun j c => (c : ℤ) * degree j) := by
    intro m
    rw [hodd_mod m, ZMod.intCast_eq_one_iff_odd]
  -- parity of bulk
  have hparity : ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (bulk l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j c => (c : ℤ) * degree j)) := by
    intro l m n hn
    by_cases hl : l.1 ∈ D
    · dsimp only [bulk] at hn
      rw [dif_pos hl] at hn
      have hcomp : (∑ a : J, ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • b a) n =
          ∑ a : J, ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • (b a) n := by
        rw [DirectSum.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [DirectSum.smul_apply]
      rw [hcomp] at hn
      obtain ⟨a, hsa, hba⟩ : ∃ a : J,
          ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) ≠ 0 ∧ (b a) n ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hn
        exact Finset.sum_eq_zero fun a _ => by
          by_cases hs : ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) = 0
          · simp [hs]
          · have hba0 : (b a) n = 0 := hnone a hs
            simp [hba0]
      have hn_val : n = δ a := by
        by_contra hne
        obtain ⟨c, hc⟩ := hb a
        have hba0 : (b a) n = 0 := by
          rw [hc]
          exact DirectSum.of_eq_of_ne (β := fun i : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) i)) (δ a) n c hne
        exact hba hba0
      have hpar_a : (δ a : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) :=
        hpar a ⟨l.1, hl⟩ m l.2 hsa
      calc Odd n ↔ (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd (n := n)).symm
        _ ↔ (δ a : ZMod 2) = 1 := by rw [hn_val]
        _ ↔ (TauCeti.oddDegree p m : ZMod 2) = 1 := by rw [hpar_a]
        _ ↔ Odd (m.sum fun j c => (c : ℤ) * degree j) := hodd_iff m
    · dsimp only [bulk] at hn
      rw [dif_neg hl] at hn
      exact absurd rfl hn
  -- inputs to the ordinary Fourier solution
  obtain ⟨B0, cor0, hIn0⟩ := ordinaryFSInputsExist Y
  obtain ⟨N, baux, degB, u0, hbu0, hdu0, hbB⟩ := exists_homogeneousBasis_with_one Y
  let S : Fin N → (effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) → ℕ → H :=
    basisSolution Y B0 cor0 baux degB
  let τG : L × (K →₀ ℕ) → H := fun s => bulk s.1 s.2
  let vG (j : J) : L × (K →₀ ℕ) → Polynomial H := fun s => v j s.1 s.2
  let x : Fin N → TwistSeries T := fun i =>
    TwistSeries.ofFun T fun g => baux.repr (τG g) i
  let w (j : J) : ℕ → Fin N → TwistSeries T := fun k t =>
    TwistSeries.ofFun T fun g => baux.repr ((vG j g).coeff k) t
  let out (j : J) : L → (K →₀ ℕ) → ℤ → H := fun l m z =>
    familyValue T E S baux τG (vG j) (l, m) z
  have hexpFibFinite : ∀ x : L,
      {d : effectiveNumericalCurveClasses Y.structureMap | exponent d = x}.Finite := by
    intro x
    refine (hexp x.1).subset ?_
    intro d hd
    exact congrArg Prod.fst hd
  have hexpMem : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      (exponent d, (0 : K →₀ ℕ)) ∈ Au := by
    intro d
    rw [hAu_iff]
    refine ⟨hexpD d, ?_⟩
    let dD : D := ⟨(exponent d).1, hexpD d⟩
    have hmemT : d ∈ (hexp dD.1).toFinset := by
      rw [Set.Finite.mem_toFinset]
      rfl
    have hterm_le : ((- (exponent d).2).toNat : ℕ) ≤ c0 (dD, 0) := by
      dsimp only [c0]
      rw [if_pos rfl]
      exact (Finset.le_sup (f := fun β : effectiveNumericalCurveClasses Y.structureMap =>
        (-(exponent β).2).toNat) hmemT).trans (le_max_right _ _)
    have hleC : ((- (exponent d).2).toNat : ℕ) ≤ C (dD, 0) :=
      hterm_le.trans (hc0_le _)
    have hleZ : -((C (dD, 0) : ℕ) : ℤ) ≤ -(((-(exponent d).2).toNat : ℕ) : ℤ) := by
      exact neg_le_neg (by exact_mod_cast hleC)
    have hlast : -(((-(exponent d).2).toNat : ℕ) : ℤ) ≤ (exponent d).2 :=
      neg_toNat_le ((exponent d).2)
    show -((C (dD, 0) : ℕ) : ℤ) ≤ (exponent d).2
    linarith
  let a0 : K := Classical.arbitrary K
  have ha0 : (((0 : L), Finsupp.single a0 (1 : ℕ)) ∈ Au) := by
    rw [hAu_iff]
    refine ⟨D.zero_mem, ?_⟩
    have hnn : (0 : ℤ) ≤ (C (⟨(0 : L).1, D.zero_mem⟩, Finsupp.single a0 1) : ℕ) :=
      Nat.cast_nonneg _
    show -((C (⟨(0 : L).1, D.zero_mem⟩, Finsupp.single a0 1) : ℕ) : ℤ) ≤ (0 : ℤ)
    linarith
  have hOF : ∀ j : J, OrdinaryFourierSolutionValue Y degree exponent character bulk (v j) (out j) := by
    intro j
    have h := ordinaryFourierSolutionValue_familyValue Y B0 cor0 baux degB degree
      exponent character Au hAu_fin hexpFibFinite hexpMem bulk (v j) hτsupp hτ00
      (hv_zero j) hparity a0 ha0 hIn0 hbB
    simpa only [out, τG, vG] using h
  -- out vanishes off Au
  have hout_zero : ∀ (j : J) l m z, (l, m) ∉ Au → out j l m z = 0 := by
    intro j l m z hnot
    show familyValue T E S baux τG (vG j) (l, m) z = 0
    refine familyValue_eq_zero (T := T) E S baux τG (vG j) (l, m) ?_ z
    intro hmem
    exact hnot ((familyTwist_mem_K degree Au hAu_fin (l, m)).mp hmem.1)
  -- out vanishes at repeated odd variables
  have hout_m_zero : ∀ (j : J) (l : L) (m : K →₀ ℕ) (z : ℤ),
      ¬ TauCeti.OddSquarefree p m → out j l m z = 0 := by
    intro j l m z hno
    show familyValue T E S baux τG (vG j) (l, m) z = 0
    refine familyValue_eq_zero (T := T) E S baux τG (vG j) (l, m) ?_ z
    intro hmem
    have hgood : T.good (l, m) := hmem.2
    rw [familyTwist_good] at hgood
    exact hno (TauCeti.oddSquarefree_iff.mpr fun k hk => hgood k ((hp_odd k).mp hk))
  -- support properties of x
  have hx_supp : ∀ (i : Fin N) (g : L × (K →₀ ℕ)),
      (x i).coeff g ≠ 0 → g ∈ Au ∧ g ≠ 0 := by
    intro i g hg
    have hc := TwistSeries.ofFun_coeff T (fun s : L × (K →₀ ℕ) => baux.repr (τG s) i) g
    rw [hc] at hg
    by_cases hcond : g ∈ T.K ∧ T.good g
    · refine ⟨(familyTwist_mem_K degree Au hAu_fin g).mp hcond.1, ?_⟩
      intro hg0
      subst hg0
      have hzero : baux.repr (τG (0 : L × (K →₀ ℕ))) i = 0 := by
        have hτ0 : τG (0 : L × (K →₀ ℕ)) = 0 := hτ00
        rw [hτ0]
        simp
      rw [if_pos hcond, hzero] at hg
      exact (hg rfl).elim
    · rw [if_neg hcond] at hg
      exact (hg rfl).elim
  have hx_coeff_zero : ∀ i : Fin N, (x i).coeff 0 = 0 := by
    intro i
    by_contra h
    exact (hx_supp i 0 h).2 rfl
  -- support properties of w
  have hw_supp_zero : ∀ (j : J) (k : ℕ) (t : Fin N) (s : L × (K →₀ ℕ)),
      s ≠ 0 → (w j k t).coeff s = 0 := by
    intro j k t s hs
    show (TwistSeries.ofFun T fun g : L × (K →₀ ℕ) =>
      baux.repr ((vG j g).coeff k) t).coeff s = 0
    rw [TwistSeries.ofFun_coeff]
    have hv0 : ((vG j s).coeff k) = 0 := by
      have hvs : v j s.1 s.2 = 0 := by
        dsimp only [v]
        rw [if_neg (by intro hcond; exact hs (Prod.ext hcond.1 hcond.2))]
      dsimp only [vG]
      rw [hvs]
      simp
    simp only [hv0, map_zero]
    split_ifs <;> simp
  have hw_zero_k : ∀ (j : J) (k : ℕ) (t : Fin N), k ≠ 0 → w j k t = 0 := by
    intro j k t hk
    refine TwistSeries.ext (funext fun s => ?_)
    show (TwistSeries.ofFun T fun g : L × (K →₀ ℕ) =>
      baux.repr ((vG j g).coeff k) t).coeff s = 0
    rw [TwistSeries.ofFun_coeff]
    have hval : ((vG j s).coeff k) = 0 := by
      by_cases hcond : s.1 = 0 ∧ s.2 = 0
      · have hv : v j s.1 s.2 = Polynomial.C (b j) := by
          dsimp only [v]
          rw [if_pos hcond]
        dsimp only [vG]
        rw [hv, Polynomial.coeff_C]
        simp [hk]
      · have hv : v j s.1 s.2 = 0 := by
          dsimp only [v]
          rw [if_neg hcond]
        dsimp only [vG]
        rw [hv]
        simp
    simp only [hval, map_zero]
    split_ifs <;> simp
  -- a list of support elements for a product of x's
  have prod_list_support : ∀ (ws : List (Fin N)) (q : L × (K →₀ ℕ)),
      ((ws.map x).prod).coeff q ≠ 0 →
      ∃ vals : List (L × (K →₀ ℕ)), vals.length = ws.length ∧
        (∀ a ∈ vals, a ∈ T.K ∧ a ≠ 0) ∧ vals.sum = q := by
    intro ws
    induction ws with
    | nil =>
        intro q hq
        simp only [List.map_nil, List.prod_nil] at hq
        rw [TwistSeries.coeff_one] at hq
        by_cases hq0 : q = 0
        · exact ⟨[], by simp, by simp, by simp [hq0]⟩
        · rw [if_neg hq0] at hq
          exact (hq rfl).elim
    | cons i ws ih =>
        intro q hq
        simp only [List.map_cons, List.prod_cons] at hq
        obtain ⟨p, hpanti, hi, hw⟩ :=
          TwistSeries.exists_of_coeff_mul_ne_zero (x i) ((ws.map x).prod) q hq
        obtain ⟨h1K, -, hsum⟩ := (T.mem_anti q p).mp hpanti
        obtain ⟨vals, hlen, hmem, hsumv⟩ := ih p.2 hw
        have h1ne : p.1 ≠ 0 := by
          intro h0
          rw [h0] at hi
          exact hi (hx_coeff_zero i)
        refine ⟨p.1 :: vals, ?_, ?_, ?_⟩
        · simp [hlen]
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨h1K, h1ne⟩
          · exact hmem a ha'
        · rw [List.sum_cons, hsumv, hsum]
  -- finiteness of monomials P with nonzero coefficient
  have hP_fin : ∀ q : L × (K →₀ ℕ),
      {P : Fin N →₀ ℕ | (superMonomial x P).coeff q ≠ 0}.Finite := by
    intro q
    let Dq : Finset (List (L × (K →₀ ℕ))) :=
      if hq : q ∈ T.K then
        (hAu_fin q ((familyTwist_mem_K degree Au hAu_fin q).mp hq)).toFinset
      else ∅
    let Mq : ℕ := Dq.sup List.length
    refine (Finsupp.finite_of_degree_le (σ := Fin N) Mq).subset ?_
    intro P hP
    change (superMonomial x P).coeff q ≠ 0 at hP
    have hqK : q ∈ T.K := by
      by_contra hqK
      exact hP ((superMonomial x P).coeff_eq_zero q (fun h => hqK h.1))
    rw [superMonomial_def] at hP
    obtain ⟨vals, hlen, hmem, hsum⟩ := prod_list_support (P.toMultiset.sort (· ≤ ·)) q hP
    have hmemA : ∀ a ∈ vals, a ∈ Au ∧ a ≠ 0 := by
      intro a ha
      exact ⟨(familyTwist_mem_K degree Au hAu_fin a).mp (hmem a ha).1, (hmem a ha).2⟩
    have hvals_mem : vals ∈ Dq := by
      dsimp only [Dq]
      rw [dif_pos hqK, Set.Finite.mem_toFinset]
      exact ⟨hmemA, hsum⟩
    have hlen_le : vals.length ≤ Mq := Finset.le_sup (f := List.length) hvals_mem
    have hdeg_eq : (P.toMultiset.sort (· ≤ ·)).length = P.degree := by
      rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
    have : vals.length = P.degree := by rw [hlen, hdeg_eq]
    show P.degree ≤ Mq
    rwa [← this]
  -- finiteness of contributing product terms
  have hprod_fin : ∀ (j : J) (g : L × (K →₀ ℕ)),
      {q : (effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) × (ℕ × Fin N) |
        (E q.1.1 * w j q.2.1 q.2.2 * superMonomial x q.1.2).coeff g ≠ 0}.Finite := by
    intro j g
    let antiG : Finset ((L × (K →₀ ℕ)) × (L × (K →₀ ℕ))) := T.anti g
    let betaFin : Finset (effectiveNumericalCurveClasses Y.structureMap) :=
      antiG.biUnion fun p => (hexpFibFinite p.1.1).toFinset
    let Pfin : Finset (Fin N →₀ ℕ) :=
      antiG.biUnion fun p => (hP_fin p.2).toFinset
    let F : Finset ((effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) ×
        (ℕ × Fin N)) :=
      (betaFin ×ˢ Pfin) ×ˢ ({0} ×ˢ (Finset.univ : Finset (Fin N)))
    refine F.finite_toSet.subset ?_
    rintro ⟨⟨β, P⟩, ⟨k, t⟩⟩ hq
    have hk : k = 0 := by
      by_contra hk
      exact hq (by rw [hw_zero_k j k t hk]; simp)
    subst hk
    obtain ⟨p, hpanti, hp1, hp2⟩ :=
      TwistSeries.exists_of_coeff_mul_ne_zero (E β * w j 0 t) (superMonomial x P) g hq
    obtain ⟨r, hranti, hr1, hr2⟩ :=
      TwistSeries.exists_of_coeff_mul_ne_zero (E β) (w j 0 t) p.1 hp1
    have hr2zero : r.2 = 0 := by
      by_contra hne
      exact hr2 (hw_supp_zero j 0 t r.2 hne)
    have hr1eq : r.1 = (exponent β, (0 : K →₀ ℕ)) :=
      novikovSeries_coeff_ne_zero degree Au hAu_fin exponent character β r.1 hr1
    have hp1eq : p.1 = (exponent β, (0 : K →₀ ℕ)) := by
      have h := ((T.mem_anti p.1 r).mp hranti).2.2
      rw [h.symm, hr1eq, hr2zero, add_zero]
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨p, hpanti, ?_⟩
      rw [Set.Finite.mem_toFinset]
      have hpexp : p.1.1 = exponent β := by rw [hp1eq]
      exact hpexp.symm
    · refine Finset.mem_biUnion.mpr ⟨p, hpanti, ?_⟩
      rw [Set.Finite.mem_toFinset]
      exact hp2
    · exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_univ t⟩
  -- z-finiteness of out
  let c1 : effectiveNumericalCurveClasses Y.structureMap → ℤ := fun d =>
    numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
      (TopologicalSpace.dim Y.over.left) d
  have hout_z_fin : ∀ (j : J) (l : L) (m : K →₀ ℕ),
      {z : ℤ | out j l m z ≠ 0}.Finite := by
    intro j l m
    let g : L × (K →₀ ℕ) := (l, m)
    let F : Finset ((effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) ×
        (ℕ × Fin N)) := (hprod_fin j g).toFinset
    have hF : ∀ q ∉ F,
        (E q.1.1 * w j q.2.1 q.2.2 * superMonomial x q.1.2).coeff g = 0 := by
      intro q hq
      by_contra hne
      exact hq ((Set.Finite.mem_toFinset (hprod_fin j g)).mpr hne)
    let bound :
        ((effectiveNumericalCurveClasses Y.structureMap × (Fin N →₀ ℕ)) × (ℕ × Fin N)) → ℕ :=
      fun q => (max (0 : ℤ) ((TopologicalSpace.dim Y.over.left : ℤ) + c1 q.1.1 +
        (q.1.2.degree : ℤ))).toNat
    let B : ℕ := F.sup bound
    have hS_bound : ∀ q ∈ F, ∀ j' : ℕ, B < j' → S q.2.2 q.1 j' = 0 := by
      intro q hq j' hj'
      by_contra hne
      have hmem := basisSolution_mem Y B0 cor0 hIn0 baux degB hbB q.2.2 q.1.1 q.1.2 j'
      let W : ℤ := (degB q.2.2 : ℤ) + 2 * (j' : ℤ) - 2 *
        numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) q.1.1 -
        q.1.2.sum fun i n => (n : ℤ) * (2 - (degB i : ℤ))
      have hWle : W ≤ 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
        by_contra hgt
        push Not at hgt
        apply hne
        refine DirectSum.ext fun n => ?_
        change (basisSolution Y B0 cor0 baux degB q.2.2 q.1 j') n = 0
        by_cases hn : (basisSolution Y B0 cor0 baux degB q.2.2 q.1 j') n = 0
        · exact hn
        · have hn_eq : (n : ℤ) = W := mem_integerDegreePart.mp hmem n hn
          have hk : 2 * TopologicalSpace.dim Y.over.left < n := by
            have hz : (2 * TopologicalSpace.dim Y.over.left : ℤ) < (n : ℤ) := by
              rw [hn_eq]
              exact hgt
            exact_mod_cast hz
          exact (hn (ordinaryCohomologyRing_vanish_above_dimension Y
            (TopologicalSpace.dim Y.over.left)
            (basisSolution Y B0 cor0 baux degB q.2.2 q.1 j') n hk)).elim
      have hPsum_le : q.1.2.sum (fun i n => (n : ℤ) * (2 - (degB i : ℤ))) ≤
          2 * (q.1.2.degree : ℤ) := by
        rw [Finsupp.sum_fintype _ _ (fun i => by simp), Finsupp.degree_eq_sum]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdeg_nonneg : (0 : ℤ) ≤ (degB i : ℤ) := Nat.cast_nonneg _
        have h2 : (2 - (degB i : ℤ)) ≤ 2 := by omega
        have hle := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (q.1.2 i))
        simpa [mul_comm] using hle
      have hdeg_nonneg : (0 : ℤ) ≤ (degB q.2.2 : ℤ) := Nat.cast_nonneg _
      have hj_le : (j' : ℤ) ≤ (TopologicalSpace.dim Y.over.left : ℤ) + c1 q.1.1 +
          (q.1.2.degree : ℤ) := by
        dsimp only [W] at hWle
        linarith
      have hj_bound : j' ≤ bound q := by
        dsimp only [bound]
        have hb0 : (0 : ℤ) ≤ max (0 : ℤ) ((TopologicalSpace.dim Y.over.left : ℤ) +
            c1 q.1.1 + (q.1.2.degree : ℤ)) := le_max_left _ _
        have hle_max : (j' : ℤ) ≤ max (0 : ℤ) ((TopologicalSpace.dim Y.over.left : ℤ) +
            c1 q.1.1 + (q.1.2.degree : ℤ)) := hj_le.trans (le_max_right _ _)
        have htoNat : ((max (0 : ℤ) ((TopologicalSpace.dim Y.over.left : ℤ) +
            c1 q.1.1 + (q.1.2.degree : ℤ))).toNat : ℤ) =
            max (0 : ℤ) ((TopologicalSpace.dim Y.over.left : ℤ) +
            c1 q.1.1 + (q.1.2.degree : ℤ)) := Int.toNat_of_nonneg hb0
        rw [← htoNat] at hle_max
        exact_mod_cast hle_max
      have hB_le : bound q ≤ B := Finset.le_sup (f := bound) hq
      omega
    have hout_def : ∀ z : ℤ, out j l m z = twistValue E S x (w j) z g := by
      intro z
      dsimp only [out, τG, vG, g]
      exact familyValue_def T E S baux τG (vG j) (l, m) z
    have hzero_neg : ∀ z : ℤ, z ≤ 0 → z < -((B : ℕ) : ℤ) → out j l m z = 0 := by
      intro z hzle hzlt
      rw [hout_def z, twistValue_eq_sum E S x (w j) z g F hF]
      refine Finset.sum_eq_zero fun q hq => ?_
      by_cases hcoeff : (E q.1.1 * w j q.2.1 q.2.2 * superMonomial x q.1.2).coeff g = 0
      · simp [hcoeff]
      · have hk : q.2.1 = 0 := by
          by_contra hk
          exact hcoeff (by rw [hw_zero_k j q.2.1 q.2.2 hk]; simp)
        rw [hk]
        have hcond : z ≤ ((0 : ℕ) : ℤ) := by simpa using hzle
        rw [if_pos hcond]
        have hjlarge : B < ((-z).toNat) := by
          have hBz : (B : ℤ) < -z := by linarith
          have htoNat : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
          rw [← htoNat] at hBz
          exact_mod_cast hBz
        have hSzero : S q.2.2 q.1 ((((0 : ℕ) : ℤ) - z).toNat) = 0 := by
          have h := hS_bound q hq ((-z).toNat) (by simpa using hjlarge)
          simpa using h
        rw [hSzero, smul_zero]
    have hzero_pos : ∀ z : ℤ, 0 < z → out j l m z = 0 := by
      intro z hz
      rw [hout_def z, twistValue_eq_sum E S x (w j) z g F hF]
      refine Finset.sum_eq_zero fun q hq => ?_
      by_cases hcoeff : (E q.1.1 * w j q.2.1 q.2.2 * superMonomial x q.1.2).coeff g = 0
      · simp [hcoeff]
      · have hk : q.2.1 = 0 := by
          by_contra hk
          exact hcoeff (by rw [hw_zero_k j q.2.1 q.2.2 hk]; simp)
        rw [hk]
        have hnot : ¬ z ≤ ((0 : ℕ) : ℤ) := by simp; omega
        rw [if_neg hnot]
    refine (Set.finite_Icc (-((B : ℕ) : ℤ)) 0).subset ?_
    intro z hz
    rw [Set.mem_Icc]
    constructor
    · by_contra hlt
      push Not at hlt
      have hB0 : (0 : ℤ) ≤ (B : ℕ) := Nat.cast_nonneg _
      have hzle : z ≤ 0 := by linarith
      exact hz (hzero_neg z hzle hlt)
    · by_contra hgt
      push Not at hgt
      exact hz (hzero_pos z hgt)
  -- coefficients and the matrix M
  let entryCoeff (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ) : ℂ :=
    (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * (b.repr (out j (d.1, k) m z)) i
  let zFun (i j : J) (d : D) (m : K →₀ ℕ) (k : ℤ) : ℤ → ℂ :=
    fun z => entryCoeff i j d m k z
  have hzFun_fin : ∀ i j d m k, (Function.support (zFun i j d m k)).Finite := by
    intro i j d m k
    refine (hout_z_fin j (d.1, k) m).subset ?_
    intro z hz hout0
    apply hz
    simp [zFun, entryCoeff, hout0]
  let lp (i j : J) (d : D) (m : K →₀ ℕ) (k : ℤ) : LaurentPolynomial ℂ :=
    AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (zFun i j d m k) (hzFun_fin i j d m k))
  have hlp_coeff : ∀ i j d m k z, (lp i j d m k).coeff z = entryCoeff i j d m k z := by
    intro i j d m k z
    dsimp only [lp, zFun]
    rw [Finsupp.ofSupportFinite_coe]
  have hlp_zero_of_lt : ∀ i j (d : D) (m : K →₀ ℕ) (k : ℤ),
      k < -((C (d, m) : ℕ) : ℤ) → lp i j d m k = 0 := by
    intro i j d m k hk
    refine LaurentPolynomial.ext fun z => ?_
    rw [hlp_coeff]
    have hnotmem : (((d.1, k) : L), m) ∉ Au := by
      intro hmem
      obtain ⟨hd, hle⟩ := (hAu_iff (((d.1, k) : L), m)).mp hmem
      have hd_eq : (⟨d.1, hd⟩ : D) = d := Subtype.ext rfl
      have hCeq : C (⟨d.1, hd⟩, m) = C (d, m) := by rw [hd_eq]
      rw [hCeq] at hle
      linarith
    have hout0 : out j (d.1, k) m z = 0 := hout_zero j (d.1, k) m z hnotmem
    simp [entryCoeff, hout0]
  have hlp_bdd : ∀ i j d m, BddBelow (Function.support (fun k : ℤ => lp i j d m k)) := by
    intro i j d m
    refine ⟨-((C (d, m) : ℕ) : ℤ), ?_⟩
    intro k hk
    by_contra hle
    push Not at hle
    exact hk (hlp_zero_of_lt i j d m k hle)
  let laurentVal (i j : J) (d : D) (m : K →₀ ℕ) : A1 :=
    HahnSeries.ofSuppBddBelow (fun k : ℤ => lp i j d m k) (hlp_bdd i j d m)
  have hlaurentVal_coeff : ∀ i j d m k,
      (laurentVal i j d m).coeff k = lp i j d m k := by
    intro i j d m k
    exact HahnSeries.ofSuppBddBelow_coeff _ _ k
  have hsm_zero : ∀ (i j : J) (d : D) (m : K →₀ ℕ),
      ¬ TauCeti.OddSquarefree p m → laurentVal i j d m = 0 := by
    intro i j d m hno
    refine HahnSeries.coeff_injective (funext fun k => ?_)
    rw [hlaurentVal_coeff]
    have hlp0 : lp i j d m k = 0 := by
      refine LaurentPolynomial.ext fun z => ?_
      rw [hlp_coeff]
      have hout0 : out j (d.1, k) m z = 0 := hout_m_zero j (d.1, k) m z hno
      simp [entryCoeff, hout0]
    rw [hlp0]
    simp
  let M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy) := fun i j =>
    { coeff := fun d =>
        ({ coeff := fun m => laurentVal i j d m
           coeff_eq_zero_of_not_oddSquarefree := fun {m} hno =>
             hsm_zero i j d m hno } :
          TauCeti.SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ))))
      finite_lt := fun B =>
        (hfin B).subset fun d hd => hd.2 }
  have hM_coeff : ∀ i j d m k z,
      ((((M i j).coeff d).coeff m).coeff k).coeff z = entryCoeff i j d m k z := by
    intro i j d m k z
    change (((laurentVal i j d m).coeff k)).coeff z = entryCoeff i j d m k z
    rw [hlaurentVal_coeff, hlp_coeff]
  -- assemble IsDescendantMatrixEvaluation
  refine ⟨M, ?_⟩
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff]
  refine ⟨δ, hb, fun j => ?_⟩
  have hEq : (fun l m z => if h : l.1 ∈ D then
      ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i else 0) =
      out j := by
    funext l m z
    by_cases h : l.1 ∈ D
    · rw [dif_pos h]
      have hterm : ∀ i : J,
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            ((((M i j).coeff ⟨l.1, h⟩).coeff m).coeff l.2).coeff z) • b i =
          (b.repr (out j l m z) i) • b i := by
        intro i
        rw [hM_coeff i j ⟨l.1, h⟩ m l.2 z]
        have hpair : ((((⟨l.1, h⟩ : D).1), l.2) : L) = l := rfl
        simp only [entryCoeff, hpair]
        have hsign : ∀ n : ℕ, ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
          intro n
          rw [← mul_pow]
          norm_num
        rw [← mul_assoc, hsign (TauCeti.oddDegree p m * δ i), one_mul]
      simp_rw [hterm]
      exact b.sum_repr (out j l m z)
    · rw [dif_neg h]
      symm
      apply hout_zero j l m z
      intro hmem
      exact h ((hAu_iff (l, m)).mp hmem).choose
  rw [hEq]
  exact hOF j

end HodgeAtoms

