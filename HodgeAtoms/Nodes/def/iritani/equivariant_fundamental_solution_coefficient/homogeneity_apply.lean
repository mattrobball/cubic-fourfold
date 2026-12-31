module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

variable {J : Type} [LinearOrder J] (degree : J → ℕ) (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

/-- Every word extracted from `m` has the same degree sum and length as `m`. -/
theorem bulkWord_degree_sum {word : List J}
    (hword : word ∈ m.toMultiset.toList.permutations.toFinset) :
    (word.map (fun i => (degree i : ℤ))).sum = m.sum (fun i c => (c : ℤ) * (degree i : ℤ)) ∧
      word.length = m.sum (fun _ c => c) := by
  classical
  have hperm : List.Perm word m.toMultiset.toList :=
    List.mem_permutations.mp (List.mem_toFinset.mp hword)
  have hsum : (word.map (fun i => (degree i : ℤ))).sum =
      (m.toMultiset.toList.map (fun i => (degree i : ℤ))).sum :=
    (hperm.map _).sum_eq
  have hlen : word.length = m.toMultiset.toList.length := hperm.length_eq
  rw [hsum, hlen]
  constructor
  · have h1 : (m.toMultiset.toList.map (fun i => (degree i : ℤ))).sum =
        (m.toMultiset.map (fun i => (degree i : ℤ))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, Finsupp.toMultiset_apply, Finsupp.sum]
    have hswap : ∀ (s : Finset J) (f : J → Multiset J),
        ((∑ a ∈ s, f a).map (fun i => (degree i : ℤ))).sum =
          ∑ a ∈ s, ((f a).map (fun i => (degree i : ℤ))).sum := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Multiset.map_add, Multiset.sum_add, ih,
          Finset.sum_insert has]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro i _
    rw [Multiset.map_nsmul]
    simp [Multiset.sum_nsmul, nsmul_eq_mul]
  · have hcard := Finsupp.card_toMultiset m
    rw [Multiset.length_toList, hcard]
    rfl

/-- Applying a covector commutes with descendant bulk coefficient extraction. -/
theorem descendantBulkCoefficient_apply {H : Type} [AddCommGroup H]
    [Module (Polynomial ℂ) H] (odd : J → Bool) (ev : List J → Module.Dual (Polynomial ℂ) H)
    (b : H) :
    (descendantBulkCoefficient odd m ev) b =
      descendantBulkCoefficient odd m (fun word => ev word b) := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  split_ifs with h
  · rfl
  · rw [LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1

/-- A nonzero coefficient of a descendant bulk coefficient of polynomial values
comes from a nonzero coefficient of some word evaluation. -/
theorem descendantBulkCoefficient_coeff_ne_zero_exists (odd : J → Bool)
    (ev : List J → Polynomial ℂ) (r : ℕ)
    (h : (descendantBulkCoefficient odd m ev).coeff r ≠ 0) :
    ∃ word ∈ m.toMultiset.toList.permutations.toFinset,
      (ev word).coeff r ≠ 0 := by
  classical
  have hmap := descendantBulkCoefficient_map
    ((Polynomial.lcoeff ℂ r).restrictScalars ℚ) odd m ev
  rw [LinearMap.restrictScalars_apply] at hmap
  have hne : descendantBulkCoefficient odd m
      (fun word => (ev word).coeff r) ≠ 0 := by
    intro hz
    apply h
    have : (descendantBulkCoefficient odd m ev).coeff r =
        descendantBulkCoefficient odd m (fun word => (ev word).coeff r) := hmap
    rw [this, hz]
  obtain ⟨word, hword, hne⟩ :=
    exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero odd m _ hne
  exact ⟨word, hword, hne⟩

/-- Degrees of the members of a list, indexed by position, with their sum. -/
private theorem exists_get_degrees {α : Type*} {P : α → ℕ → Prop} {L : List α} {N : List ℕ}
    (h : List.Forall₂ P L N) :
    ∃ e : Fin L.length → ℕ, (∀ i, P (L.get i) (e i)) ∧
      ∑ i, (e i : ℤ) = (N.map fun n : ℕ => (n : ℤ)).sum := by
  induction h with
  | nil => exact ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
  | @cons x n L N hx _ ih =>
    obtain ⟨e, he, hs⟩ := ih
    refine ⟨Fin.cons n e, fun i => Fin.cases hx he i, ?_⟩
    rw [List.map_cons, List.sum_cons, ← hs]
    exact Fin.sum_univ_succ (fun i : Fin (L.length + 1) => ((Fin.cons n e : _ → ℕ) i : ℤ))

/-- Positionwise relation for a word with a first and a last entry added. -/
private theorem forall₂_cons_map_append {α I : Type*} {P : α → ℕ → Prop} {f : I → α} {g : I → ℕ}
    {a b : α} {n t : ℕ} (ha : P a n) (hf : ∀ i, P (f i) (g i)) (hb : P b t) (w : List I) :
    List.Forall₂ P ((a :: w.map f) ++ [b]) ((n :: w.map g) ++ [t]) := by
  refine List.Forall₂.cons ha ?_
  induction w with
  | nil => exact List.Forall₂.cons hb List.Forall₂.nil
  | cons i w ih => exact List.Forall₂.cons (hf i) ih

/-- A sum over positions supported at one position. -/
private theorem sum_two_mul_ite_val {N K c : ℕ} (h : K < N) :
    (∑ i : Fin N, 2 * ((if i.val = K then c else 0 : ℕ) : ℤ)) = 2 * (c : ℤ) := by
  rw [Finset.sum_eq_single (⟨K, h⟩ : Fin N)
    (fun i _ hi => by rw [if_neg fun h' => hi (Fin.ext h')]; rfl)
    (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]

/-- The degree count: the correlator equation and the pairing equation determine the degree. -/
private theorem degree_balance {r kk t dim n w k c l' l s o u k' : ℤ}
    (h1 : 2 * r = n + w + t + 2 * k - 2 * dim - c - 2 * l' + 6) (h2 : 2 * r = kk + t - 2 * dim)
    (h3 : l' = l + 2) (h4 : l = s) (h5 : w = o) (h6 : u = 2 * s - o) (h7 : k' = k + 1) :
    kk = n - c - u + 2 * k' := by
  linarith

variable [Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ)]

include hbulk

/-- A nonzero homogeneous component of a genus-zero fundamental solution coefficient
at inverse-loop power `k' + 1` sits in the degree forced by virtual dimension. -/
theorem genusZeroFundamentalSolution_coeff_eq_of_ne
    (B : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
    (hpair : ∀ x y : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (B x y))
    (hcor : ∀ (k : ℕ) (xs : List (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
        (b : BorelCohomologyRing (ComplexPoint Y.over) ℂ),
      IsGeometricBorelDescendantValue Y (xs ++ [b]).length d (xs ++ [b]).get
        (fun i => if i.val = xs.length then k else 0) (cor d k xs b))
    (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ)
    (ha : ∀ q ≠ n, a q = 0) (k' kk : ℕ)
    (hk : (genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
        a (decide (n % 2 = 1)) d m (k' + 1)) kk ≠ 0) :
    (kk : ℤ) = (n : ℤ) - novikovCurveDegree Y d -
      m.sum (fun i c => (c : ℤ) * (2 - (degree i : ℤ))) + 2 * ((k' + 1 : ℕ) : ℤ) := by
  classical
  by_cases h00 : d = 0 ∧ m = 0
  · rw [genusZeroFundamentalSolution_succ] at hk
    simp [h00] at hk
  · set x := genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
      a (decide (n % 2 = 1)) d m (k' + 1) with hx_def
    set descF := descendantBulkCoefficient (fun j => decide (degree j % 2 = 1)) m
      (fun word => cor d k' (a :: word.map bulk)) with hdescF_def
    have hx : x = ((-1 : Polynomial ℂ) ^
        (if decide (n % 2 = 1) then
          m.toMultiset.toList.countP (fun j => decide (degree j % 2 = 1)) else 0)) •
        B.symm descF := by
      rw [hx_def, genusZeroFundamentalSolution_succ]
      simp [h00, hdescF_def]
    have hBx : B x = ((-1 : Polynomial ℂ) ^
        (if decide (n % 2 = 1) then
          m.toMultiset.toList.countP (fun j => decide (degree j % 2 = 1)) else 0)) •
        descF := by
      rw [hx, map_smul, LinearEquiv.apply_symm_apply]
    set yc := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q) kk (x kk) with hyc_def
    have hy_ne : yc ≠ 0 := by
      intro h0
      apply hk
      have h1 := congrArg (fun z : BorelCohomologyRing (ComplexPoint Y.over) ℂ => z kk) h0
      simp only [hyc_def, DirectSum.of_eq_same] at h1
      exact h1
    have hBy_ne : B yc ≠ 0 :=
      fun h0 => hy_ne ((map_eq_zero_iff B B.injective).mp h0)
    obtain ⟨b0, hb0⟩ : ∃ b0, B yc b0 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hBy_ne (LinearMap.ext hcon)
    have hb0sum : b0 = ∑ t ∈ b0.support,
        DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q) t (b0 t) := (DirectSum.sum_support_of b0).symm
    obtain ⟨t, htne⟩ : ∃ t, B yc
        (DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q) t (b0 t)) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hb0
      rw [hb0sum, map_sum]
      exact Finset.sum_eq_zero (fun t _ => hcon t)
    set bt := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) q) t (b0 t) with hbt_def
    obtain ⟨r, hr⟩ : ∃ r, (B yc bt).coeff r ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact htne (Polynomial.ext hcon)
    have hyc_hom : ∀ q, yc q ≠ 0 → q = kk := by
      intro q hq
      by_contra hne
      exact hq (by rw [hyc_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
    have hbt_hom : ∀ q, bt q ≠ 0 → q = t := by
      intro q hq
      by_contra hne
      exact hq (by rw [hbt_def]; exact DirectSum.of_eq_of_ne _ _ _ hne)
    have hone_hom : ∀ q, (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) q ≠ 0 →
        q = 0 := by
      intro q hq
      by_contra hne
      apply hq
      rw [DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _ hne
    have hpair_r : 2 * (r : ℤ) = (kk : ℤ) + (t : ℤ) -
        2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
      have hins : ∀ (i : Fin 3) q, (![yc, bt, 1] i) q ≠ 0 → q = ![kk, t, 0] i := by
        intro i q hq
        fin_cases i
        · have h1 := hyc_hom q (by simpa using hq)
          simpa using h1
        · have h2 := hbt_hom q (by simpa using hq)
          simpa using h2
        · have h3 := hone_hom q (by simpa using hq)
          simpa using h3
      have h := integral_coeff_eq Y 3 0 ![yc, bt, 1] ![kk, t, 0] (fun _ => 0)
        (B yc bt) (hpair yc bt) hins r hr
      rw [Fin.sum_univ_three] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, Nat.cast_zero, Nat.cast_ofNat] at h
      linarith
    have hsum_coeff : ((B x) bt).coeff r = (B yc bt).coeff r := by
      have hxsum : x = ∑ s ∈ x.support,
          DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q) s (x s) := (DirectSum.sum_support_of x).symm
      have hterm : ∀ s ≠ kk,
          (B (DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
            (ComplexPoint Y.over) q) s (x s)) bt).coeff r = 0 := by
        intro s hs
        by_contra hne
        set ys := DirectSum.of (fun q => borelCohomology (ModuleCat.of ℂ ℂ)
          (ComplexPoint Y.over) q) s (x s) with hys_def
        have hys_hom : ∀ q, ys q ≠ 0 → q = s := by
          intro q hq
          by_contra hne2
          exact hq (by rw [hys_def]; exact DirectSum.of_eq_of_ne _ _ _ hne2)
        have hins : ∀ (i : Fin 3) q, (![ys, bt, 1] i) q ≠ 0 → q = ![s, t, 0] i := by
          intro i q hq
          fin_cases i
          · have h1 := hys_hom q (by simpa using hq)
            simpa using h1
          · have h2 := hbt_hom q (by simpa using hq)
            simpa using h2
          · have h3 := hone_hom q (by simpa using hq)
            simpa using h3
        have h := integral_coeff_eq Y 3 0 ![ys, bt, 1] ![s, t, 0] (fun _ => 0)
          (B ys bt) (hpair ys bt) hins r hne
        rw [Fin.sum_univ_three] at h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_zero, Nat.cast_zero, Nat.cast_ofNat] at h
        have h2 : 2 * (r : ℤ) = (s : ℤ) + (t : ℤ) -
            2 * (TopologicalSpace.dim Y.over.left : ℤ) := by linarith
        omega
      calc ((B x) bt).coeff r
          = ∑ s ∈ x.support, (B (DirectSum.of (fun q => borelCohomology
              (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q) s (x s)) bt).coeff r := by
            nth_rewrite 1 [hxsum]
            rw [map_sum, LinearMap.sum_apply, ← Polynomial.lcoeff_apply, map_sum]
            simp only [Polynomial.lcoeff_apply]
        _ = (B yc bt).coeff r := by
            apply Finset.sum_eq_single kk
            · intro s _ hs
              exact hterm s hs
            · intro hnot
              exact absurd (DFinsupp.mem_support_iff.mpr hk) hnot
    have hdesc_bt_coeff : (descF bt).coeff r ≠ 0 := by
      intro hz
      apply hr
      rw [← hsum_coeff, hBx]
      have hceq : ((-1 : Polynomial ℂ) ^
          (if decide (n % 2 = 1) then
            m.toMultiset.toList.countP (fun j => decide (degree j % 2 = 1)) else 0)) =
          Polynomial.C ((-1 : ℂ) ^
          (if decide (n % 2 = 1) then
            m.toMultiset.toList.countP (fun j => decide (degree j % 2 = 1)) else 0)) := by
        by_cases hn : decide (n % 2 = 1) = true <;> simp [hn, ← Polynomial.C_pow]
      simp only [LinearMap.smul_apply, hceq, smul_eq_mul, Polynomial.coeff_C_mul, hz,
        mul_zero]
    have hdesc_apply : descF bt = descendantBulkCoefficient
        (fun j => decide (degree j % 2 = 1)) m
        (fun word => cor d k' (a :: word.map bulk) bt) := by
      rw [hdescF_def]
      exact descendantBulkCoefficient_apply (m := m)
        (fun j => decide (degree j % 2 = 1)) _ bt
    have hdesc_coeff : (descendantBulkCoefficient
        (fun j => decide (degree j % 2 = 1)) m
        (fun word => cor d k' (a :: word.map bulk) bt)).coeff r ≠ 0 :=
      hdesc_apply ▸ hdesc_bt_coeff
    obtain ⟨word, hword, hword_ne⟩ :=
      descendantBulkCoefficient_coeff_ne_zero_exists (m := m)
        (fun j => decide (degree j % 2 = 1)) _ r hdesc_coeff
    have hmarks_len : ((a :: word.map bulk) ++ [bt]).length = word.length + 2 := by simp
    obtain ⟨e, he, hes⟩ := exists_get_degrees
      (P := fun (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ) n => ∀ q, x q ≠ 0 → q = n)
      (forall₂_cons_map_append (P := fun (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ) n =>
        ∀ q, x q ≠ 0 → q = n) (f := bulk) (g := degree)
        (fun q hq => by_contra fun h => hq (ha q h))
        (fun j q hq => by_contra fun h => hq (hbulk j q h)) hbt_hom word)
    have hcor_eq : 2 * (r : ℤ) = (∑ i : Fin ((a :: word.map bulk) ++ [bt]).length, ((e i : ℤ) +
          2 * ((if i.val = (a :: word.map bulk).length then k' else 0 : ℕ) : ℤ))) -
        2 * (TopologicalSpace.dim Y.over.left : ℤ) - novikovCurveDegree Y d -
        2 * (((a :: word.map bulk) ++ [bt]).length : ℤ) + 6 :=
      integral_coeff_eq Y ((a :: word.map bulk) ++ [bt]).length d
        ((a :: word.map bulk) ++ [bt]).get e
        (fun i => if i.val = (a :: word.map bulk).length then k' else 0)
        (cor d k' (a :: word.map bulk) bt)
        (hcor k' (a :: word.map bulk) bt) he r hword_ne
    rw [Finset.sum_add_distrib, hes, sum_two_mul_ite_val (by simp)] at hcor_eq
    obtain ⟨hword_sum, hword_len⟩ := bulkWord_degree_sum degree m hword
    have hlenZ : (((a :: word.map bulk) ++ [bt]).length : ℤ) = (word.length : ℤ) + 2 := by
      rw [hmarks_len]
      push_cast
      ring
    have hlenZ2 : (word.length : ℤ) = m.sum (fun i c => (c : ℤ)) := by
      rw [hword_len]
      simp only [Finsupp.sum, Nat.cast_sum]
    have hbulkdeg : m.sum (fun i c => (c : ℤ) * (2 - (degree i : ℤ))) =
        2 * (m.sum (fun i c => (c : ℤ))) -
          m.sum (fun i c => (c : ℤ) * (degree i : ℤ)) := by
      simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hN : (((n :: word.map degree) ++ [t]).map fun n : ℕ => (n : ℤ)).sum =
        (n : ℤ) + (word.map (fun j => (degree j : ℤ))).sum + (t : ℤ) := by
      simp only [List.cons_append, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.map_nil, List.sum_nil, List.map_map, Function.comp_def]
      ring
    rw [hN] at hcor_eq
    exact degree_balance hcor_eq hpair_r hlenZ hlenZ2 hword_sum hbulkdeg (Nat.cast_succ k')

end HodgeAtoms
