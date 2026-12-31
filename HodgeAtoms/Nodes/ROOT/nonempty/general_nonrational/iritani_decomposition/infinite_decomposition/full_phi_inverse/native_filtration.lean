module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation_abstract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Floor.Semiring

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

variable {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
  {GS : ℤ → Submodule R S}
  {M : Type} [AddCommMonoid M]
  {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}

/-- The positive bulk order of a bulk monomial: the sum over its even labels of
the label times its exponent, plus the sum of its odd labels. -/
noncomputable def coneBulkOrder (mb : BulkIndex[d]) : ℕ :=
  mb.1.sum (fun a m => a.1.1 * m) + ∑ a ∈ mb.2, a.1.1

/-- The positive cone-bulk ideal set: completed elements whose cone-bulk
coefficients vanish at all pairs `(c, mb)` with `energy c + coneBulkOrder mb < p`. -/
noncomputable def coneBulkPositiveSet
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (energy : M →+ ℕ) (p : ℕ) : Set (degreewiseBulkCoordinateCompletion data.quotData) :=
  {x | ∀ (c : M) (mb : BulkIndex[d]),
    energy c + coneBulkOrder mb < p → coneBulkCoefficient data c mb x = 0}

/-- The `n`-th native level of the degreewise completion: every homogeneous
component vanishes after projection to its level-`n` quotient. -/
noncomputable def coneBulkNativeLevel
    (data : ConeBulkCompletionData R S GS M degM wt d) (n : ℕ) :
    Set (degreewiseBulkCoordinateCompletion data.quotData) :=
  {x | ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
    (degreewiseCompletionComponent data.quotData x w) = 0}

/-- If the weight is induced by a natural-valued energy, the cone-bulk
coefficient level is the maximum of the energy and one more than the largest
bulk label or exponent. -/
theorem coneBulkCoefficientLevel_eq_natEnergy
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (c : M) (mb : BulkIndex[d]) :
    coneBulkCoefficientLevel wt c mb =
      max (energy c)
        (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
          (mb.2.sup fun a => a.1.1) + 1) := by
  unfold coneBulkCoefficientLevel
  have hwtc : wt c = (energy c : ℝ) := by
    rw [hwt]
    rfl
  rw [hwtc, max_eq_right (Nat.cast_nonneg (energy c)), Nat.floor_natCast]

/-- A bulk monomial whose even indices, even exponents and odd indices are all
bounded by `N` has bulk order at most `N^3 + N^2`. -/
theorem coneBulkOrder_le_of_bound (mb : BulkIndex[d]) (N : ℕ)
    (heBound : ∀ a ∈ mb.1.support, a.1.1 ≤ N)
    (heExp : ∀ a ∈ mb.1.support, mb.1 a ≤ N)
    (hoBound : ∀ a ∈ mb.2, a.1.1 ≤ N) :
    coneBulkOrder mb ≤ N * (N * N) + N * N := by
  classical
  let s := mb.1.support
  have hcardE : s.card ≤ N := by
    have hmaps : Set.MapsTo (fun a : EvenIdx[d] => a.1.1 - 1) (s : Set (EvenIdx[d]))
        ((Finset.range N : Finset ℕ) : Set ℕ) := by
      intro a ha
      have hb := heBound a (Finset.mem_coe.mp ha)
      have hpos : 1 ≤ a.1.1 := a.1.2
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun a : EvenIdx[d] => a.1.1 - 1) (s : Set (EvenIdx[d])) := by
      intro a ha b hb h
      have hpa : 1 ≤ a.1.1 := a.1.2
      have hpb : 1 ≤ b.1.1 := b.1.2
      change a.1.1 - 1 = b.1.1 - 1 at h
      have hval : a.1.1 = b.1.1 := by omega
      exact Subtype.ext (Subtype.ext hval)
    have h := Finset.card_le_card_of_injOn (fun a : EvenIdx[d] => a.1.1 - 1) hmaps hinj
    simpa using h
  have hcardO : mb.2.card ≤ N := by
    have hmaps : Set.MapsTo (fun a : OddIdx[d] => a.1.1 - 1) (mb.2 : Set (OddIdx[d]))
        ((Finset.range N : Finset ℕ) : Set ℕ) := by
      intro a ha
      have hb := hoBound a (Finset.mem_coe.mp ha)
      have hpos : 1 ≤ a.1.1 := a.1.2
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun a : OddIdx[d] => a.1.1 - 1) (mb.2 : Set (OddIdx[d])) := by
      intro a ha b hb h
      have hpa : 1 ≤ a.1.1 := a.1.2
      have hpb : 1 ≤ b.1.1 := b.1.2
      change a.1.1 - 1 = b.1.1 - 1 at h
      have hval : a.1.1 = b.1.1 := by omega
      exact Subtype.ext (Subtype.ext hval)
    have h := Finset.card_le_card_of_injOn (fun a : OddIdx[d] => a.1.1 - 1) hmaps hinj
    simpa using h
  have hsumE : mb.1.sum (fun a m => a.1.1 * m) ≤ s.card * (N * N) := by
    rw [Finsupp.sum_of_support_subset mb.1 (s := s) (Finset.Subset.refl _)
      (g := fun a m => a.1.1 * m) (by intro a ha; simp)]
    calc ∑ x ∈ s, x.1.1 * mb.1 x ≤ ∑ _x ∈ s, N * N := by
          refine Finset.sum_le_sum ?_
          intro a ha
          exact Nat.mul_le_mul (heBound a ha) (heExp a ha)
      _ = s.card * (N * N) := by simp [Finset.sum_const]
  have hsumO : (∑ a ∈ mb.2, a.1.1) ≤ mb.2.card * N := by
    calc (∑ a ∈ mb.2, a.1.1) ≤ ∑ _a ∈ mb.2, N := by
          exact Finset.sum_le_sum (fun a ha => hoBound a ha)
      _ = mb.2.card * N := by simp [Finset.sum_const]
  unfold coneBulkOrder
  calc mb.1.sum (fun a m => a.1.1 * m) + (∑ a ∈ mb.2, a.1.1)
      ≤ s.card * (N * N) + mb.2.card * N := Nat.add_le_add hsumE hsumO
    _ ≤ N * (N * N) + N * N :=
        Nat.add_le_add (Nat.mul_le_mul_right (N * N) hcardE)
          (Nat.mul_le_mul_right N hcardO)

/-- The positive cone-bulk ideal set is closed in the degreewise completion
topology, because every defining coefficient map is continuous to a discrete
target. -/
theorem isClosed_coneBulkPositiveSet
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (energy : M →+ ℕ) (p : ℕ) :
    @IsClosed _ (degreewiseCompletionTopology data.quotData)
      (coneBulkPositiveSet data energy p) := by
  classical
  let _ : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  have hclosed : ∀ (c : M) (mb : BulkIndex[d]),
      IsClosed {x : degreewiseBulkCoordinateCompletion data.quotData |
        coneBulkCoefficient data c mb x = 0} := by
    intro c mb
    let _ : TopologicalSpace S := ⊥
    have : DiscreteTopology S := discreteTopology_bot S
    have hcont : Continuous (degreewiseCompletionLevelLift data.quotData
        (coneBulkCoefficientLevel wt c mb)
        (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
        (coneTensorCoefficient_eq_zero_of_mem data c mb)) :=
      degreewiseCompletionLevelLift_continuous data.quotData
        (coneBulkCoefficientLevel wt c mb)
        (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
        (coneTensorCoefficient_eq_zero_of_mem data c mb)
    have hpre : IsClosed ((degreewiseCompletionLevelLift data.quotData
        (coneBulkCoefficientLevel wt c mb)
        (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
        (coneTensorCoefficient_eq_zero_of_mem data c mb)) ⁻¹' ({0} : Set S)) :=
      isClosed_singleton.preimage hcont
    have hset : {x : degreewiseBulkCoordinateCompletion data.quotData |
        coneBulkCoefficient data c mb x = 0} =
        (degreewiseCompletionLevelLift data.quotData
          (coneBulkCoefficientLevel wt c mb)
          (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
          (coneTensorCoefficient_eq_zero_of_mem data c mb)) ⁻¹' ({0} : Set S) := by
      ext x
      change (coneBulkCoefficient data c mb x = 0) ↔
        (degreewiseCompletionLevelLift data.quotData
          (coneBulkCoefficientLevel wt c mb)
          (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
          (coneTensorCoefficient_eq_zero_of_mem data c mb) x = 0)
      rw [coneBulkCoefficient_eq_levelLift]
    rw [hset]
    exact hpre
  have hset : coneBulkPositiveSet data energy p =
      ⋂ (i : {q : M × BulkIndex[d] // energy q.1 + coneBulkOrder q.2 < p}),
        {x : degreewiseBulkCoordinateCompletion data.quotData |
          coneBulkCoefficient data i.1.1 i.1.2 x = 0} := by
    ext x
    simp only [coneBulkPositiveSet, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hx i
      exact hx i.1.1 i.1.2 i.2
    · intro hx c mb hlt
      exact hx ⟨(c, mb), hlt⟩
  rw [hset]
  exact isClosed_iInter fun i => hclosed i.1.1 i.1.2

/-- For each native level there is a positive cone-bulk ideal set whose
coefficients vanishing implies vanishing at that native level. -/
theorem coneBulkPositiveSet_subset_nativeLevel
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (n : ℕ) :
    ∃ p, ∀ x, x ∈ coneBulkPositiveSet data energy p →
      x ∈ coneBulkNativeLevel data n := by
  classical
  let B : ℕ := (n + 1) * ((n + 1) * (n + 1)) + (n + 1) * (n + 1)
  refine ⟨(n + 2) + B + 1, ?_⟩
  intro x hx w
  let I := M × BulkIndex[d]
  let L : I → ℕ := fun i => coneBulkCoefficientLevel wt i.1 i.2
  let f : I → (ConePoly[R, S, M, d] →ₗ[R] S) :=
    fun i => coneTensorCoefficient (R := R) (S := S) (M := M) d i.1 i.2
  have hf : ∀ i, ∀ y ∈ data.J (L i), f i y = 0 :=
    fun i => coneTensorCoefficient_eq_zero_of_mem data i.1 i.2
  have htest : ∀ a : ConePoly[R, S, M, d],
      (∀ i, L i ≤ n + 2 → f i a = 0) → a ∈ data.J n := by
    intro a ha
    refine mem_level_of_coneTensorCoefficient_eq_zero data n a ?_
    intro q mb hq hmb
    exact ha (q, mb)
      (coneBulkCoefficientLevel_le_of_surviving (wt := wt) (d := d) q mb n hq hmb)
  have hzero : ∀ i, L i ≤ n + 2 →
      degreewiseCompletionLevelLift data.quotData (L i) (f i) (hf i) x = 0 := by
    rintro ⟨c, mb⟩ hLi
    dsimp only [L, f, hf] at hLi ⊢
    have hlevel := coneBulkCoefficientLevel_eq_natEnergy (wt := wt) (d := d) energy hwt c mb
    rw [hlevel] at hLi
    have henergy : energy c ≤ n + 2 := le_trans (le_max_left _ _) hLi
    have hbulkmax : max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
        (mb.2.sup fun a => a.1.1) ≤ n + 1 := by
      have h2 : max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
          (mb.2.sup fun a => a.1.1) + 1 ≤ n + 2 := le_trans (le_max_right _ _) hLi
      omega
    have hbulk : coneBulkOrder mb ≤ B := by
      apply coneBulkOrder_le_of_bound mb (n + 1)
      · intro a ha
        have h1 : max a.1.1 (mb.1 a) ≤
            mb.1.support.sup (fun a : EvenIdx[d] => max a.1.1 (mb.1 a)) :=
          Finset.le_sup (f := fun a : EvenIdx[d] => max a.1.1 (mb.1 a)) ha
        exact le_trans (le_max_left _ _)
          (le_trans h1 (le_trans (le_max_left _ _) hbulkmax))
      · intro a ha
        have h1 : max a.1.1 (mb.1 a) ≤
            mb.1.support.sup (fun a : EvenIdx[d] => max a.1.1 (mb.1 a)) :=
          Finset.le_sup (f := fun a : EvenIdx[d] => max a.1.1 (mb.1 a)) ha
        exact le_trans (le_max_right _ _)
          (le_trans h1 (le_trans (le_max_left _ _) hbulkmax))
      · intro a ha
        have h1 : a.1.1 ≤ mb.2.sup (fun a : OddIdx[d] => a.1.1) :=
          Finset.le_sup (f := fun a : OddIdx[d] => a.1.1) ha
        exact le_trans h1 (le_trans (le_max_right _ _) hbulkmax)
    have hlt : energy c + coneBulkOrder mb < (n + 2) + B + 1 := by
      have hsum : energy c + coneBulkOrder mb ≤ (n + 2) + B :=
        Nat.add_le_add henergy hbulk
      omega
    have hcoeff := hx c mb hlt
    rw [← coneBulkCoefficient_eq_levelLift data c mb x]
    exact hcoeff
  exact degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero data.quotData
    f hf n htest x hzero w

/-- For each positive cone-bulk ideal set there is a native level whose kernel
is contained in that ideal set. -/
theorem coneBulkNativeLevel_subset_positiveSet
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (p : ℕ) :
    ∃ n, ∀ x, x ∈ coneBulkNativeLevel data n →
      x ∈ coneBulkPositiveSet data energy p := by
  refine ⟨p, ?_⟩
  intro x hx c mb hlt
  have hLeven : ∀ a ∈ mb.1.support, max a.1.1 (mb.1 a) ≤ coneBulkOrder mb := by
    intro a ha
    have hterm : a.1.1 * mb.1 a ≤ coneBulkOrder mb := by
      have hsum := Finsupp.single_le_sum (f := mb.1) (g := fun a m => a.1.1 * m)
        (fun _ _ => Nat.zero_le _) a
      have hsingle : (Finsupp.single a (mb.1 a)).sum (fun a m => a.1.1 * m) = a.1.1 * mb.1 a := by
        simp
      rw [hsingle] at hsum
      unfold coneBulkOrder
      exact le_trans hsum (Nat.le_add_right _ _)
    have hpos : 0 < mb.1 a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
    exact max_le (le_trans (Nat.le_mul_of_pos_right a.1.1 hpos) hterm)
      (le_trans (Nat.le_mul_of_pos_left (mb.1 a) a.1.2) hterm)
  have hLodd : ∀ a ∈ mb.2, a.1.1 ≤ coneBulkOrder mb := by
    intro a ha
    have hsum := Finset.single_le_sum (f := fun a : OddIdx[d] => a.1.1)
      (fun _ _ => Nat.zero_le _) ha
    unfold coneBulkOrder
    exact le_trans hsum (Nat.le_add_left _ _)
  have hbulkmax : max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
      (mb.2.sup fun a => a.1.1) ≤ coneBulkOrder mb :=
    max_le (Finset.sup_le fun a ha => hLeven a ha)
      (Finset.sup_le fun a ha => hLodd a ha)
  have henergy : energy c < p := by omega
  have hbulk : coneBulkOrder mb < p := by omega
  have hLle : coneBulkCoefficientLevel wt c mb ≤ p := by
    rw [coneBulkCoefficientLevel_eq_natEnergy (wt := wt) (d := d) energy hwt c mb]
    exact max_le (by omega) (by omega)
  rw [coneBulkCoefficient_eq_levelLift data c mb x]
  apply degreewiseCompletionLevelLift_eq_zero_of_forall_limπ
  intro w
  have hanti := (data.quotData.quotientTower w).ker_limπ_antitone hLle
  exact hanti (by simpa using hx w)

end HodgeAtoms
