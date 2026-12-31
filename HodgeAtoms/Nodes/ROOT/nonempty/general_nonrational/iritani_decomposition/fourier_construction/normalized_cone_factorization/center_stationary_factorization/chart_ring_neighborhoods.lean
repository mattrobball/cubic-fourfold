module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import Mathlib.Topology.Algebra.OpenSubgroup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.cone_bulk_parity_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api

public noncomputable section
open Filter
open scoped Topology DirectSum
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}

variable
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {N : ℕ} {dseq : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt dseq)
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

set_option quotPrecheck false
local notation "Chart" => ↥(chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading (tgt := tgt) (degC := degC) e bound hb0 hsup

/-- The chart weight filtration gives a basis of open homogeneous two-sided ideals. -/
theorem chartSubalgebra_homogeneous_neighborhoods
    [TopologicalSpace Chart] [IsTopologicalRing Chart]
    (δ : ℝ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hI2 : ∀ n, (I n).IsTwoSided)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart))) :
    ∀ U ∈ 𝓝 (0 : Chart), ∃ J : Ideal Chart, J.IsTwoSided ∧ J.IsHomogeneous Gr ∧
      IsOpen (J : Set Chart) ∧ (J : Set Chart) ⊆ U := by
  classical
  intro U hU
  obtain ⟨n, hn, hsub⟩ := hB.mem_iff.mp hU
  refine ⟨I n, hI2 n, ?_, (I n).toAddSubgroup.isOpen_of_mem_nhds (hB.mem_of_mem (i := n) hn), hsub⟩
  intro i x hx
  apply (hI n _).mpr
  intro c hc
  let C : Chart →+ ℂ := (chartCoeffHom tgt c).comp
    (chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup).val.toAddMonoidHom
  have hzero : ∀ j, chartIndexDegree degC c ≠ j →
      C (DirectSum.decompose Gr x j : Chart) = 0 := by
    intro j hj
    have hy := (mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup
      (DirectSum.decompose Gr x j : Chart) j).mp (SetLike.coe_mem _)
    exact chartCoeffHom_eq_zero_of_mem_grading_ne tgt (chartAmbientStructure_actual tgt) hy hj
  have hi : chartIndexDegree degC c = i := by
    by_contra h
    exact hc (hzero i h)
  apply (hI n x).mp hx c
  change C x ≠ 0
  have heq : C x = C (DirectSum.decompose Gr x i : Chart) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose Gr x, map_sum]
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact hzero j (fun h => hji (h.symm.trans hi))
    · intro h
      rw [DFinsupp.notMem_support_iff.mp h]
      exact map_zero C
  rw [heq]
  exact hc

/-- Level vanishing on a filtration ideal implies continuity of each discrete projection. -/
theorem chartSubalgebra_continuous_level
    [TopologicalSpace Chart] [IsTopologicalRing Chart]
    (I : ℕ → Ideal Chart)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (w : ℤ) (Nn : ℕ)
    (hz : ∃ M : ℕ, ∀ x : Chart, x ∈ I M →
      (tgt.quotData.quotientTower w).limπ Nn
        (degreewiseCompletionComponent tgt.quotData
          (chartAlgEquiv tgt (x : ↥tgt.algebra)) w) = 0) :
    @Continuous Chart _ _ ⊥ (fun x : Chart =>
      (tgt.quotData.quotientTower w).limπ Nn
        (degreewiseCompletionComponent tgt.quotData
          (chartAlgEquiv tgt (x : ↥tgt.algebra)) w)) := by
  obtain ⟨M, hM⟩ := hz
  let P := AddMonoidHom.mk'
    (fun y : ↥tgt.algebra => (tgt.quotData.quotientTower w).limπ Nn
      (degreewiseCompletionComponent tgt.quotData (chartAlgEquiv tgt y) w))
    (by
      intro a b
      rw [map_add, degreewiseCompletionComponent_add, map_add])
  let f := P.comp (chartSubalgebra (tgt := tgt) (degC := degC) e bound hb0 hsup).val.toAddMonoidHom
  let _ : TopologicalSpace ↥((tgt.quotData.quotientTower w).obj (Opposite.op Nn)) := ⊥
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro x
  refine (continuousAt_const (y := f x)).congr ?_
  have ht : Filter.Tendsto (fun y => y - x) (𝓝 x) (𝓝 (0 : Chart)) := by
    simpa only [sub_self] using ((continuous_sub_right x).continuousAt (x := x)).tendsto
  have hev : ∀ᶠ y in 𝓝 x, y - x ∈ I M :=
    ht.eventually (p := fun z => z ∈ I M) (hB.mem_of_mem (i := M) trivial)
  refine hev.mono ?_
  intro y hy
  have h : f (y - x) = 0 := hM _ hy
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm
/-- Vanishing of the constant coefficient puts the element in the first filtration ideal. -/
theorem chartSubalgebra_nilpotent_of_constant_zero
    [TopologicalSpace Chart]
    (δ : ℝ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hlower : ∀ i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup,
      i ≠ 0 → δ ≤ chartIndexWeight wt e bound i)
    (hnil : ∀ x : Chart, x ∈ I 1 → IsTopologicallyNilpotent x)
    (x : Chart) (hx : chartCoeffHom tgt 0 (x : ↥tgt.algebra) = 0) :
    IsTopologicallyNilpotent x := by
  apply hnil x
  apply (hI 1 x).mpr
  intro i hi
  rw [Nat.cast_one, one_mul]
  apply hlower i ((mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mp x.property i hi)
  intro he
  subst i
  exact hi hx

/-- At fixed total degree, only finitely many loop coefficients escape any neighborhood. -/
theorem chartSubalgebra_loop_finite
    [TopologicalSpace Chart]
    (δ : ℝ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := dseq) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    {ι : Type} [Finite ι] (deg : ι → ℤ) (w : ℤ) (p : ℤ → ι → ZMod 2)
    (x : ℤ → ι → Chart)
    (hx : ∀ k a, x k a ∈ Gr (w - deg a - 2 * k, p k a)) :
    ∀ U ∈ 𝓝 (0 : Chart), {j : ℤ × ι | x j.1 j.2 ∉ U}.Finite := by
  classical
  intro U hU
  obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hU
  let f : ℤ × ι → ℤ × ι := fun j => (w - deg j.2 - 2 * j.1, j.2)
  have hf : Function.Injective f := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    have hab : a = b := congrArg Prod.snd h
    subst b
    have hkl : w - deg a - 2 * k = w - deg a - 2 * l := congrArg Prod.fst h
    exact Prod.ext (show k = l by omega) rfl
  have hS := (hfin ((n : ℝ) * δ)).image (fun i => (chartIndexDegree degC i).1)
  apply ((hS.prod (Set.finite_univ (α := ι))).preimage hf.injOn).subset
  rintro ⟨k, a⟩ hout
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hbad
  apply hout
  apply hn
  apply (hI n (x k a)).mpr
  intro i hi
  have ha := (mem_chartSubalgebra_iff tgt e bound hb0 hsup _).mp (x k a).property i hi
  have hm := (mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup _ _).mp (hx k a)
  have hd : chartIndexDegree degC i = (w - deg a - 2 * k, p k a) := by
    by_contra hne
    exact hi (chartCoeffHom_eq_zero_of_mem_grading_ne tgt (chartAmbientStructure_actual tgt) hm hne)
  by_contra hlt
  exact hbad ⟨i, ⟨ha, not_le.mp hlt⟩, congrArg Prod.fst hd⟩

end HodgeAtoms


open scoped TensorProduct DirectSum
namespace HodgeAtoms.BlowupCoefficientRings

/-- A completed homogeneous element admits raw representatives at each level in the span
of tensors with matching total degree and matching bulk parity. -/
theorem coneBulk_bidegree_representatives
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : Type} [Ring A] [Algebra R A]
    (e : A ≃ₐ[R] coneBulkCompletedAlgebra data)
    {grading : ℤ × ZMod 2 → Submodule R A} {𝒜 : ZMod 2 → Submodule R A} {F : ℕ → Ideal A}
    (h : IsActualConeBulkStructure data e grading 𝒜 F)
    (w : ℤ) (p : ZMod 2) (x : A) (hx : x ∈ grading (w, p)) (n : ℕ) :
    ∃ y : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d,
      y ∈ Submodule.span R {z | ∃ a b c : ℤ, a + b + c = w ∧
        ∃ s ∈ GS a, ∃ m ∈ AddMonoidAlgebra.gradeBy R degM b,
          ∃ t ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d (c, p),
            z = (s ⊗ₜ[R] m) ⊗ₜ[R] t} ∧
      (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData (e x) w) =
      (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData
          (degreewiseCompletionCanonicalMap data.quotData y) w) := by
  classical
  let B := NatBulkSuperPolynomialAlgebra R d
  let SM := S ⊗[R] AddMonoidAlgebra R M
  let P := SM ⊗[R] B
  let H := CountableSuperPolynomialAlgebra.homogeneousComponent R d
  let T : Submodule R P := Submodule.span R {z | ∃ a b c : ℤ, a + b + c = w ∧
    ∃ s ∈ GS a, ∃ m ∈ AddMonoidAlgebra.gradeBy R degM b,
      ∃ t ∈ H (c, p), z = (s ⊗ₜ[R] m) ⊗ₜ[R] t}
  have hs := (isActualConeBulkStructure_iff data e grading 𝒜 F).mp h
  obtain ⟨y, hy, heq⟩ := ((hs.1 w p x).mp hx).2 w n
  obtain ⟨⟨π, _, hcomp, hfix, _⟩, _⟩ := coneBulkCompletion_parity_split data
  refine ⟨y.val, ?_, ?_⟩
  · change y.val ∈ T
    rw [← (hfix p y.val).mp hy]
    obtain ⟨hS, hg⟩ := data.grading_eq
    let G : TauCeti.InternalGrading R S ℤ := ⟨GS, hS⟩
    let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading R B ℤ :=
      ⟨fun c => ⨆ q : ZMod 2, H (c, q), (superPolyBulkFiltration R d).2.1⟩
    have hle : data.grading w ≤ T.comap (π p) := by
      rw [hg]
      apply (G.tensorProduct GM).tensorProduct_piece_le_of_add_eq GB
      intro u c huc sm hsm t ht
      let L := (TensorProduct.mk R SM B).flip t
      refine G.tensorProduct_piece_le_of_add_eq GM
        (C := (T.comap (π p)).comap L) ?_ hsm
      intro a b hab s hs' m hm
      let K := TensorProduct.mk R SM B (s ⊗ₜ[R] m)
      have hbulk : (⨆ q : ZMod 2, H (c, q)) ≤ (T.comap (π p)).comap K := by
        apply iSup_le
        intro q z hz
        let v : P := (s ⊗ₜ[R] m) ⊗ₜ[R] z
        have hq : π q v = v := by
          apply (hfix q v).mp
          let f := bulkSuperParityEquiv R d
          have hz' : z ∈ ⨆ i : ℤ, H (i, q) := (le_iSup (fun i => H (i, q)) c) hz
          exact Submodule.subset_span ⟨s, trivial, m, f z, ⟨z, hz', rfl⟩, rfl⟩
        change π p v ∈ T
        by_cases hp : p = q
        · subst q
          rw [hq]
          exact Submodule.subset_span ⟨a, b, c, by rw [hab, huc], s, hs', m, hm, z, hz, rfl⟩
        · have hv := hcomp p q v
          rw [hq, ite_eq_right hp] at hv
          rw [hv]
          exact T.zero_mem
      exact hbulk ht
    exact hle y.property
  · rw [degreewiseCompletionCanonicalMap_of_mem data.quotData w y]
    refine heq.trans ?_
    apply congrArg ((data.quotData.quotientTower w).limπ n)
    exact (DirectSum.of_eq_same (β := fun i => ↥((data.quotData.quotientTower i).lim)) w _).symm

end HodgeAtoms.BlowupCoefficientRings
