module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_graded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_linear_substitution_superpoly_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.controlled_into_completion_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration.api.ideal_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct Topology DirectSum

/-- The raw endomorphism of the tensor algebra induced by a bulk superpolynomial substitution
preserves the total integer grading of cone-bulk completion data. -/
theorem bulkLinearRawMap_graded
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}} {hj : Function.Injective j}
    {Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    (w : ℤ) {x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d}
    (hx : x ∈ data.grading w) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈
      data.grading w := by
  classical
  let GB : TauCeti.InternalGrading ℂ (NatBulkSuperPolynomialAlgebra ℂ d) ℤ :=
    ⟨fun u => ⨆ p : ZMod 2,
        CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p),
      (BlowupCoefficientRings.superPolyBulkFiltration ℂ d).2.1⟩
  have hGB : ∀ u : ℤ, GB.piece u ≤ (GB.piece u).comap φ.toLinearMap := by
    intro u
    apply iSup_le
    intro p
    intro y hy
    show φ y ∈ GB.piece u
    exact le_iSup (fun p =>
      CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p)) p
      (bulkLinearSubstitutionSuperPolyGraded j hj Mmat hM φ hφ (u, p) y hy)
  let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
  rw [hgrad_eq] at hx ⊢
  let GS_ig : TauCeti.InternalGrading ℂ S ℤ := ⟨GS, hS_int⟩
  let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
  refine GSM.tensorProduct_piece_le_of_add_eq GB
    (C := ((GSM.tensorProduct GB).piece w).comap
      (Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ).toLinearMap)
    (fun u₁ u₂ hu sm hsm b hb => ?_) hx
  change Algebra.TensorProduct.map
      (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ (sm ⊗ₜ[ℂ] b) ∈
    (GSM.tensorProduct GB).piece w
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hu]
  exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm (hGB u₂ hb)

/-- The raw endomorphism of the tensor algebra induced by a bulk superpolynomial substitution
that is continuous for the bulk ideal filtration maps every joint ideal into a joint ideal. -/
theorem bulkLinearRawMap_J_bound
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}} {hj : Function.Injective j}
    {Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ] NatBulkSuperPolynomialAlgebra ℂ d)
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k) :
    ∀ n : ℕ, ∃ m : ℕ,
      ∀ x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d,
        x ∈ data.J m →
          Algebra.TensorProduct.map (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈
            data.J n := by
  classical
  intro n
  obtain ⟨mb, hmb⟩ :=
    bulkLinearSubstitutionSuperPolyFiltration j hj Mmat hM φ hφ n
  refine ⟨max mb n, fun x hx => ?_⟩
  have hJ := data.J_eq
  have hJBanti : Antitone (superPolyBulkFiltration ℂ d).1 :=
    antitone_nat_of_succ_le (superPolyBulkFiltration ℂ d).2.2.2.2.1
  have hx' : x ∈ Submodule.span ℂ
      {p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d |
        ∃ (s : S) (mm : AddMonoidAlgebra ℂ M)
          (b : NatBulkSuperPolynomialAlgebra ℂ d),
          p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
            (mm ∈ AddMonoidAlgebra.supported ℂ ℂ
                {a : M | ((max mb n + 1 : ℕ) : ℝ) ≤ wt a} ∨
              b ∈ (superPolyBulkFiltration ℂ d).1 (max mb n))} := by
    rw [← hJ (max mb n)]
    exact hx
  have hgoal : Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈ Submodule.span ℂ
      {p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d |
        ∃ (s : S) (mm : AddMonoidAlgebra ℂ M)
          (b : NatBulkSuperPolynomialAlgebra ℂ d),
          p = (s ⊗ₜ[ℂ] mm) ⊗ₜ[ℂ] b ∧
            (mm ∈ AddMonoidAlgebra.supported ℂ ℂ
                {a : M | ((n + 1 : ℕ) : ℝ) ≤ wt a} ∨
              b ∈ (superPolyBulkFiltration ℂ d).1 n)} := by
    induction hx' using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨s, mm, b, rfl, hcase⟩ := hy
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        apply Submodule.subset_span
        refine ⟨s, mm, φ b, rfl, ?_⟩
        rcases hcase with hmm | hb
        · left
          refine AddMonoidAlgebra.supported_mono (s :=
            {a : M | ((max mb n + 1 : ℕ) : ℝ) ≤ wt a})
            (t := {a : M | ((n + 1 : ℕ) : ℝ) ≤ wt a}) ?_ hmm
          intro a ha
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((max mb n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (le_max_right mb n) 1
          exact le_trans hcast ha
        · right
          exact hmb b (hJBanti (le_max_left mb n) hb)
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | add y z hy hz ihy ihz =>
        have hyJ : y ∈ data.J (max mb n) := by
          rw [← hJ (max mb n)] at hy
          exact hy
        have hzJ : z ∈ data.J (max mb n) := by
          rw [← hJ (max mb n)] at hz
          exact hz
        rw [map_add]
        exact add_mem (ihy hyJ) (ihz hzJ)
    | smul c y hy ih =>
        have hyJ : y ∈ data.J (max mb n) := by
          rw [← hJ (max mb n)] at hy
          exact hy
        rw [map_smul]
        exact (Submodule.span ℂ _).smul_mem c (ih hyJ)
  have hgoal' : Algebra.TensorProduct.map
        (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈
      (data.J n).restrictScalars ℂ := by
    rw [hJ n]
    exact hgoal
  exact hgoal'

/-- The homogeneous completion component is additive for subtraction. -/
theorem degreewiseCompletionComponent_sub
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (x y : degreewiseBulkCoordinateCompletion q) (w : ℤ) :
    degreewiseCompletionComponent q (x - y) w =
      degreewiseCompletionComponent q x w -
        degreewiseCompletionComponent q y w := by
  unfold degreewiseCompletionComponent
  exact map_sub (DirectSum.component R ℤ
    (fun i => ↥((q.quotientTower i).lim)) w) x y

/-- A map of a graded completion that is contractive for all truncation levels is continuous
for the completion topology. -/
theorem continuous_of_truncation_control
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (σ : degreewiseBulkCoordinateCompletion q →ₐ[R]
      degreewiseBulkCoordinateCompletion q)
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ,
      ∀ x : degreewiseBulkCoordinateCompletion q,
        (∀ w : ℤ, (q.quotientTower w).limπ m
          (degreewiseCompletionComponent q x w) = 0) →
        ∀ w : ℤ, (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (σ x) w) = 0) :
    @Continuous _ _ (degreewiseCompletionTopology q) (degreewiseCompletionTopology q) σ := by
  classical
  let C := degreewiseBulkCoordinateCompletion q
  let trunc (n : ℕ) (x : C) : (w : ℤ) → (q.quotientTower w).obj (Opposite.op n) :=
    fun w => (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)
  have hnhds : ∀ x : C, @nhds C (degreewiseCompletionTopology q) x =
      ⨅ n : ℕ, Filter.comap (trunc n) (pure (trunc n x)) := by
    intro x
    change @nhds C (⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : C) (w : ℤ) =>
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w)) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology ((w : ℤ) → (q.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  let : TopologicalSpace C := degreewiseCompletionTopology q
  have htrunc_sub : ∀ n (x y : C),
      trunc n (x - y) = trunc n x - trunc n y := by
    intro n x y
    funext w
    change (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (x - y) w) =
      (q.quotientTower w).limπ n (degreewiseCompletionComponent q x w) -
        (q.quotientTower w).limπ n (degreewiseCompletionComponent q y w)
    rw [degreewiseCompletionComponent_sub]
    exact map_sub ((q.quotientTower w).limπ n) _ _
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto σ (𝓝 x) (𝓝 (σ x))
  rw [hnhds x, hnhds (σ x), Filter.tendsto_iInf]
  intro n
  obtain ⟨m, hm⟩ := hcontrol n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem m
    (Filter.preimage_mem_comap (m := trunc m) (t := {trunc m x}) (by simp))] with y hy
  change trunc m y = trunc m x at hy
  have hdiff : trunc m (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hz : ∀ w : ℤ, (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (σ (y - x)) w) = 0 := by
    apply hm (y - x)
    intro w
    exact congrFun hdiff w
  have hσy_sub : σ (y - x) = σ y - σ x := map_sub σ y x
  have hz' : trunc n (σ y) = trunc n (σ x) := by
    funext w
    have hw : (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (σ y - σ x) w) = 0 := by
      rw [← hσy_sub]
      exact hz w
    have hw' : (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (σ y) w) -
        (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (σ x) w) = 0 := by
      rw [← map_sub]
      change (q.quotientTower w).limπ n
        (degreewiseCompletionComponent q (σ y - σ x) w) = 0 at hw
      rw [← degreewiseCompletionComponent_sub]
      exact hw
    exact sub_eq_zero.mp hw'
  exact hz'

/-- The canonical map sends an element of the level-`n` ideal to an element whose level-`n`
quotient projections vanish in every degree. -/
theorem limπ_canonicalMap_eq_zero_of_mem_J
    {R : Type*} [CommRing R] {P : Type*} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (n : ℕ) {y : P} (hy : y ∈ J n) (w : ℤ) :
    (q.quotientTower w).limπ n
      (degreewiseCompletionComponent q (degreewiseCompletionCanonicalMap q y) w) = 0 := by
  classical
  letI : GradedAlgebra G :=
    { toDecomposition := q.internal.chooseDecomposition
      one_mem := q.one_mem
      mul_mem := fun {u v} _ _ hx hy => hmul u v ⟨_, hx⟩ ⟨_, hy⟩ }
  have hcomp_mem : (DirectSum.decompose G y w : P) ∈ J n :=
    (q.homogeneous n) w hy
  let sup := (DirectSum.decompose G y).support
  have hcanon_sum : degreewiseCompletionCanonicalMap q y =
      ∑ u ∈ sup, DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
        (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
          (DirectSum.decompose G y u)) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose G y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact degreewiseCompletionCanonicalMap_of_mem q u (DirectSum.decompose G y u)
  have hcomp_eq : degreewiseCompletionComponent q
      (degreewiseCompletionCanonicalMap q y) w =
      TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
        (DirectSum.decompose G y w) := by
    rw [hcanon_sum]
    change DirectSum.component R ℤ
      (fun i => ↥((q.quotientTower i).lim)) w
      (∑ u ∈ sup, DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
        (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
          (DirectSum.decompose G y u))) = _
    rw [map_sum]
    by_cases hw : w ∈ sup
    · rw [Finset.sum_eq_single w]
      · change ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) w)
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
            (DirectSum.decompose G y w))) w = _
        exact DirectSum.of_eq_same w _
      · intro u _ huw
        change ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u)
          (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
            (DirectSum.decompose G y u))) w = 0
        exact DirectSum.of_eq_of_ne u w _
          (by exact fun h => huw h.symm)
      · intro h
        exact absurd hw h
    · have hzero : DirectSum.decompose G y w = 0 :=
        DFinsupp.notMem_support_iff.mp hw
      rw [hzero, map_zero]
      apply Finset.sum_eq_zero
      intro u hu
      have huw : u ≠ w := fun h => hw (h ▸ hu)
      change ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u)
        (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u)
          (DirectSum.decompose G y u))) w = 0
      exact DirectSum.of_eq_of_ne u w _
        (by exact fun h => huw h.symm)
  rw [hcomp_eq]
  have hmem : DirectSum.decompose G y w ∈ K w n :=
    (q.kernel_iff w n (DirectSum.decompose G y w)).mpr hcomp_mem
  have hlimπ : (q.quotientTower w).limπ n
      (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)
        (DirectSum.decompose G y w)) =
      TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n
        (DirectSum.decompose G y w) :=
    LinearMap.congr_fun
      (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) n)
      (DirectSum.decompose G y w)
  rw [hlimπ]
  exact (TauCeti.ModuleTower.quotientsπ_eq_zero_iff
    (K w) (q.kernel_antitone w)).mpr hmem

/-- A degree-preserving bulk linear substitution on the superpolynomial factor lifts to a
completion map with canonical-map formula, uniform truncation control, and dense polynomial
approximation. -/
theorem exists_bulkLinearCompletionAlgHom
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}} {hj : Function.Injective j}
    {Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α)) :
    ∃ (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
          NatBulkSuperPolynomialAlgebra ℂ d)
      (Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
        degreewiseBulkCoordinateCompletion data.quotData),
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
          (degreewiseCompletionTopology data.quotData) Lhom ∧
      (∀ k : {k : ℕ // 0 < k},
        φ (natBulkGenerator ℂ d k) =
          bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k) ∧
      (∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d,
        Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
          degreewiseCompletionCanonicalMap data.quotData
            (Algebra.TensorProduct.map
              (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p)) ∧
      (∀ n : ℕ, ∃ m : ℕ,
        ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
          (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
            (degreewiseCompletionComponent data.quotData x w) = 0) →
          ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
            (degreewiseCompletionComponent data.quotData (Lhom x) w) = 0) ∧
      (∀ x : degreewiseBulkCoordinateCompletion data.quotData, ∀ n : ℕ,
        ∃ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
            NatBulkSuperPolynomialAlgebra ℂ d,
          ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
            (degreewiseCompletionComponent data.quotData
              (Lhom x - degreewiseCompletionCanonicalMap data.quotData
                (Algebra.TensorProduct.map
                  (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p)) w) = 0) := by
  classical
  obtain ⟨φ, hφ⟩ := bulkLinearSubstitutionSuperPolyMap (d := d) j hj Mmat hM
  let Pmap : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
      (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d :=
    Algebra.TensorProduct.map
      (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ
  let q := data.quotData
  let φc : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion q :=
    (degreewiseCompletionCanonicalMap q).comp Pmap
  have hgraded : ∀ (w : ℤ)
      (p : data.grading w) (u : ℤ), u ≠ w →
      degreewiseCompletionComponent q (φc p.1) u = 0 := by
    intro w p u hu
    change degreewiseCompletionComponent q
      (degreewiseCompletionCanonicalMap q (Pmap p.1)) u = 0
    have hmem : Pmap p.1 ∈ data.grading w :=
      bulkLinearRawMap_graded (hj := hj) data hM φ hφ w p.2
    rw [degreewiseCompletionComponent_eq_component,
      degreewiseCompletionCanonicalMap_of_mem q w ⟨Pmap p.1, hmem⟩]
    exact DirectSum.of_eq_of_ne w u _ hu
  have hcontrol : ∀ n : ℕ, ∃ m : ℕ,
      ∀ x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        NatBulkSuperPolynomialAlgebra ℂ d,
        x ∈ data.J m → ∀ w : ℤ,
        (q.quotientTower w).limπ n
          (degreewiseCompletionComponent q (φc x) w) = 0 := by
    intro n
    obtain ⟨m, hm⟩ := bulkLinearRawMap_J_bound (hj := hj) data hM φ hφ n
    refine ⟨m, fun x hx w => ?_⟩
    exact limπ_canonicalMap_eq_zero_of_mem_J q n (hm x hx) w
  obtain ⟨Lhom, hcanon, hLcontrol, hLapprox⟩ :=
    controlledIntoCompletionAlgHom q q φc hgraded hcontrol
  have hcont : @Continuous _ _
      (degreewiseCompletionTopology q) (degreewiseCompletionTopology q) Lhom :=
    continuous_of_truncation_control q Lhom hLcontrol
  refine ⟨φ, Lhom, hcont, hφ, fun p => hcanon p, hLcontrol, hLapprox⟩

end HodgeAtoms

