module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.cone_bulk_zero_restriction_continuous_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.completion_component_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped TensorProduct DirectSum

/-- The degree-`u` completion component of the canonical image of a homogeneous raw element
of degree `u` is its quotient sequence. -/
theorem component_canonicalMap_of_homogeneous_self
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (u : ℤ) (g : G u) :
    degreewiseCompletionComponent q
        (degreewiseCompletionCanonicalMap q (g : P)) u =
      TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) g :=
  degreewiseCompletionComponent_canonicalMap_coe q u g

/-- A different homogeneous completion component of the canonical image of a homogeneous
raw element is zero. -/
theorem component_canonicalMap_of_homogeneous_ne
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (u w : ℤ) (g : G u) (h : w ≠ u) :
    degreewiseCompletionComponent q
        (degreewiseCompletionCanonicalMap q (g : P)) w = 0 := by
  rw [degreewiseCompletionComponent_eq_component,
    degreewiseCompletionCanonicalMap_of_mem q u g]
  change ((DirectSum.of (fun i => ↥((q.quotientTower i).lim)) u
    (TauCeti.ModuleTower.toLimQuotients (K u) (q.kernel_antitone u) g)) w) = 0
  exact DirectSum.of_eq_of_ne u w _ h

/-- The degree-`w` component of the canonical image of a finite sum of homogeneous raw
elements is the quotient sequence of the `w`-summand when present, and zero otherwise. -/
theorem component_canonicalMap_finset_sum
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)}
    {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (s : Finset ℤ) (g : ∀ u : ℤ, G u) (w : ℤ) :
    degreewiseCompletionComponent q
        (degreewiseCompletionCanonicalMap q (∑ u ∈ s, (g u : P))) w =
      if w ∈ s then
        TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (g w)
      else 0 := by
  classical
  rw [map_sum, degreewiseCompletionComponent_eq_component]
  change DirectSum.component R ℤ
    (fun i => ↥((q.quotientTower i).lim)) w
    (∑ u ∈ s, degreewiseCompletionCanonicalMap q (g u : P)) = _
  have hsum : DirectSum.component R ℤ
      (fun i => ↥((q.quotientTower i).lim)) w
      (∑ u ∈ s, degreewiseCompletionCanonicalMap q (g u : P)) =
      ∑ u ∈ s, DirectSum.component R ℤ
        (fun i => ↥((q.quotientTower i).lim)) w
        (degreewiseCompletionCanonicalMap q (g u : P)) :=
    map_sum _ _ _
  rw [hsum]
  by_cases hw : w ∈ s
  · rw [if_pos hw, Finset.sum_eq_single w]
    · exact component_canonicalMap_of_homogeneous_self q w (g w)
    · intro u _ huw
      exact component_canonicalMap_of_homogeneous_ne q u w (g u)
        (fun hwu => huw hwu.symm)
    · intro h
      exact absurd hw h
  · rw [if_neg hw]
    apply Finset.sum_eq_zero
    intro u hu
    exact component_canonicalMap_of_homogeneous_ne q u w (g u)
      (fun hwu => hw (hwu ▸ hu))

/-- A completion endomorphism induced by a degree-preserving bulk linear substitution
sends elements whose completion has only degree `w` and parity `p` back to such elements. -/
theorem lift_preserves_degreeParity
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {L : ℕ} {j : Fin (L + 1) → {k : ℕ // 0 < k}} {hj : Function.Injective j}
    {Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ}
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (φ : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
      NatBulkSuperPolynomialAlgebra ℂ d)
    (hφ : ∀ k : {k : ℕ // 0 < k},
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    (paritySub : ZMod 2 → Submodule ℂ
      ((S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d))
    (hrawgraded : ∀ (u : ℤ)
      {x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d},
      x ∈ data.grading u →
        Algebra.TensorProduct.map
          (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈ data.grading u)
    (hrawparity : ∀ (p : ZMod 2)
      {x : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] NatBulkSuperPolynomialAlgebra ℂ d},
      x ∈ paritySub p →
        Algebra.TensorProduct.map
          (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ x ∈ paritySub p)
    (Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hLcanon : ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
        NatBulkSuperPolynomialAlgebra ℂ d,
      Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
        degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p))
    (hLcontrol : ∀ n : ℕ, ∃ m : ℕ,
      ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
        (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
          (degreewiseCompletionComponent data.quotData x w) = 0) →
        ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent data.quotData (Lhom x) w) = 0)
    (y : degreewiseBulkCoordinateCompletion data.quotData)
    (w : ℤ) (p : ZMod 2)
    (hzero : ∀ u : ℤ, u ≠ w →
      degreewiseCompletionComponent data.quotData y u = 0)
    (hlim : degreewiseLimitIn data.quotData (paritySub p) y) :
    (∀ u : ℤ, u ≠ w →
      degreewiseCompletionComponent data.quotData (Lhom y) u = 0) ∧
    degreewiseLimitIn data.quotData (paritySub p) (Lhom y) := by
  classical
  let P := (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
    NatBulkSuperPolynomialAlgebra ℂ d
  letI : Ring P := Algebra.TensorProduct.instRing
  let q := data.quotData
  let Pmap : P →ₐ[ℂ] P :=
    Algebra.TensorProduct.map
      (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ
  have hlevel : ∀ n : ℕ, ∃ (supp : Finset ℤ) (gB : ∀ v : ℤ, data.grading v)
      (p0 : P),
      (∀ v : ℤ, ((gB v : P) ∈ paritySub p)) ∧
      (Pmap p0 = ∑ v ∈ supp, (gB v : P)) ∧
      (∀ v : ℤ, (q.quotientTower v).limπ n
          (degreewiseCompletionComponent q (Lhom y) v) =
        (q.quotientTower v).limπ n
          (degreewiseCompletionComponent q
            (degreewiseCompletionCanonicalMap q (Pmap p0)) v)) ∧
      (∀ u : ℤ, degreewiseCompletionComponent q y u = 0 → u ∉ supp) := by
    intro n
    obtain ⟨m, hm⟩ := hLcontrol n
    let yDS : ⨁ v : ℤ, ↥((q.quotientTower v).lim) := y
    let supp : Finset ℤ := DFinsupp.support yDS
    let g : ∀ v : ℤ, data.grading v := fun v => Classical.choose (hlim v m)
    have hg_mem : ∀ v : ℤ, ((g v : P) ∈ paritySub p) :=
      fun v => (Classical.choose_spec (hlim v m)).1
    have hg_rep : ∀ v : ℤ,
        (q.quotientTower v).limπ m (degreewiseCompletionComponent q y v) =
        (q.quotientTower v).limπ m
          ((TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone v)) (g v)) :=
      fun v => (Classical.choose_spec (hlim v m)).2
    have hsupp_zero : ∀ u : ℤ,
        degreewiseCompletionComponent q y u = 0 → u ∉ supp := by
      intro u hu0 hus
      have hne : yDS u ≠ 0 := DFinsupp.mem_support_iff.mp hus
      apply hne
      show degreewiseCompletionComponent q y u = 0
      exact hu0
    let p0 : P := ∑ v ∈ supp, (g v : P)
    have hcanon_p_comp : ∀ v : ℤ,
        degreewiseCompletionComponent q
          (degreewiseCompletionCanonicalMap q p0) v =
        if v ∈ supp then
          (TauCeti.ModuleTower.toLimQuotients _ (q.kernel_antitone v)) (g v)
        else 0 := fun v => component_canonicalMap_finset_sum q supp g v
    have hdiff : ∀ v : ℤ, (q.quotientTower v).limπ m
        (degreewiseCompletionComponent q
          (y - degreewiseCompletionCanonicalMap q p0) v) = 0 := by
      intro v
      rw [degreewiseCompletionComponent_sub]
      rw [map_sub]
      rw [hcanon_p_comp v]
      by_cases hv : v ∈ supp
      · rw [if_pos hv]
        rw [hg_rep v, sub_self]
      · rw [if_neg hv]
        have hzero_v : degreewiseCompletionComponent q y v = 0 := by
          have hnot : yDS v = 0 := DFinsupp.notMem_support_iff.mp hv
          show degreewiseCompletionComponent q y v = 0
          exact hnot
        rw [hzero_v]
        exact sub_self ((q.quotientTower v).limπ m 0)
    have hcompL : ∀ v : ℤ, (q.quotientTower v).limπ n
        (degreewiseCompletionComponent q (Lhom y) v) =
        (q.quotientTower v).limπ n
          (degreewiseCompletionComponent q
            (degreewiseCompletionCanonicalMap q (Pmap p0)) v) := by
      intro v
      have hc := hm (y - degreewiseCompletionCanonicalMap q p0) hdiff v
      have hLdiff : Lhom (y - degreewiseCompletionCanonicalMap q p0) =
          Lhom y - degreewiseCompletionCanonicalMap q (Pmap p0) := by
        rw [map_sub, hLcanon p0]
      rw [hLdiff, degreewiseCompletionComponent_sub, map_sub] at hc
      exact sub_eq_zero.mp hc
    let gB : ∀ v : ℤ, data.grading v := fun v =>
      ⟨Pmap (g v : P), hrawgraded v (g v).2⟩
    have hgB_mem : ∀ v : ℤ, ((gB v : P) ∈ paritySub p) :=
      fun v => hrawparity p (hg_mem v)
    have hpB : Pmap p0 = ∑ v ∈ supp, (gB v : P) := by
      change Pmap (∑ v ∈ supp, (g v : P)) = _
      rw [map_sum]
    refine ⟨supp, gB, p0, ?_, hpB, ?_, hsupp_zero⟩
    · intro v
      exact hgB_mem v
    · intro v
      exact hcompL v
  constructor
  · intro u hu
    apply TauCeti.ModuleTower.lim_ext
    intro n
    obtain ⟨supp, gB, p0, hgB_mem, hpB, hcompEq, hsupp_zero⟩ := hlevel n
    have hu_not : u ∉ supp := hsupp_zero u (hzero u hu)
    have hcomp_canon_u : degreewiseCompletionComponent q
        (degreewiseCompletionCanonicalMap q (Pmap p0)) u = 0 := by
      rw [hpB, component_canonicalMap_finset_sum q supp gB u]
      exact if_neg hu_not
    have hEq := hcompEq u
    rw [hcomp_canon_u, map_zero] at hEq
    dsimp only [q] at hEq ⊢
    simpa using hEq
  · intro u n
    obtain ⟨supp, gB, p0, hgB_mem, hpB, hcompEq, hsupp_zero⟩ := hlevel n
    have hEq := hcompEq u
    by_cases hu : u ∈ supp
    · refine ⟨gB u, hgB_mem u, ?_⟩
      dsimp only [q] at hEq ⊢
      have hcomp := component_canonicalMap_finset_sum data.quotData supp gB u
      rw [hEq, hpB, hcomp]
      have hpos : u ∈ supp := hu
      rw [if_pos hpos]
    · refine ⟨0, zero_mem _, ?_⟩
      dsimp only [q] at hEq ⊢
      have hcomp := component_canonicalMap_finset_sum data.quotData supp gB u
      rw [hEq, hpB, hcomp, if_neg hu]
      simp

end HodgeAtoms
