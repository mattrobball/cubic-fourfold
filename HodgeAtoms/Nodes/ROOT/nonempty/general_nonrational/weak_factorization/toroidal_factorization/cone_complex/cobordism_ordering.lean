module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.circuit_iff
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers

/-!
# Ordering the circuits of a projective cobordism

The circuits of a projective simplicial cobordism ordered by slope give a sequence of
subdivisions from the lower to the upper boundary by successive closed star exchanges
(Abramovich-Matsuki-Rashid, Definition 4.2, Propositions 4.4 and 6.1; Matsuki's erratum).
-/

public section

namespace HodgeAtoms

universe u

open Filter Topology TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- A global circuit of a cobordism: a cell together with a circuit of its fan.
This is a transparent renaming of the sigma type of circuits. -/
abbrev OrderingCircuit : Type u :=
  Σ c : K.Cell, {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) // IsCircuit B c τ}

/-- `τ` over the cell `c` is a copy of the global circuit `x`: it is a circuit of `B.fan c`
representing the same global cone of `B` as `x`. -/
def IsOrderingCircuitCopy (x : OrderingCircuit B) (c : K.Cell)
    (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) : Prop :=
  IsCircuit B c τ ∧ ∃ (hτ : τ ∈ (B.fan c).cones) (hx : x.2.1 ∈ (B.fan x.1).cones),
    (⟨c, τ, hτ⟩ : B.CellCone).toGlobal = (⟨x.1, x.2.1, hx⟩ : B.CellCone).toGlobal

/-- The closed star of a global circuit in one cell: the faces of the cones of `B.fan c`
that contain a copy of the circuit as a face. -/
def OrderingStar (x : OrderingCircuit B) (c : K.Cell) :
    Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
  {ρ | ∃ γ ∈ (B.fan c).cones, (∃ σ, IsOrderingCircuitCopy B x c σ ∧ σ.IsFaceOf γ) ∧
    ρ.IsFaceOf γ}

/-- The closed star of a global circuit in one cell, as a subfan of `B.fan c`: the fan
with the same lattice map as `B.fan c` whose cones are the cones of `OrderingStar B x c`. -/
def OrderingStarFan (x : OrderingCircuit B) (c : K.Cell) : Fan (K.heightLattice c) :=
  (B.fan c).subfan (OrderingStar B x c)
    (by
      rintro ρ ⟨γ, hγ, -, hργ⟩
      exact (B.fan c).mem_of_isFaceOf hγ hργ)
    (by
      intro σ τ hσ hτσ
      obtain ⟨γ, hγ, hcopy, hσγ⟩ := hσ
      exact ⟨γ, hγ, hcopy, hτσ.trans hσγ⟩)

/-- The lower (`w = (0, -1)`) or upper (`w = (0, 1)`) boundary of the closed star of a
global circuit, projected to the orthant of the cell: the projections of the boundary
cones in direction `w` of the closed-star subfan `OrderingStarFan B x c`, that is, of the
cones of the star having a point `p` in no proper face of the cone such that `p + ε • w`
lies outside the support of the star subfan for all sufficiently small `ε > 0`. -/
def OrderingStarBoundary (x : OrderingCircuit B) (c : K.Cell) (w : (K.rays c → ℝ) × ℝ) :
    Set (PointedCone ℝ (K.rays c → ℝ)) :=
  (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
    fanBoundaryCones (OrderingStarFan B x c) w

/-- The remaining family at stage `k` in cell `c`: the upper boundary cones of `B` over `c`
together with the closed stars over `c` of the circuits `σ j` with `k.val ≤ j.val`
(the circuits `σ_{k+1}, …, σ_m` in 1-based notation). -/
def OrderingRemaining {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1)) (c : K.Cell) :
    Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
  fanBoundaryCones (B.fan c) (0, 1) ∪
    {γ | ∃ j : Fin m, k.val ≤ j.val ∧ γ ∈ OrderingStar B (σ j) c}

private lemma orderingRemaining_sub {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1))
    (c : K.Cell) : OrderingRemaining B σ k c ⊆ (B.fan c).cones := by
  rintro γ (h | ⟨j, -, hj⟩)
  · exact (mem_fanBoundaryCones.1 h).1
  · obtain ⟨ρ, hρ, -, hργ⟩ := hj
    exact (B.fan c).mem_of_isFaceOf hρ hργ

private lemma orderingRemaining_face {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1))
    (c : K.Cell) {γ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ OrderingRemaining B σ k c)
    (hτγ : τ.IsFaceOf γ) : τ ∈ OrderingRemaining B σ k c := by
  rcases hγ with h | ⟨j, hjle, ρ, hρ, hc, hγρ⟩
  · exact Or.inl (B.upper_mem_of_isFaceOf c γ h τ hτγ)
  · exact Or.inr ⟨j, hjle, ρ, hρ, hc, hτγ.trans hγρ⟩

/-- The remaining family at stage `k` in cell `c`, as a subfan of the fan of `B` over `c`. -/
def OrderingRemainingFan {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1))
    (c : K.Cell) : Fan (K.heightLattice c) :=
  (B.fan c).subfan (OrderingRemaining B σ k c) (orderingRemaining_sub B σ k c)
    (fun _ _ hγ hτγ => orderingRemaining_face B σ k c hγ hτγ)

/-- The lower boundary cones of the remaining family at stage `k` in cell `c`: the cones of
the family having a point `p` in their relative interior such that `p + ε • (0, -1)` lies
outside the support of the family for all sufficiently small `ε > 0`, as for
`fanBoundaryCones`. -/
def OrderingCutBoundary {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1)) (c : K.Cell) :
    Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
  fanBoundaryCones (OrderingRemainingFan B σ k c) (0, -1)

/-- The cut at stage `k` in cell `c`, projected to the orthant of `c`: the projection of the
lower boundary cones of the remaining family. -/
def OrderingCut {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1)) (c : K.Cell) :
    Set (PointedCone ℝ (K.rays c → ℝ)) :=
  (fun γ => γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) '' OrderingCutBoundary B σ k c

private lemma mem_cone_add_smul_of_isFaceOf_of_isRelInt {V : Type*} [AddCommGroup V] [Module ℝ V]
    {γ ρ : PointedCone ℝ V} (hγ : γ.IsSimplicial) (hργ : ρ.IsFaceOf γ)
    {q' q w : V} (hq' : q' ∈ ρ)
    (hrel' : ∀ F : PointedCone ℝ V, F.IsFaceOf ρ → F ≠ ρ → q' ∉ F)
    (hq : q ∈ ρ) {ε : ℝ} (hε : 0 < ε) (hqw : q + ε • w ∈ γ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, q' + η • w ∈ γ := by
  classical
  obtain ⟨s, hsfin, hsli, rfl⟩ := hγ
  have hv : LinearIndependent ℝ ((↑) : s → V) := hsli.linearIndependent
  have hrange : PointedCone.hull ℝ s = PointedCone.hull ℝ (Set.range ((↑) : s → V)) := by simp
  let A : Set s := {a | (a : V) ∈ ρ}
  have hρ_eq : ρ = PointedCone.hull ℝ (((↑) : s → V) '' A) := by
    rw [hργ.eq_hull_inter_of_eq_hull rfl]
    congr 1; ext x; simp [A, and_comm]
  have : Fintype s := hsfin.fintype
  obtain ⟨α, hαA, hα0, hαsum⟩ :=
    PointedCone.mem_hull_image_iff_sum.1 (hρ_eq ▸ hq')
  obtain ⟨δ, hδA, hδ0, hδsum⟩ :=
    PointedCone.mem_hull_image_iff_sum.1 (hρ_eq ▸ hq)
  obtain ⟨β, -, hβ0, hβsum⟩ :=
    PointedCone.mem_hull_image_iff_sum.1
      (by simpa [Set.image_univ] using hqw : q + ε • w ∈ PointedCone.hull ℝ (((↑) : s → V) '' Set.univ))
  have hαpos : ∀ a ∈ A, 0 < α a := by
    intro a ha
    refine lt_of_le_of_ne (hα0 a) fun h0 => ?_
    let F : PointedCone ℝ V := PointedCone.hull ℝ (((↑) : s → V) '' (A \ {a}))
    have hFγ : F.IsFaceOf (PointedCone.hull ℝ s) := PointedCone.isFaceOf_hull_image hv hrange _
    have hFρ : F.IsFaceOf ρ := by
      refine ⟨hρ_eq ▸ Submodule.span_mono (Set.image_mono Set.sdiff_subset), ?_⟩
      intro x y t hx hy ht hxy
      exact hFγ.mem_of_smul_add_mem (hργ.le hx) (hργ.le hy) ht hxy
    have hFne : F ≠ ρ := by
      intro heq
      have hmem : (a : V) ∈ F := heq ▸ ha
      exact ((PointedCone.apply_mem_hull_image_iff hv).1 hmem).2 rfl
    have hq'F : q' ∈ F := PointedCone.mem_hull_image_iff_sum.2
      ⟨α, fun b hb => by
        by_cases hbA : b ∈ A
        · have hba : b = a := by_contra fun hne => hb ⟨hbA, hne⟩
          exact hba ▸ h0.symm
        · exact hαA b hbA, hα0, hαsum⟩
    exact hrel' F hFρ hFne hq'F
  have hbound : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η < η₀ →
      ∀ a : s, 0 ≤ α a + (η / ε) * (β a - δ a) := by
    let T : Finset s := Finset.univ.filter fun a => β a < δ a
    by_cases hT : T.Nonempty
    · refine ⟨ε * (T.inf' hT fun a => α a / (δ a - β a)), ?_, ?_⟩
      · refine mul_pos hε ((Finset.lt_inf'_iff hT).2 fun a ha => ?_)
        have hda : β a < δ a := (Finset.mem_filter.1 ha).2
        have haA : a ∈ A := by
          by_contra hna
          have := hδA a hna
          linarith [hβ0 a]
        exact div_pos (hαpos a haA) (sub_pos.2 hda)
      · intro η hη0 hηlt a
        by_cases ha : a ∈ T
        · have hda : 0 < δ a - β a := sub_pos.2 (Finset.mem_filter.1 ha).2
          have hle : T.inf' hT (fun a => α a / (δ a - β a)) ≤ α a / (δ a - β a) :=
            Finset.inf'_le _ ha
          have h1 : η / ε < α a / (δ a - β a) := by
            rw [div_lt_iff₀ hε]
            nlinarith
          have h2 : (η / ε) * (δ a - β a) < α a := (lt_div_iff₀ hda).1 h1
          linarith
        · have hle : δ a ≤ β a := not_lt.1 fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          have := mul_nonneg (div_nonneg hη0.le hε.le) (sub_nonneg.2 hle)
          linarith [hα0 a]
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      refine ⟨1, zero_lt_one, fun η hη0 _ a => ?_⟩
      have hle : δ a ≤ β a := by
        by_contra hlt
        have : a ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩
        simp [hT] at this
      have := mul_nonneg (div_nonneg hη0.le hε.le) (sub_nonneg.2 hle)
      linarith [hα0 a]
  obtain ⟨η₀, hη₀, hnonneg⟩ := hbound
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η ⟨hη0, hηlt⟩
  have hmem : q' + η • w ∈ PointedCone.hull ℝ (((↑) : s → V) '' Set.univ) := by
    refine PointedCone.mem_hull_image_iff_sum.2
      ⟨fun a => α a + (η / ε) * (β a - δ a), fun _ h => (h trivial).elim, hnonneg η hη0 hηlt, ?_⟩
    have hw : η • w = (η / ε) • ((q + ε • w) - q) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hε.ne']
    rw [hw, ← hαsum, ← hβsum, ← hδsum, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul, smul_smul, ← add_smul]
  simpa [Set.image_univ] using hmem

private lemma fiber_isClosed_and_near {B : K.Cobordism} (hB : B.IsProjective) :
    (∀ (c : K.Cell) (v : K.rays c → ℝ) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ (B.fan c).cones → IsClosed {t : ℝ | (v, t) ∈ σ}) ∧
    (∀ (c : K.Cell) (q : (K.rays c → ℝ) × ℝ) (s δ : ℝ), 0 < δ →
      (∀ ε ∈ Set.Ioc 0 δ, (q.1, q.2 + ε * s) ∈ (B.fan c).support) →
      ∃ η ∈ (B.fan c).cones, q ∈ η ∧ ∃ ε ∈ Set.Ioc 0 δ, (q.1, q.2 + ε * s) ∈ η) := by
  classical
  obtain ⟨ψ, -, hψ⟩ := isProjective_iff.1 hB
  choose m _ hm using hψ
  have hclosed : ∀ (c : K.Cell) (v : K.rays c → ℝ) (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      σ ∈ (B.fan c).cones → IsClosed {t : ℝ | (v, t) ∈ σ} := by
    intro c v σ hσ
    by_cases hv : 0 ≤ v
    · obtain ⟨a, b, -, hab⟩ := B.fiber_segment c v hv
      have heq : {t : ℝ | (v, t) ∈ σ} =
          Set.Icc a b ∩ ⋂ τ : {τ // τ ∈ (B.fan c).cones},
            {t : ℝ | m c τ.1 τ.2 (v, t) ≤ m c σ hσ (v, t)} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
        constructor
        · intro ht
          have hsupp : (v, t) ∈ (B.fan c).support := (B.fan c).subset_support hσ ht
          refine ⟨hab ▸ hsupp, fun τ hτ => ?_⟩
          have h1 := (hm c σ hσ (v, t) hsupp).2.2 ht
          have h2 := (hm c τ hτ (v, t) hsupp).1
          linarith
        · rintro ⟨ht, hle⟩
          have hsupp : (v, t) ∈ (B.fan c).support := by
            rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab]; exact ht
          obtain ⟨τ, hτ, htτ⟩ := (B.fan c).mem_support.1 hsupp
          have h1 := (hm c τ hτ (v, t) hsupp).2.2 htτ
          have h2 := (hm c σ hσ (v, t) hsupp).1
          exact (hm c σ hσ (v, t) hsupp).2.1 (by linarith [hle τ hτ])
      rw [heq]
      refine isClosed_Icc.inter (isClosed_iInter fun τ => ?_)
      have hcont : ∀ (L : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ), Continuous (fun t : ℝ => L (v, t)) := by
        intro L
        have : (fun t : ℝ => L (v, t)) = fun t => L (v, 0) + t * L (0, 1) := by
          funext t
          have hvt : (v, t) = (v, 0) + t • (0, 1) := by ext <;> simp
          rw [hvt, map_add, map_smul, smul_eq_mul]
        rw [this]
        exact continuous_const.add (continuous_id.mul continuous_const)
      exact isClosed_le (hcont _) (hcont _)
    · have hempty : {t : ℝ | (v, t) ∈ σ} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ht
        have hmem : v ∈ Prod.fst '' (B.fan c).support := ⟨(v, t), (B.fan c).subset_support hσ ht, rfl⟩
        rw [B.image_support c] at hmem
        exact hv ((PointedCone.mem_positive _ _).1 hmem)
      rw [hempty]
      exact isClosed_empty
  refine ⟨hclosed, fun c q s δ hδ hmem => ?_⟩
  let f : ℕ → ℝ := fun n => δ / (n + 1 : ℝ)
  have hf_mem : ∀ n : ℕ, f n ∈ Set.Ioc 0 δ := fun n => by
    have hn : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    refine ⟨div_pos hδ hn, (div_le_iff₀ hn).2 ?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  choose η hηm hηq using fun n => (B.fan c).mem_support.1 (hmem (f n) (hf_mem n))
  let g : ℕ → {σ // σ ∈ (B.fan c).cones} := fun n => ⟨η n, hηm n⟩
  have : Finite {σ // σ ∈ (B.fan c).cones} := (B.fan c).finite_cones.to_subtype
  obtain ⟨⟨η₀, hη₀m⟩, hinf⟩ := Finite.exists_infinite_fiber g
  have hS_inf : (g ⁻¹' {⟨η₀, hη₀m⟩}).Infinite := Set.infinite_coe_iff.1 hinf
  obtain ⟨n₀, hn₀⟩ := hS_inf.nonempty
  have hn₀_eq : η n₀ = η₀ := congrArg Subtype.val hn₀
  refine ⟨η₀, hη₀m, ?_, f n₀, hf_mem n₀, hn₀_eq ▸ hηq n₀⟩
  have hcl := hclosed c q.1 η₀ hη₀m
  by_contra hq_not
  have hq2 : q.2 ∈ {t : ℝ | (q.1, t) ∈ η₀}ᶜ := by simpa using hq_not
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl q.2 hq2
  obtain ⟨N, hN⟩ := exists_nat_gt (δ * |s| / r)
  obtain ⟨n, hnS, hNn⟩ := hS_inf.exists_gt N
  have hneq : η n = η₀ := congrArg Subtype.val hnS
  have hdist : dist (q.2 + f n * s) q.2 < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (hf_mem n).1,
      show f n = δ / (n + 1 : ℝ) from rfl, div_mul_eq_mul_div,
      div_lt_iff₀ (Nat.cast_add_one_pos n)]
    have hN1 : δ * |s| < (N : ℝ) * r := (div_lt_iff₀ hr).1 hN
    have hNn' : (N : ℝ) < n := Nat.cast_lt.2 hNn
    nlinarith
  exact hball hdist (hneq ▸ hηq n)

/-- The circuits of a simplicial cobordism with a strictly convex support function `ψ`
(supporting forms `suppForm`), listed by increasing slope `suppForm (0, 1)`: every circuit is a
copy of exactly one listed circuit, the slope of every cone containing a copy of the `i`-th
circuit is `s i`, the stars are vertically ordered as the list, and each star is vertically
convex. -/
theorem cobordism_ordering_enum_of {B : K.Cobordism}
    (ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ)
    (hψ_compat : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v))
    (suppForm : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      γ ∈ (B.fan c).cones → ((K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ))
    (hsuppForm : ∀ (c : K.Cell) (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hγ : γ ∈ (B.fan c).cones), ∀ v ∈ (B.fan c).support,
        suppForm c γ hγ v ≤ ψ c v ∧ (suppForm c γ hγ v = ψ c v ↔ v ∈ γ)) :
    ∃ (m : ℕ) (σ : Fin m → OrderingCircuit B) (s : Fin m → ℝ), Monotone s ∧
      (∀ (i : Fin m) (c : K.Cell) (τ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
        IsOrderingCircuitCopy B (σ i) c τ → (hγ : γ ∈ (B.fan c).cones) → τ ≤ γ →
          suppForm c γ hγ (0, 1) = s i) ∧
      (∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ) ∧
      (∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
        ¬ IsOrderingCircuitCopy B (σ j) c τ) ∧
      (∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
        p ∈ (OrderingStarFan B (σ i) c).support →
        q ∈ (OrderingStarFan B (σ j) c).support →
        p.1 = q.1 → p.2 < q.2 → i.val ≤ j.val) ∧
      (∀ (i : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
        p ∈ (OrderingStarFan B (σ i) c).support →
        q ∈ (OrderingStarFan B (σ i) c).support →
        p.1 = q.1 → p.2 ≤ q.2 →
        ∀ t ∈ Set.Icc p.2 q.2, (p.1, t) ∈ (OrderingStarFan B (σ i) c).support) := by
  classical
  -- Two linear functionals agreeing on a π-dependent cone have the same value at (0, 1).
  have hslope_eq_of_eqOn : ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      {γ : PointedCone ℝ (E × ℝ)} (hd : IsPiDependent γ)
      {L₁ L₂ : E × ℝ →ₗ[ℝ] ℝ}, (∀ v ∈ γ, L₁ v = L₂ v) → L₁ (0, 1) = L₂ (0, 1) := by
    intro E _ _ γ hd L₁ L₂ heq
    have h01 : ((0, 1) : E × ℝ) ∈ Submodule.span ℝ (γ : Set (E × ℝ)) :=
      isPiDependent_iff_mem_span.1 hd
    have hle : Submodule.span ℝ (γ : Set (E × ℝ)) ≤ LinearMap.eqLocus L₁ L₂ :=
      Submodule.span_le.2 heq
    exact hle h01
  -- Slope of a cell cone in B.
  let cellSlope (x : B.CellCone) : ℝ := suppForm x.cell x.cone x.mem (0, 1)
  have hcellSlope_eq : ∀ {c : K.Cell} {γ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
      (hγ : γ ∈ (B.fan c).cones) (hτ : τ ∈ (B.fan c).cones) (hτγ : τ ≤ γ) (hd : IsPiDependent τ),
      cellSlope ⟨c, γ, hγ⟩ = cellSlope ⟨c, τ, hτ⟩ := by
    intro c γ τ hγ hτ hτγ hd
    refine hslope_eq_of_eqOn hd fun v hv => ?_
    have h1 := (hsuppForm c γ hγ v ((B.fan c).subset_support hγ (hτγ hv))).2.2 (hτγ hv)
    have h2 := (hsuppForm c τ hτ v ((B.fan c).subset_support hτ hv)).2.2 hv
    exact h1.trans h2.symm
  have hcellSlope_res : ∀ {x y : B.CellCone}, x.IsFaceRestriction y → IsPiDependent x.cone →
      cellSlope x = cellSlope y := by
    intro x y hxy hxd
    obtain ⟨hf, hsub, hvan, heq⟩ := CellCone.isFaceRestriction_iff.1 hxy
    let rTot : (K.rays x.cell → ℝ) × ℝ →ₗ[ℝ] (K.rays y.cell → ℝ) × ℝ :=
      (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id
    have hcomp : suppForm x.cell x.cone x.mem (0, 1) =
        ((suppForm y.cell y.cone y.mem).comp rTot) (0, 1) := by
      refine hslope_eq_of_eqOn hxd fun v hv => ?_
      have hvs : v ∈ (B.fan x.cell).support := (B.fan x.cell).subset_support x.mem hv
      have h1 := (hsuppForm x.cell x.cone x.mem v hvs).2.2 hv
      have hrvs : rTot v ∈ (B.fan y.cell).support :=
        (B.fan y.cell).subset_support y.mem (heq ▸ ⟨v, hv, rfl⟩)
      have h2 := (hsuppForm y.cell y.cone y.mem (rTot v) hrvs).2.2 (heq ▸ ⟨v, hv, rfl⟩)
      have h3 := hψ_compat x.cell y.cell hsub hf v hvs (hvan v hv)
      exact h1.trans (h3.trans h2.symm)
    simpa [cellSlope, rTot] using hcomp
  have hcellSlope_toGlobal : ∀ {x y : B.CellCone}, x.toGlobal = y.toGlobal →
      IsCircuit B x.cell x.cone → cellSlope x = cellSlope y ∧ IsCircuit B y.cell y.cone := by
    intro x y hxy hxc
    have hrel := CellCone.toGlobal_eq_toGlobal_iff.1 hxy
    have step : ∀ a b : B.CellCone, Relation.EqvGen CellCone.IsFaceRestriction a b →
        (IsCircuit B a.cell a.cone ↔ IsCircuit B b.cell b.cone) ∧
        (IsCircuit B a.cell a.cone → cellSlope a = cellSlope b) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        refine ⟨isCircuit_iff_of_isFaceRestriction h, fun ha => hcellSlope_res h (isCircuit_iff.1 ha).1.2⟩
      | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
      | symm a b _ ih =>
        exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
      | trans a b c _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun ha => (ih₁.2 ha).trans (ih₂.2 (ih₁.1.1 ha))⟩
    exact ⟨(step x y hrel).2 hxc, (step x y hrel).1.1 hxc⟩
  -- Enumerate global circuits sorted by slope.
  let GCirc : Set B.GlobalCone :=
    {g | ∃ (c : K.Cell) (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hc : IsCircuit B c τ),
      (⟨c, τ, (isCircuit_iff.1 hc).1.1⟩ : B.CellCone).toGlobal = g}
  have : Fintype GCirc := Fintype.ofFinite GCirc
  let e : Fin (Fintype.card GCirc) ≃ GCirc := (Fintype.equivFin GCirc).symm
  let rawSlope (g : GCirc) : ℝ := cellSlope ⟨g.2.choose, g.2.choose_spec.choose,
    (isCircuit_iff.1 g.2.choose_spec.choose_spec.choose).1.1⟩
  have hrawSlope_eq : ∀ (g : GCirc) (c : K.Cell) (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
      (hτ : τ ∈ (B.fan c).cones), (⟨c, τ, hτ⟩ : B.CellCone).toGlobal = g.1 →
      cellSlope ⟨c, τ, hτ⟩ = rawSlope g := by
    intro g c τ hτ htg
    have h0 := g.2.choose_spec.choose_spec.choose
    have h0g := g.2.choose_spec.choose_spec.choose_spec
    exact (hcellSlope_toGlobal (h0g.trans htg.symm) h0).1.symm
  let perm := Tuple.sort (fun i => rawSlope (e i))
  let m := Fintype.card GCirc
  let σ : Fin m → OrderingCircuit B := fun i =>
    let g := e (perm i)
    ⟨g.2.choose, g.2.choose_spec.choose, g.2.choose_spec.choose_spec.choose⟩
  have hσ_global : ∀ i : Fin m, (⟨(σ i).1, (σ i).2.1, (isCircuit_iff.1 (σ i).2.2).1.1⟩ : B.CellCone).toGlobal =
      (e (perm i)).1 := fun i => (e (perm i)).2.choose_spec.choose_spec.choose_spec
  have hcopy_iff : ∀ (i : Fin m) (c : K.Cell) (τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      IsOrderingCircuitCopy B (σ i) c τ ↔
        ∃ (hc : IsCircuit B c τ),
          (⟨c, τ, (isCircuit_iff.1 hc).1.1⟩ : B.CellCone).toGlobal = (e (perm i)).1 := by
    intro i c τ
    constructor
    · rintro ⟨hc, hτ, hx, htg⟩
      refine ⟨hc, ?_⟩
      simpa [hσ_global i] using htg
    · rintro ⟨hc, htg⟩
      refine ⟨hc, (isCircuit_iff.1 hc).1.1, (isCircuit_iff.1 (σ i).2.2).1.1, ?_⟩
      simpa [hσ_global i] using htg
  have hcov : ∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ := by
    intro c τ hc
    let g : GCirc := ⟨(⟨c, τ, (isCircuit_iff.1 hc).1.1⟩ : B.CellCone).toGlobal, c, τ, hc, rfl⟩
    refine ⟨perm.symm (e.symm g), (hcopy_iff _ c τ).2 ⟨hc, ?_⟩⟩
    simp [g]
  have hdisj : ∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
      ¬ IsOrderingCircuitCopy B (σ j) c τ := by
    intro i j hij c τ hi hj
    obtain ⟨hc, hgi⟩ := (hcopy_iff i c τ).1 hi
    obtain ⟨_, hgj⟩ := (hcopy_iff j c τ).1 hj
    apply hij
    have : e (perm i) = e (perm j) := Subtype.ext (hgi.symm.trans hgj)
    exact perm.injective (e.injective this)
  have hmono : Monotone (fun i => rawSlope (e (perm i))) :=
    Tuple.monotone_sort (fun i => rawSlope (e i))
  -- Key slope comparison on a vertical fiber.
  have hcmp : ∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
      p ∈ (OrderingStarFan B (σ i) c).support →
      q ∈ (OrderingStarFan B (σ j) c).support →
      p.1 = q.1 → p.2 < q.2 →
      (i = j ∧ ∃ γ ∈ OrderingStar B (σ i) c, p ∈ γ ∧ q ∈ γ) ∨
        rawSlope (e (perm i)) < rawSlope (e (perm j)) := by
    intro i j c p q hp hq hpq hlt
    obtain ⟨ρ₁, ⟨γ₁, hγ₁m, ⟨τ₁, hτ₁copy, hτ₁γ₁⟩, hρ₁γ₁⟩, hpρ₁⟩ := (OrderingStarFan B (σ i) c).mem_support.1 hp
    obtain ⟨ρ₂, ⟨γ₂, hγ₂m, ⟨τ₂, hτ₂copy, hτ₂γ₂⟩, hρ₂γ₂⟩, hqρ₂⟩ := (OrderingStarFan B (σ j) c).mem_support.1 hq
    have hpγ₁ : p ∈ γ₁ := hρ₁γ₁.le hpρ₁
    have hqγ₂ : q ∈ γ₂ := hρ₂γ₂.le hqρ₂
    have hps : p ∈ (B.fan c).support := (B.fan c).subset_support hγ₁m hpγ₁
    have hqs : q ∈ (B.fan c).support := (B.fan c).subset_support hγ₂m hqγ₂
    obtain ⟨hτ₁c, hτ₁g⟩ := (hcopy_iff i c τ₁).1 hτ₁copy
    obtain ⟨hτ₂c, hτ₂g⟩ := (hcopy_iff j c τ₂).1 hτ₂copy
    have hs₁ : suppForm c γ₁ hγ₁m (0, 1) = rawSlope (e (perm i)) :=
      (hcellSlope_eq hγ₁m (isCircuit_iff.1 hτ₁c).1.1 hτ₁γ₁.le (isCircuit_iff.1 hτ₁c).1.2).trans
        (hrawSlope_eq _ c τ₁ _ hτ₁g)
    have hs₂ : suppForm c γ₂ hγ₂m (0, 1) = rawSlope (e (perm j)) :=
      (hcellSlope_eq hγ₂m (isCircuit_iff.1 hτ₂c).1.1 hτ₂γ₂.le (isCircuit_iff.1 hτ₂c).1.2).trans
        (hrawSlope_eq _ c τ₂ _ hτ₂g)
    have hdiff : q = p + (q.2 - p.2) • (0, 1) := by ext <;> simp [hpq]
    have hδ : 0 < q.2 - p.2 := sub_pos.2 hlt
    have hm₁p := (hsuppForm c γ₁ hγ₁m p hps).2.2 hpγ₁
    have hm₁q := (hsuppForm c γ₁ hγ₁m q hqs).1
    have hm₂q := (hsuppForm c γ₂ hγ₂m q hqs).2.2 hqγ₂
    have hm₂p := (hsuppForm c γ₂ hγ₂m p hps).1
    have he₁ : suppForm c γ₁ hγ₁m q = ψ c p + (q.2 - p.2) * rawSlope (e (perm i)) := by
      conv_lhs => rw [hdiff]
      rw [map_add, map_smul, smul_eq_mul, hm₁p, hs₁]
    have he₂ : suppForm c γ₂ hγ₂m q = suppForm c γ₂ hγ₂m p + (q.2 - p.2) * rawSlope (e (perm j)) := by
      conv_lhs => rw [hdiff]
      rw [map_add, map_smul, smul_eq_mul, hs₂]
    by_cases hlt_s : rawSlope (e (perm i)) < rawSlope (e (perm j))
    · exact Or.inr hlt_s
    · have hle_s : rawSlope (e (perm i)) ≤ rawSlope (e (perm j)) := by nlinarith
      have heq_s : rawSlope (e (perm i)) = rawSlope (e (perm j)) := le_antisymm hle_s (not_lt.1 hlt_s)
      have hqγ₁ : q ∈ γ₁ := (hsuppForm c γ₁ hγ₁m q hqs).2.1 (by nlinarith)
      have hpγ₂ : p ∈ γ₂ := (hsuppForm c γ₂ hγ₂m p hps).2.1 (by nlinarith)
      have hinf_m : γ₁ ⊓ γ₂ ∈ (B.fan c).cones := (B.fan c).inf_mem hγ₁m hγ₂m
      have hinf_d : IsPiDependent (γ₁ ⊓ γ₂) := by
        rw [isPiDependent_iff]
        intro hinj
        have := hinj ⟨hpγ₁, hpγ₂⟩ ⟨hqγ₁, hqγ₂⟩ hpq
        exact hlt.ne (congrArg Prod.snd this)
      let τ₀ := piCircuit (γ₁ ⊓ γ₂) (B.isSimplicial c _ hinf_m) hinf_d
      have hτ₀ : IsCircuit B c τ₀ ∧ τ₀ ≤ γ₁ ⊓ γ₂ :=
        (B.isCircuit_and_le_iff_eq_piCircuit c hinf_m hinf_d τ₀).2 rfl
      have hτ₁_eq : τ₀ = τ₁ :=
        (B.isCircuit_and_le_iff_eq_piCircuit c hγ₁m (by
          rw [isPiDependent_iff]; intro hinj; exact hlt.ne (congrArg Prod.snd (hinj hpγ₁ hqγ₁ hpq))) τ₀).1
          ⟨hτ₀.1, hτ₀.2.trans inf_le_left⟩ |>.trans
        ((B.isCircuit_and_le_iff_eq_piCircuit c hγ₁m (by
          rw [isPiDependent_iff]; intro hinj; exact hlt.ne (congrArg Prod.snd (hinj hpγ₁ hqγ₁ hpq))) τ₁).1
          ⟨hτ₁c, hτ₁γ₁.le⟩).symm
      have hτ₂_eq : τ₀ = τ₂ :=
        (B.isCircuit_and_le_iff_eq_piCircuit c hγ₂m (by
          rw [isPiDependent_iff]; intro hinj; exact hlt.ne (congrArg Prod.snd (hinj hpγ₂ hqγ₂ hpq))) τ₀).1
          ⟨hτ₀.1, hτ₀.2.trans inf_le_right⟩ |>.trans
        ((B.isCircuit_and_le_iff_eq_piCircuit c hγ₂m (by
          rw [isPiDependent_iff]; intro hinj; exact hlt.ne (congrArg Prod.snd (hinj hpγ₂ hqγ₂ hpq))) τ₂).1
          ⟨hτ₂c, hτ₂γ₂.le⟩).symm
      have hij : i = j := by
        by_contra hne
        exact hdisj i j hne c τ₀ (hτ₁_eq ▸ hτ₁copy) (hτ₂_eq ▸ hτ₂copy)
      exact Or.inl ⟨hij, γ₁, ⟨γ₁, hγ₁m, ⟨τ₁, hτ₁copy, hτ₁γ₁⟩, PointedCone.IsFaceOf.refl _⟩, hpγ₁, hqγ₁⟩
  have hslope : ∀ (i : Fin m) (c : K.Cell) (τ γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)),
      IsOrderingCircuitCopy B (σ i) c τ → (hγ : γ ∈ (B.fan c).cones) → τ ≤ γ →
        suppForm c γ hγ (0, 1) = rawSlope (e (perm i)) := by
    intro i c τ γ hτ hγ hτγ
    obtain ⟨hτc, hτg⟩ := (hcopy_iff i c τ).1 hτ
    exact (hcellSlope_eq hγ (isCircuit_iff.1 hτc).1.1 hτγ (isCircuit_iff.1 hτc).1.2).trans
      (hrawSlope_eq _ c τ _ hτg)
  refine ⟨m, σ, fun i => rawSlope (e (perm i)), hmono, hslope, hcov, hdisj, ?_, ?_⟩
  · intro i j c p q hp hq hpq hlt
    rcases hcmp i j c p q hp hq hpq hlt with ⟨hij, -⟩ | hlt_s
    · exact le_of_eq (congrArg Fin.val hij)
    · by_contra hnot
      have := hmono (show j ≤ i from Fin.le_def.2 (not_le.1 hnot).le)
      linarith
  · intro i c p q hp hq hpq hle t ht
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : t = p.2 := le_antisymm (heq ▸ ht.2) ht.1
      simpa [this] using hp
    · rcases hcmp i i c p q hp hq hpq hlt with ⟨-, γ, hγ, hpγ, hqγ⟩ | hlt_s
      · refine (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ, hγ, ?_⟩
        have hδ : 0 < q.2 - p.2 := sub_pos.2 hlt
        let a : ℝ := (q.2 - t) / (q.2 - p.2)
        let b : ℝ := (t - p.2) / (q.2 - p.2)
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 ht.2) hδ.le
        have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 ht.1) hδ.le
        have hpt : (p.1, t) = a • p + b • q := by
          ext r
          · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, hpq]
            field_simp [hδ.ne']
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, a, b]
            field_simp [hδ.ne']
            ring
        rw [hpt]
        exact γ.add_mem (PointedCone.smul_mem γ ha hpγ) (PointedCone.smul_mem γ hb hqγ)
      · exact (lt_irrefl _ hlt_s).elim

private lemma cobordism_ordering_enum {B : K.Cobordism} (hB : B.IsProjective) :
    ∃ (m : ℕ) (σ : Fin m → OrderingCircuit B),
      (∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ) ∧
      (∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
        ¬ IsOrderingCircuitCopy B (σ j) c τ) ∧
      (∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
        p ∈ (OrderingStarFan B (σ i) c).support →
        q ∈ (OrderingStarFan B (σ j) c).support →
        p.1 = q.1 → p.2 < q.2 → i.val ≤ j.val) ∧
      (∀ (i : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
        p ∈ (OrderingStarFan B (σ i) c).support →
        q ∈ (OrderingStarFan B (σ i) c).support →
        p.1 = q.1 → p.2 ≤ q.2 →
        ∀ t ∈ Set.Icc p.2 q.2, (p.1, t) ∈ (OrderingStarFan B (σ i) c).support) := by
  obtain ⟨ψ, hψ_compat, hψ_supp⟩ := isProjective_iff.1 hB
  choose suppForm _ hsuppForm using hψ_supp
  obtain ⟨m, σ, -, -, -, h⟩ := cobordism_ordering_enum_of ψ hψ_compat suppForm hsuppForm
  exact ⟨m, σ, h⟩

private def OrderingLower {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1)) (c : K.Cell) :
    Set (PointedCone ℝ ((K.rays c → ℝ) × ℝ)) :=
  fanBoundaryCones (B.fan c) (0, -1) ∪
    {γ | ∃ j : Fin m, j.val < k.val ∧ γ ∈ OrderingStar B (σ j) c}

private lemma cobordism_ordering_dichotomy {B : K.Cobordism} (hB : B.IsProjective)
    {m : ℕ} (σ : Fin m → OrderingCircuit B)
    (hcov : ∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ)
    (hord : ∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
      p ∈ (OrderingStarFan B (σ i) c).support →
      q ∈ (OrderingStarFan B (σ j) c).support →
      p.1 = q.1 → p.2 < q.2 → i.val ≤ j.val) :
    ∃ g : Fin (m + 1) → ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
      (∀ k c, OrderingCutBoundary B σ k c = OrderingLower B σ k c ∩ OrderingRemaining B σ k c) ∧
      (∀ k c γ, γ ∈ OrderingLower B σ k c ∩ OrderingRemaining B σ k c ↔
        γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g k c q.1) ∧
      (∀ k c (v : K.rays c → ℝ) (_ : 0 ≤ v) (a b : ℝ), a ≤ b →
        {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b →
        g k c v ∈ Set.Icc a b ∧
        {t : ℝ | ∃ γ ∈ OrderingLower B σ k c, (v, t) ∈ γ} = Set.Icc a (g k c v) ∧
        {t : ℝ | ∃ γ ∈ OrderingRemaining B σ k c, (v, t) ∈ γ} = Set.Icc (g k c v) b) ∧
      (∀ c γ, γ ∈ fanBoundaryCones (B.fan c) (0, -1) ↔
        γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g 0 c q.1) ∧
      (∀ c γ, γ ∈ fanBoundaryCones (B.fan c) (0, 1) ↔
        γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g (Fin.last m) c q.1) ∧
      (∀ (k : Fin (m + 1)) (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        g k d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = g k c v) := by
  classical
  obtain ⟨hclosed, hnear⟩ := fiber_isClosed_and_near hB
  -- Subfan properties of OrderingStar, OrderingLower, OrderingRemaining.
  have hstar_sub : ∀ x c, OrderingStar B x c ⊆ (B.fan c).cones := by
    rintro x c ρ ⟨γ, hγ, -, hργ⟩; exact (B.fan c).mem_of_isFaceOf hγ hργ
  have hstar_face : ∀ x c {ρ τ}, ρ ∈ OrderingStar B x c → τ.IsFaceOf ρ → τ ∈ OrderingStar B x c := by
    rintro x c ρ τ ⟨γ, hγ, hc, hργ⟩ hτρ; exact ⟨γ, hγ, hc, hτρ.trans hργ⟩
  have hL_sub : ∀ k c, OrderingLower B σ k c ⊆ (B.fan c).cones := by
    rintro k c γ (h | ⟨j, -, hj⟩)
    · exact (mem_fanBoundaryCones.1 h).1
    · exact hstar_sub _ c hj
  have hR_sub : ∀ k c, OrderingRemaining B σ k c ⊆ (B.fan c).cones := by
    rintro k c γ (h | ⟨j, -, hj⟩)
    · exact (mem_fanBoundaryCones.1 h).1
    · exact hstar_sub _ c hj
  have hL_face : ∀ k c {γ τ}, γ ∈ OrderingLower B σ k c → τ.IsFaceOf γ →
      τ ∈ OrderingLower B σ k c := by
    rintro k c γ τ (h | ⟨j, hjlt, hj⟩) hτγ
    · exact Or.inl (B.lower_mem_of_isFaceOf c γ h τ hτγ)
    · exact Or.inr ⟨j, hjlt, hstar_face _ c hj hτγ⟩
  have hR_face : ∀ k c {γ τ}, γ ∈ OrderingRemaining B σ k c → τ.IsFaceOf γ →
      τ ∈ OrderingRemaining B σ k c := by
    rintro k c γ τ (h | ⟨j, hjle, hj⟩) hτγ
    · exact Or.inl (B.upper_mem_of_isFaceOf c γ h τ hτγ)
    · exact Or.inr ⟨j, hjle, hstar_face _ c hj hτγ⟩
  have hfst_nonneg : ∀ c {γ}, γ ∈ (B.fan c).cones → ∀ {q}, q ∈ γ → 0 ≤ q.1 := by
    intro c γ hγ q hq
    have hmem : q.1 ∈ Prod.fst '' (B.fan c).support := ⟨q, (B.fan c).subset_support hγ hq, rfl⟩
    rw [B.image_support c] at hmem
    exact (PointedCone.mem_positive _ _).1 hmem
  -- Boundary characterization in terms of fiber endpoints.
  have hlow_pt : ∀ c {γ}, γ ∈ fanBoundaryCones (B.fan c) (0, -1) → ∀ {q}, q ∈ γ →
      ∀ a b : ℝ, {t : ℝ | (q.1, t) ∈ (B.fan c).support} = Set.Icc a b → q.2 = a := by
    intro c γ hγ q hq a b hab
    obtain ⟨ρ, hργ, hqρ, hrel⟩ := exists_face_isRelInt hq
    have hρb := B.lower_mem_of_isFaceOf c γ hγ ρ hργ
    obtain ⟨hρm, q', hq'ρ, hrel', hev⟩ := mem_fanBoundaryCones.1 hρb
    have hqs : q.2 ∈ Set.Icc a b := by
      have : (q.1, q.2) ∈ (B.fan c).support := (B.fan c).subset_support hρm hqρ
      rwa [← Set.mem_ofPred_eq (p := fun t => (q.1, t) ∈ (B.fan c).support), hab] at this
    by_contra hne
    have hlt : a < q.2 := lt_of_le_of_ne hqs.1 (Ne.symm hne)
    obtain ⟨η, hηm, hqη, ε, hε, hqεη⟩ := hnear c q (-1) (q.2 - a) (sub_pos.2 hlt) fun ε hε => by
      rw [← Set.mem_ofPred_eq (p := fun t => (q.1, t) ∈ (B.fan c).support), hab]
      exact ⟨by linarith [hε.2], by linarith [hε.1, hqs.2]⟩
    have hρη : ρ.IsFaceOf η := isFaceOf_of_isRelInt_mem hρm hηm hqρ hrel hqη
    have hqw : q + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) ∈ η := by
      have : q + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) = (q.1, q.2 + ε * (-1)) := by ext <;> simp
      rwa [this]
    have hev_in := mem_cone_add_smul_of_isFaceOf_of_isRelInt (B.isSimplicial c η hηm) hρη hq'ρ hrel' hqρ hε.1 hqw
    obtain ⟨δ, h1, h2⟩ := (hev_in.and hev).exists
    exact h2 ((B.fan c).subset_support hηm h1)
  have hup_pt : ∀ c {γ}, γ ∈ fanBoundaryCones (B.fan c) (0, 1) → ∀ {q}, q ∈ γ →
      ∀ a b : ℝ, {t : ℝ | (q.1, t) ∈ (B.fan c).support} = Set.Icc a b → q.2 = b := by
    intro c γ hγ q hq a b hab
    obtain ⟨ρ, hργ, hqρ, hrel⟩ := exists_face_isRelInt hq
    have hρb := B.upper_mem_of_isFaceOf c γ hγ ρ hργ
    obtain ⟨hρm, q', hq'ρ, hrel', hev⟩ := mem_fanBoundaryCones.1 hρb
    have hqs : q.2 ∈ Set.Icc a b := by
      have : (q.1, q.2) ∈ (B.fan c).support := (B.fan c).subset_support hρm hqρ
      rwa [← Set.mem_ofPred_eq (p := fun t => (q.1, t) ∈ (B.fan c).support), hab] at this
    by_contra hne
    have hlt : q.2 < b := lt_of_le_of_ne hqs.2 hne
    obtain ⟨η, hηm, hqη, ε, hε, hqεη⟩ := hnear c q 1 (b - q.2) (sub_pos.2 hlt) fun ε hε => by
      rw [← Set.mem_ofPred_eq (p := fun t => (q.1, t) ∈ (B.fan c).support), hab]
      exact ⟨by linarith [hε.1, hqs.1], by linarith [hε.2]⟩
    have hρη : ρ.IsFaceOf η := isFaceOf_of_isRelInt_mem hρm hηm hqρ hrel hqη
    have hqw : q + ε • ((0, 1) : (K.rays c → ℝ) × ℝ) ∈ η := by
      have : q + ε • ((0, 1) : (K.rays c → ℝ) × ℝ) = (q.1, q.2 + ε * 1) := by ext <;> simp
      rwa [this]
    have hev_in := mem_cone_add_smul_of_isFaceOf_of_isRelInt (B.isSimplicial c η hηm) hρη hq'ρ hrel' hqρ hε.1 hqw
    obtain ⟨δ, h1, h2⟩ := (hev_in.and hev).exists
    exact h2 ((B.fan c).subset_support hηm h1)
  have hlow_mem_a : ∀ c (v : K.rays c → ℝ) (a b : ℝ), a ≤ b →
      {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b →
      ∃ γ ∈ fanBoundaryCones (B.fan c) (0, -1), (v, a) ∈ γ := by
    intro c v a b hab_le hab
    have ha_s : (v, a) ∈ (B.fan c).support := by
      rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab]; exact ⟨le_rfl, hab_le⟩
    obtain ⟨η, hηm, haη⟩ := (B.fan c).mem_support.1 ha_s
    obtain ⟨τ, hτη, haτ, hrel⟩ := exists_face_isRelInt haη
    refine ⟨τ, mem_fanBoundaryCones.2 ⟨(B.fan c).mem_of_isFaceOf hηm hτη, (v, a), haτ, hrel, ?_⟩, haτ⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε hmem
    have hmem' : (v, a - ε) ∈ (B.fan c).support := by
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, sub_eq_add_neg] using hmem
    rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab] at hmem'
    linarith [hmem'.1, Set.mem_Ioi.1 hε]
  have hup_mem_b : ∀ c (v : K.rays c → ℝ) (a b : ℝ), a ≤ b →
      {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b →
      ∃ γ ∈ fanBoundaryCones (B.fan c) (0, 1), (v, b) ∈ γ := by
    intro c v a b hab_le hab
    have hb_s : (v, b) ∈ (B.fan c).support := by
      rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab]; exact ⟨hab_le, le_rfl⟩
    obtain ⟨η, hηm, hbη⟩ := (B.fan c).mem_support.1 hb_s
    obtain ⟨τ, hτη, hbτ, hrel⟩ := exists_face_isRelInt hbη
    refine ⟨τ, mem_fanBoundaryCones.2 ⟨(B.fan c).mem_of_isFaceOf hηm hτη, (v, b), hbτ, hrel, ?_⟩, hbτ⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε hmem
    have hmem' : (v, b + ε) ∈ (B.fan c).support := by
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hmem
    rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab] at hmem'
    linarith [hmem'.2, Set.mem_Ioi.1 hε]
  have hstar_of_gt : ∀ c (v : K.rays c → ℝ) (a b t : ℝ),
      {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b → a < t → t ≤ b →
      ∃ j : Fin m, ∃ γ ∈ OrderingStar B (σ j) c, (v, t) ∈ γ := by
    intro c v a b t hab hat htb
    obtain ⟨η, hηm, htη, ε, hε, hεη⟩ := hnear c (v, t) (-1) (t - a) (sub_pos.2 hat) fun ε hε => by
      rw [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab]
      exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hdep : IsPiDependent η := by
      rw [isPiDependent_iff]; intro hinj
      have := hinj htη hεη rfl
      have h2 := congrArg Prod.snd this
      linarith [hε.1]
    let τ := piCircuit η (B.isSimplicial c η hηm) hdep
    have hτ := (B.isCircuit_and_le_iff_eq_piCircuit c hηm hdep τ).2 rfl
    obtain ⟨j, hjcopy⟩ := hcov c τ hτ.1
    refine ⟨j, η, ⟨η, hηm, ⟨τ, hjcopy, (B.fan c).isFaceOf_of_le hηm (isCircuit_iff.1 hτ.1).1.1 hτ.2⟩,
      PointedCone.IsFaceOf.refl _⟩, htη⟩
  -- For each k, c, v ≥ 0, find the unique cut height.
  have hex_g : ∀ k c (v : K.rays c → ℝ) (_ : 0 ≤ v),
      ∃ g0 : ℝ, ∀ a b : ℝ, a ≤ b → {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b →
        g0 ∈ Set.Icc a b ∧
        {t : ℝ | ∃ γ ∈ OrderingLower B σ k c, (v, t) ∈ γ} = Set.Icc a g0 ∧
        {t : ℝ | ∃ γ ∈ OrderingRemaining B σ k c, (v, t) ∈ γ} = Set.Icc g0 b := by
    intro k c v hv
    let AL : Set ℝ := {t : ℝ | ∃ γ ∈ OrderingLower B σ k c, (v, t) ∈ γ}
    let AR : Set ℝ := {t : ℝ | ∃ γ ∈ OrderingRemaining B σ k c, (v, t) ∈ γ}
    obtain ⟨a₀, b₀, hab₀_le, hab₀⟩ := B.fiber_segment c v hv
    have hAL_cl : IsClosed AL := by
      have : AL = ⋃ γ ∈ OrderingLower B σ k c, {t : ℝ | (v, t) ∈ γ} := by ext t; simp [AL]
      rw [this]
      exact ((B.fan c).finite_cones.subset (hL_sub k c)).isClosed_biUnion fun γ hγ =>
        hclosed c v γ (hL_sub k c hγ)
    have hAR_cl : IsClosed AR := by
      have : AR = ⋃ γ ∈ OrderingRemaining B σ k c, {t : ℝ | (v, t) ∈ γ} := by ext t; simp [AR]
      rw [this]
      exact ((B.fan c).finite_cones.subset (hR_sub k c)).isClosed_biUnion fun γ hγ =>
        hclosed c v γ (hR_sub k c hγ)
    have ha₀_AL : a₀ ∈ AL := by
      obtain ⟨γ, hγ, haγ⟩ := hlow_mem_a c v a₀ b₀ hab₀_le hab₀
      exact ⟨γ, Or.inl hγ, haγ⟩
    have hb₀_AR : b₀ ∈ AR := by
      obtain ⟨γ, hγ, hbγ⟩ := hup_mem_b c v a₀ b₀ hab₀_le hab₀
      exact ⟨γ, Or.inl hγ, hbγ⟩
    have hcover : Set.Icc a₀ b₀ ⊆ AL ∪ AR := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact Or.inl ha₀_AL
      · obtain ⟨j, γ, hγ, htγ⟩ := hstar_of_gt c v a₀ b₀ t hab₀ hat ht.2
        by_cases hj : j.val < k.val
        · exact Or.inl ⟨γ, Or.inr ⟨j, hj, hγ⟩, htγ⟩
        · exact Or.inr ⟨γ, Or.inr ⟨j, not_lt.1 hj, hγ⟩, htγ⟩
    have hsep : ∀ t₁ ∈ AL, ∀ t₂ ∈ AR, t₁ ≤ t₂ := by
      rintro t₁ ⟨γ₁, hγ₁, ht₁⟩ t₂ ⟨γ₂, hγ₂, ht₂⟩
      by_contra hnot
      have hlt : t₂ < t₁ := not_le.1 hnot
      have ht₁s : t₁ ∈ Set.Icc a₀ b₀ := by
        have := (B.fan c).subset_support (hL_sub k c hγ₁) ht₁
        rwa [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab₀] at this
      have ht₂s : t₂ ∈ Set.Icc a₀ b₀ := by
        have := (B.fan c).subset_support (hR_sub k c hγ₂) ht₂
        rwa [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab₀] at this
      have h₁_star : ∃ i : Fin m, i.val < k.val ∧ (v, t₁) ∈ (OrderingStarFan B (σ i) c).support := by
        rcases hγ₁ with hbnd | ⟨i, hilt, hi⟩
        · exfalso; linarith [hlow_pt c hbnd ht₁ a₀ b₀ hab₀, ht₂s.1]
        · exact ⟨i, hilt, (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ₁, hi, ht₁⟩⟩
      have h₂_star : ∃ j : Fin m, k.val ≤ j.val ∧ (v, t₂) ∈ (OrderingStarFan B (σ j) c).support := by
        rcases hγ₂ with hbnd | ⟨j, hjle, hj⟩
        · exfalso; linarith [hup_pt c hbnd ht₂ a₀ b₀ hab₀, ht₁s.2]
        · exact ⟨j, hjle, (OrderingStarFan B (σ j) c).mem_support.2 ⟨γ₂, hj, ht₂⟩⟩
      obtain ⟨i, hilt, hi⟩ := h₁_star
      obtain ⟨j, hjle, hj⟩ := h₂_star
      have := hord j i c (v, t₂) (v, t₁) hj hi rfl hlt
      omega
    obtain ⟨g0, hg0_icc, hg0L, hg0R⟩ :=
      isPreconnected_Icc_aux a₀ b₀ AL AR hab₀_le hAL_cl hAR_cl hcover
        ⟨⟨le_rfl, hab₀_le⟩, ha₀_AL⟩ ⟨⟨hab₀_le, le_rfl⟩, hb₀_AR⟩
    refine ⟨g0, fun a b hab_le hab => ?_⟩
    have ha_eq : a = a₀ := by
      have h := Set.Icc_eq_Icc_iff (by exact hab_le : a ≤ b) |>.1 (hab.symm.trans hab₀)
      exact h.1
    have hb_eq : b = b₀ := by
      have h := Set.Icc_eq_Icc_iff (by exact hab_le : a ≤ b) |>.1 (hab.symm.trans hab₀)
      exact h.2
    subst ha_eq; subst hb_eq
    refine ⟨hg0_icc, Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩,
      Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · obtain ⟨γ, hγ, htγ⟩ := ht
      have hts : t ∈ Set.Icc a b := by
        have := (B.fan c).subset_support (hL_sub k c hγ) htγ
        rwa [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab] at this
      exact ⟨hts.1, hsep t ⟨γ, hγ, htγ⟩ g0 hg0R⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hg0L
      · rcases hcover ⟨ht.1, ht.2.trans hg0_icc.2⟩ with hL | hR
        · exact hL
        · linarith [hsep g0 hg0L t hR]
    · obtain ⟨γ, hγ, htγ⟩ := ht
      have hts : t ∈ Set.Icc a b := by
        have := (B.fan c).subset_support (hR_sub k c hγ) htγ
        rwa [← Set.mem_ofPred_eq (p := fun t => (v, t) ∈ (B.fan c).support), hab] at this
      exact ⟨hsep g0 hg0L t ⟨γ, hγ, htγ⟩, hts.2⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact hg0R
      · rcases hcover ⟨hg0_icc.1.trans ht.1, ht.2⟩ with hL | hR
        · linarith [hsep t hL g0 hg0R]
        · exact hR
  let g : Fin (m + 1) → ∀ c : K.Cell, (K.rays c → ℝ) → ℝ := fun k c v =>
    if hv : 0 ≤ v then (hex_g k c v hv).choose else 0
  have hg_spec : ∀ k c (v : K.rays c → ℝ) (_ : 0 ≤ v) (a b : ℝ), a ≤ b →
      {t : ℝ | (v, t) ∈ (B.fan c).support} = Set.Icc a b →
      g k c v ∈ Set.Icc a b ∧
      {t : ℝ | ∃ γ ∈ OrderingLower B σ k c, (v, t) ∈ γ} = Set.Icc a (g k c v) ∧
      {t : ℝ | ∃ γ ∈ OrderingRemaining B σ k c, (v, t) ∈ γ} = Set.Icc (g k c v) b := by
    intro k c v hv
    simpa [g, hv] using (hex_g k c v hv).choose_spec
  have hcut_eq : ∀ k c, OrderingCutBoundary B σ k c =
      OrderingLower B σ k c ∩ OrderingRemaining B σ k c := by
    intro k c; ext γ; constructor
    · intro hmem
      unfold OrderingCutBoundary at hmem
      obtain ⟨hγR, p, hpγ, hrel, hev⟩ := mem_fanBoundaryCones.1 hmem
      have hγm := hR_sub k c hγR
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
      obtain ⟨hg_icc, hAL, hAR⟩ := hg_spec k c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
      have hpR : p.2 ∈ Set.Icc (g k c p.1) b := by
        rw [← hAR]; exact ⟨γ, hγR, hpγ⟩
      have hp_eq : p.2 = g k c p.1 := by
        by_contra hne
        have hlt : g k c p.1 < p.2 := lt_of_le_of_ne hpR.1 (Ne.symm hne)
        have hioo : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 (p.2 - g k c p.1) :=
          Ioo_mem_nhdsGT (sub_pos.2 hlt)
        obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := (hioo.and hev).exists
        have hin : p.2 - ε ∈ Set.Icc (g k c p.1) b := ⟨by linarith, by linarith [hpR.2]⟩
        rw [← hAR] at hin
        obtain ⟨τ, hτR, hτp⟩ := hin
        have hpeq : p + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 - ε) := by
          ext <;> simp [sub_eq_add_neg]
        exact hnot ((Fan.mem_support (OrderingRemainingFan B σ k c)).2 ⟨τ, hτR, hpeq ▸ hτp⟩)
      have hpL : p.2 ∈ Set.Icc a (g k c p.1) := ⟨hp_eq ▸ hg_icc.1, hp_eq.le⟩
      rw [← hAL] at hpL
      obtain ⟨γ', hγ'L, hpγ'⟩ := hpL
      exact ⟨hL_face k c hγ'L (isFaceOf_of_isRelInt_mem hγm (hL_sub k c hγ'L) hpγ hrel hpγ'), hγR⟩
    · rintro ⟨hγL, hγR⟩
      have hγm := hR_sub k c hγR
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
      obtain ⟨_, hAL, hAR⟩ := hg_spec k c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
      have hpL : p.2 ∈ Set.Icc a (g k c p.1) := by rw [← hAL]; exact ⟨γ, hγL, hpγ⟩
      have hpR : p.2 ∈ Set.Icc (g k c p.1) b := by rw [← hAR]; exact ⟨γ, hγR, hpγ⟩
      have hp_eq : p.2 = g k c p.1 := le_antisymm hpL.2 hpR.1
      unfold OrderingCutBoundary
      refine mem_fanBoundaryCones.2 ⟨hγR, p, hpγ, hrel, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε hsupp
      obtain ⟨τ, hτR, hτp⟩ := (Fan.mem_support (OrderingRemainingFan B σ k c)).1 hsupp
      have hin : p.2 - ε ∈ Set.Icc (g k c p.1) b := by
        rw [← hAR]
        have hpeq : p + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 - ε) := by
          ext <;> simp [sub_eq_add_neg]
        exact ⟨τ, hτR, hpeq ▸ hτp⟩
      linarith [hin.1, Set.mem_Ioi.1 hε]
  have hinter_iff : ∀ k c γ, γ ∈ OrderingLower B σ k c ∩ OrderingRemaining B σ k c ↔
      γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g k c q.1 := by
    intro k c γ; constructor
    · rintro ⟨hγL, hγR⟩
      have hγm := hR_sub k c hγR
      refine ⟨hγm, fun q hq => ?_⟩
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c q.1 (hfst_nonneg c hγm hq)
      obtain ⟨_, hAL, hAR⟩ := hg_spec k c q.1 (hfst_nonneg c hγm hq) a b hab_le hab
      have h1 : q.2 ∈ Set.Icc a (g k c q.1) := by rw [← hAL]; exact ⟨γ, hγL, hq⟩
      have h2 : q.2 ∈ Set.Icc (g k c q.1) b := by rw [← hAR]; exact ⟨γ, hγR, hq⟩
      exact le_antisymm h1.2 h2.1
    · rintro ⟨hγm, hgr⟩
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
      obtain ⟨hg_icc, hAL, hAR⟩ := hg_spec k c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
      have hpL : p.2 ∈ Set.Icc a (g k c p.1) := ⟨(hgr p hpγ) ▸ hg_icc.1, (hgr p hpγ).le⟩
      have hpR : p.2 ∈ Set.Icc (g k c p.1) b := ⟨(hgr p hpγ).ge, (hgr p hpγ) ▸ hg_icc.2⟩
      rw [← hAL] at hpL; rw [← hAR] at hpR
      obtain ⟨γ₁, hγ₁L, hpγ₁⟩ := hpL
      obtain ⟨γ₂, hγ₂R, hpγ₂⟩ := hpR
      exact ⟨hL_face k c hγ₁L (isFaceOf_of_isRelInt_mem hγm (hL_sub k c hγ₁L) hpγ hrel hpγ₁),
        hR_face k c hγ₂R (isFaceOf_of_isRelInt_mem hγm (hR_sub k c hγ₂R) hpγ hrel hpγ₂)⟩
  have hlow_iff : ∀ c γ, γ ∈ fanBoundaryCones (B.fan c) (0, -1) ↔
      γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g 0 c q.1 := by
    intro c γ
    rw [← hinter_iff 0 c γ]
    constructor
    · intro hγ
      have hγm := (mem_fanBoundaryCones.1 hγ).1
      refine ⟨Or.inl hγ, ?_⟩
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
      obtain ⟨hg_icc, hAL, hAR⟩ := hg_spec 0 c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
      have hgL : g 0 c p.1 ∈ Set.Icc a (g 0 c p.1) := ⟨hg_icc.1, le_rfl⟩
      rw [← hAL] at hgL
      obtain ⟨τ, hτ | ⟨j, hj, -⟩, hgτ⟩ := hgL
      · have hga : g 0 c p.1 = a := hlow_pt c hτ hgτ a b hab
        have hpa : p.2 = a := hlow_pt c hγ hpγ a b hab
        have hpR : p.2 ∈ Set.Icc (g 0 c p.1) b := ⟨by linarith, by linarith [hab_le]⟩
        rw [← hAR] at hpR
        obtain ⟨γ', hγ'R, hpγ'⟩ := hpR
        exact hR_face 0 c hγ'R (isFaceOf_of_isRelInt_mem hγm (hR_sub 0 c hγ'R) hpγ hrel hpγ')
      · exact absurd hj (Nat.not_lt_zero _)
    · rintro ⟨h | ⟨j, hj, -⟩, -⟩
      · exact h
      · exact absurd hj (Nat.not_lt_zero _)
  have hup_iff : ∀ c γ, γ ∈ fanBoundaryCones (B.fan c) (0, 1) ↔
      γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g (Fin.last m) c q.1 := by
    intro c γ
    rw [← hinter_iff (Fin.last m) c γ]
    constructor
    · intro hγ
      have hγm := (mem_fanBoundaryCones.1 hγ).1
      refine ⟨?_, Or.inl hγ⟩
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
      obtain ⟨hg_icc, hAL, hAR⟩ := hg_spec (Fin.last m) c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
      have hgR : g (Fin.last m) c p.1 ∈ Set.Icc (g (Fin.last m) c p.1) b := ⟨le_rfl, hg_icc.2⟩
      rw [← hAR] at hgR
      obtain ⟨τ, hτ | ⟨j, hj, -⟩, hgτ⟩ := hgR
      · have hgb : g (Fin.last m) c p.1 = b := hup_pt c hτ hgτ a b hab
        have hpb : p.2 = b := hup_pt c hγ hpγ a b hab
        have hpL : p.2 ∈ Set.Icc a (g (Fin.last m) c p.1) := ⟨by linarith [hab_le], by linarith⟩
        rw [← hAL] at hpL
        obtain ⟨γ', hγ'L, hpγ'⟩ := hpL
        exact hL_face (Fin.last m) c hγ'L (isFaceOf_of_isRelInt_mem hγm (hL_sub (Fin.last m) c hγ'L) hpγ hrel hpγ')
      · exact absurd hj (not_le.2 j.isLt)
    · rintro ⟨-, h | ⟨j, hj, -⟩⟩
      · exact h
      · exact absurd hj (not_le.2 j.isLt)
  -- Face compatibility of g.
  have hface_g : ∀ (k : Fin (m + 1)) (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
      g k d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = g k c v := by
    intro k c d hsub hdc v hv hv_van
    let rBase := LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)
    let rTot := rBase.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    let eBase : (K.rays d → ℝ) →ₗ[ℝ] (K.rays c → ℝ) :=
      { toFun := fun u r => if hr : r.1 ∈ K.rays d then u ⟨r.1, hr⟩ else 0
        map_add' := fun u w => by ext r; split_ifs with hr <;> simp [hr]
        map_smul' := fun a u => by ext r; split_ifs with hr <;> simp [hr] }
    let eTot := eBase.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    let v' := rBase v
    have hv' : 0 ≤ v' := fun r => hv ⟨r.1, hsub r.2⟩
    have her_pt : ∀ u : (K.rays c → ℝ) × ℝ,
        (∀ r : K.rays c, r.1 ∉ K.rays d → u.1 r = 0) → eTot (rTot u) = u := by
      intro u hu; ext r
      · by_cases hr : r.1 ∈ K.rays d
        · simp [rTot, rBase, eTot, eBase, hr]
        · simp [rTot, rBase, eTot, eBase, hr, hu r hr]
      · simp [rTot, eTot]
    have hre_pt : ∀ w : (K.rays d → ℝ) × ℝ, rTot (eTot w) = w := fun w => by
      ext r
      · simp [rTot, rBase, eTot, eBase, r.2]
      · simp [rTot, eTot]
    have hlift : ∀ ρ ∈ (B.fan d).cones, ρ.map eTot ∈ (B.fan c).cones ∧
        (∀ u ∈ ρ.map eTot, ∀ r : K.rays c, r.1 ∉ K.rays d → u.1 r = 0) ∧
        (ρ.map eTot).map rTot = ρ := by
      intro ρ hρ
      rw [B.face_compat c d hsub hdc] at hρ
      obtain ⟨γ, ⟨hγm, hγv⟩, rfl⟩ := hρ
      have heq : (γ.map rTot).map eTot = γ := by
        ext u; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [her_pt w (hγv w hw)] using hw
        · intro hu; exact ⟨rTot u, ⟨u, hu, rfl⟩, her_pt u (hγv u hu)⟩
      rw [heq]
      exact ⟨hγm, hγv, rfl⟩
    have hfib_eq : {t : ℝ | (v', t) ∈ (B.fan d).support} = {t : ℝ | (v, t) ∈ (B.fan c).support} := by
      ext t; simp only [Set.mem_ofPred_eq, Fan.mem_support]; constructor
      · rintro ⟨ρ, hρm, hρt⟩
        obtain ⟨hγm, -, -⟩ := hlift ρ hρm
        refine ⟨ρ.map eTot, hγm, (v', t), hρt, ?_⟩
        exact her_pt (v, t) hv_van
      · rintro ⟨γ, hγm, hγt⟩
        obtain ⟨τ, hτγ, hτt, hrel⟩ := exists_face_isRelInt hγt
        have hτm := (B.fan c).mem_of_isFaceOf hγm hτγ
        have hτv : ∀ u ∈ τ, ∀ r : K.rays c, r.1 ∉ K.rays d → u.1 r = 0 := by
          intro u hu r hr
          let L : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ := (LinearMap.proj r).comp (LinearMap.fst ℝ _ ℝ)
          have hF : (τ ⊓ PointedCone.comap L ⊥).IsFaceOf τ := by
            refine ⟨inf_le_left, ?_⟩
            intro x y a hx hy ha hxy
            refine ⟨hx, ?_⟩
            have h0 : a * L x + L y = 0 := by simpa [map_add, map_smul, smul_eq_mul] using hxy.2
            have hx0 : 0 ≤ L x := hfst_nonneg c hτm hx r
            have hy0 : 0 ≤ L y := hfst_nonneg c hτm hy r
            change L x = 0; nlinarith
          have hvtF : (v, t) ∈ τ ⊓ PointedCone.comap L ⊥ := ⟨hτt, hv_van r hr⟩
          have hFeq : τ ⊓ PointedCone.comap L ⊥ = τ := by_contra fun hne => hrel _ hF hne hvtF
          exact (hFeq.symm ▸ hu).2
        have hτdm : τ.map rTot ∈ (B.fan d).cones := by
          rw [B.face_compat c d hsub hdc]; exact ⟨τ, ⟨hτm, hτv⟩, rfl⟩
        exact ⟨τ.map rTot, hτdm, (v, t), hτt, rfl⟩
    obtain ⟨a, b, hab_le, hab_c⟩ := B.fiber_segment c v hv
    have hab_d : {t : ℝ | (v', t) ∈ (B.fan d).support} = Set.Icc a b := hfib_eq.trans hab_c
    obtain ⟨hgc_icc, hALc, hARc⟩ := hg_spec k c v hv a b hab_le hab_c
    obtain ⟨hgd_icc, hALd, hARd⟩ := hg_spec k d v' hv' a b hab_le hab_d
    have hstar_lift : ∀ (x : OrderingCircuit B) {ρ}, ρ ∈ OrderingStar B x d →
        ρ.map eTot ∈ OrderingStar B x c := by
      rintro x ρ ⟨η', hη'm, ⟨τ', hτ'copy, hτ'η'⟩, hρη'⟩
      obtain ⟨hηm, hηv, hηr⟩ := hlift η' hη'm
      obtain ⟨hτm, hτv, hτr⟩ := hlift τ' (isCircuit_iff.1 hτ'copy.1).1.1
      have hτ_res : (⟨c, τ'.map eTot, hτm⟩ : B.CellCone).IsFaceRestriction
          ⟨d, τ', (isCircuit_iff.1 hτ'copy.1).1.1⟩ :=
        CellCone.isFaceRestriction_iff.2 ⟨hdc, hsub, hτv, hτr.symm⟩
      have hτcopy : IsOrderingCircuitCopy B x c (τ'.map eTot) := by
        obtain ⟨hτ'c, _, hxm, htg⟩ := hτ'copy
        refine ⟨(isCircuit_iff_of_isFaceRestriction hτ_res).2 hτ'c, hτm, hxm, ?_⟩
        exact (CellCone.toGlobal_eq_toGlobal_iff.2 (.rel _ _ hτ_res)).trans htg
      refine ⟨η'.map eTot, hηm, ⟨τ'.map eTot, hτcopy,
        (B.fan c).isFaceOf_of_le hηm hτm (Submodule.map_mono hτ'η'.le)⟩,
        (B.fan c).isFaceOf_of_le hηm (hlift ρ (hstar_sub x d ⟨η', hη'm, ⟨τ', hτ'copy, hτ'η'⟩, hρη'⟩)).1
          (Submodule.map_mono hρη'.le)⟩
    have hL_le : g k d v' ≤ g k c v := by
      have hgL : g k d v' ∈ Set.Icc a (g k d v') := ⟨hgd_icc.1, le_rfl⟩
      rw [← hALd] at hgL
      obtain ⟨ρ, hρ | ⟨j, hjlt, hρ⟩, hρt⟩ := hgL
      · linarith [hlow_pt d hρ hρt a b hab_d, hgc_icc.1]
      · have hin : g k d v' ∈ Set.Icc a (g k c v) := by
          rw [← hALc]
          exact ⟨ρ.map eTot, Or.inr ⟨j, hjlt, hstar_lift (σ j) hρ⟩,
            (v', g k d v'), hρt, her_pt (v, g k d v') hv_van⟩
        exact hin.2
    have hR_le : g k c v ≤ g k d v' := by
      have hgR : g k d v' ∈ Set.Icc (g k d v') b := ⟨le_rfl, hgd_icc.2⟩
      rw [← hARd] at hgR
      obtain ⟨ρ, hρ | ⟨j, hjle, hρ⟩, hρt⟩ := hgR
      · linarith [hup_pt d hρ hρt a b hab_d, hgc_icc.2]
      · have hin : g k d v' ∈ Set.Icc (g k c v) b := by
          rw [← hARc]
          exact ⟨ρ.map eTot, Or.inr ⟨j, hjle, hstar_lift (σ j) hρ⟩,
            (v', g k d v'), hρt, her_pt (v, g k d v') hv_van⟩
        exact hin.1
    exact le_antisymm hL_le hR_le
  exact ⟨g, hcut_eq, hinter_iff, hg_spec, hlow_iff, hup_iff, hface_g⟩

private lemma cobordism_ordering_subdivision {B : K.Cobordism}
    {m : ℕ} (σ : Fin m → OrderingCircuit B) (k : Fin (m + 1))
    (g : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ)
    (hcut_iff : ∀ c γ, γ ∈ OrderingCutBoundary B σ k c ↔
      γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g c q.1)
    (hface_g : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
      g d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = g c v)
    (hg_mem : ∀ c (v : K.rays c → ℝ), 0 ≤ v → ∃ γ ∈ OrderingCutBoundary B σ k c, (v, g c v) ∈ γ) :
    ∃ Γk : K.Subdivision, ∀ c, (Γk.fan c).cones = OrderingCut B σ k c := by
  let C (c : K.Cell) := OrderingCutBoundary B σ k c
  have hC_iff : ∀ c γ, γ ∈ C c ↔ γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g c q.1 := by
    intro c γ; dsimp only [C]; exact hcut_iff c γ
  have hC_face : ∀ c {γ τ}, γ ∈ C c → τ.IsFaceOf γ → τ ∈ C c := by
    intro c γ τ hγ hτγ
    obtain ⟨hγm, hgr⟩ := (hC_iff c γ).1 hγ
    exact (hC_iff c τ).2 ⟨(B.fan c).mem_of_isFaceOf hγm hτγ, fun q hq => hgr q (hτγ.le hq)⟩
  have hC_sub : ∀ c, C c ⊆ (B.fan c).cones := fun c γ hγ => ((hC_iff c γ).1 hγ).1
  let hfan : ∀ c : K.Cell, Fan (K.cellLattice c) := fun c =>
    { lattice := (B.lower.fan c).lattice
      cones := OrderingCut B σ k c
      finite_cones := ((B.fan c).finite_cones.subset (hC_sub c)).image _
      isToricCone := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hγm := hC_sub c hγ
        refine ⟨((B.fan c).isToricCone hγm).rational.map (f := AddMonoidHom.fst _ _) (fun n => rfl), ?_⟩
        rintro x ⟨q₁, hq₁, rfl⟩ hx0 ⟨q₂, hq₂, hq₂eq⟩
        have h1 : 0 ≤ q₁.1 := by
          have : q₁.1 ∈ Prod.fst '' (B.fan c).support := ⟨q₁, (B.fan c).subset_support hγm hq₁, rfl⟩
          rw [B.image_support c] at this; exact (PointedCone.mem_positive _ _).1 this
        have h2 : 0 ≤ q₂.1 := by
          have : q₂.1 ∈ Prod.fst '' (B.fan c).support := ⟨q₂, (B.fan c).subset_support hγm hq₂, rfl⟩
          rw [B.image_support c] at this; exact (PointedCone.mem_positive _ _).1 this
        have hneg : 0 ≤ -q₁.1 := by
          change q₂.1 = -q₁.1 at hq₂eq
          rwa [hq₂eq] at h2
        exact hx0 (le_antisymm (neg_nonneg.1 hneg) h1)
      mem_of_isFaceOf := by
        rintro _ F ⟨γ, hγ, rfl⟩ hF
        let γ' := γ ⊓ F.comap (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
        have hγ' : γ'.IsFaceOf γ :=
          ⟨inf_le_left, fun hx hy ha hxy => ⟨hx, hF.mem_of_smul_add_mem ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ ha hxy.2⟩⟩
        refine ⟨γ', hC_face c hγ hγ', le_antisymm ?_ ?_⟩
        · rintro _ ⟨q, hq, rfl⟩; exact hq.2
        · intro w hw
          obtain ⟨q, hq, rfl⟩ := hF.le hw
          exact ⟨q, ⟨hq, hw⟩, rfl⟩
      inf_isFaceOf_left := by
        rintro _ _ ⟨γ₁, hγ₁, rfl⟩ ⟨γ₂, hγ₂, rfl⟩
        have hgr₁ := ((hC_iff c γ₁).1 hγ₁).2
        have hgr₂ := ((hC_iff c γ₂).1 hγ₂).2
        have hinf_eq : γ₁.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ⊓
            γ₂.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) =
            (γ₁ ⊓ γ₂).map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
          refine le_antisymm ?_ (le_inf (Submodule.map_mono inf_le_left)
            (Submodule.map_mono inf_le_right))
          rintro w ⟨⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, hq₂eq⟩⟩
          have hqeq : q₁ = q₂ := Prod.ext hq₂eq.symm
            ((hgr₁ q₁ hq₁).trans ((congrArg (g c) hq₂eq.symm).trans (hgr₂ q₂ hq₂).symm))
          exact ⟨q₁, ⟨hq₁, hqeq ▸ hq₂⟩, rfl⟩
        rw [hinf_eq]
        have hinf_face : (γ₁ ⊓ γ₂).IsFaceOf γ₁ := (B.fan c).inf_isFaceOf_left (hC_sub c hγ₁) (hC_sub c hγ₂)
        refine ⟨Submodule.map_mono hinf_face.le, ?_⟩
        rintro x y a ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩ ha ⟨q₃, hq₃, hq₃eq⟩
        have hqeq : a • q₁ + q₂ = q₃ := by
          have hmem : a • q₁ + q₂ ∈ γ₁ := γ₁.add_mem (PointedCone.smul_mem γ₁ ha.le hq₁) hq₂
          have h1 : (a • q₁ + q₂).1 = q₃.1 := by simpa using hq₃eq.symm
          refine Prod.ext h1 ?_
          rw [hgr₁ _ hmem, hgr₁ _ (hinf_face.le hq₃), h1]
        exact ⟨q₁, hinf_face.mem_of_smul_add_mem hq₁ hq₂ ha (hqeq ▸ hq₃), rfl⟩ }
  refine ⟨⟨hfan, ?_, ?_⟩, fun _ => rfl⟩
  · intro c
    ext v
    simp only [Fan.mem_support, hfan, PointedCone.coe_positive, Set.mem_Ici]
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, ⟨q, hq, rfl⟩⟩
      have : q.1 ∈ Prod.fst '' (B.fan c).support := ⟨q, (B.fan c).subset_support (hC_sub c hγ) hq, rfl⟩
      rw [B.image_support c] at this; exact (PointedCone.mem_positive _ _).1 this
    · intro hv
      obtain ⟨γ, hγC, hvg⟩ := hg_mem c v hv
      exact ⟨γ.map (LinearMap.fst ℝ _ ℝ), ⟨γ, hγC, rfl⟩, (v, g c v), hvg, rfl⟩
  · intro c d hsub hdc
    ext ρ
    simp only [hfan, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ', hγ'C, rfl⟩
      obtain ⟨hγ'm, hgr'⟩ := (hC_iff d γ').1 hγ'C
      rw [B.face_compat c d hsub hdc] at hγ'm
      obtain ⟨γ, ⟨hγm, hγv⟩, rfl⟩ := hγ'm
      have hγC : γ ∈ C c := (hC_iff c γ).2 ⟨hγm, fun q hq => by
        have hq1 : 0 ≤ q.1 := by
          have : q.1 ∈ Prod.fst '' (B.fan c).support := ⟨q, (B.fan c).subset_support hγm hq, rfl⟩
          rw [B.image_support c] at this; exact (PointedCone.mem_positive _ _).1 this
        rw [← hface_g c d hsub hdc q.1 hq1 (hγv q hq)]
        exact hgr' _ ⟨q, hq, rfl⟩⟩
      refine ⟨γ.map (LinearMap.fst ℝ _ ℝ), ⟨⟨γ, hγC, rfl⟩, ?_⟩, ?_⟩
      · rintro _ ⟨q, hq, rfl⟩ r hr; exact hγv q hq r hr
      · dsimp only; rw [PointedCone.map_map, PointedCone.map_map]; rfl
    · rintro ⟨_, ⟨⟨γ, hγC, rfl⟩, hγv'⟩, rfl⟩
      obtain ⟨hγm, hgr⟩ := (hC_iff c γ).1 hγC
      have hγv : ∀ q ∈ γ, ∀ r : K.rays c, r.1 ∉ K.rays d → q.1 r = 0 :=
        fun q hq r hr => hγv' q.1 ⟨q, hq, rfl⟩ r hr
      have hγ'm : γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) ∈
          (B.fan d).cones := by
        rw [B.face_compat c d hsub hdc]; exact ⟨γ, ⟨hγm, hγv⟩, rfl⟩
      have hγ'C : γ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) ∈ C d :=
        (hC_iff d _).2 ⟨hγ'm, by
          rintro _ ⟨q, hq, rfl⟩
          have hq1 : 0 ≤ q.1 := by
            have : q.1 ∈ Prod.fst '' (B.fan c).support := ⟨q, (B.fan c).subset_support hγm hq, rfl⟩
            rw [B.image_support c] at this; exact (PointedCone.mem_positive _ _).1 this
          change q.2 = g d (LinearMap.funLeft ℝ ℝ (Set.inclusion hsub) q.1)
          rw [hface_g c d hsub hdc q.1 hq1 (hγv q hq)]
          exact hgr q hq⟩
      refine ⟨_, hγ'C, ?_⟩
      dsimp only; rw [PointedCone.map_map, PointedCone.map_map]; rfl

/-- The cut heights of a circuit ordering. At stage `k` every cut boundary cone is a cone of `B`
on the graph of the height function `g k c`; it lies in the lower part (the lower boundary of `B`
or the star of an earlier circuit) and in the remaining part (the upper boundary of `B` or the star
of a later circuit); the graph lies in the support; and the heights are compatible with faces. -/
theorem orderingCut_heights {B : K.Cobordism} (hB : B.IsProjective) {m : ℕ}
    (σ : Fin m → OrderingCircuit B)
    (hcov : ∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ)
    (hord : ∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
      p ∈ (OrderingStarFan B (σ i) c).support →
      q ∈ (OrderingStarFan B (σ j) c).support →
      p.1 = q.1 → p.2 < q.2 → i.val ≤ j.val) :
    ∃ g : Fin (m + 1) → ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
      (∀ k c γ, γ ∈ OrderingCutBoundary B σ k c →
        γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g k c q.1) ∧
      (∀ k c γ, γ ∈ OrderingCutBoundary B σ k c →
        (γ ∈ fanBoundaryCones (B.fan c) (0, -1) ∨
          ∃ j : Fin m, j.val < k.val ∧ γ ∈ OrderingStar B (σ j) c) ∧
        (γ ∈ fanBoundaryCones (B.fan c) (0, 1) ∨
          ∃ j : Fin m, k.val ≤ j.val ∧ γ ∈ OrderingStar B (σ j) c)) ∧
      (∀ k c (v : K.rays c → ℝ), 0 ≤ v → (v, g k c v) ∈ (B.fan c).support) ∧
      (∀ (k : Fin (m + 1)) (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
        ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        g k d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v) = g k c v) := by
  obtain ⟨g, hcut_eq, hinter_iff, hg_spec, -, -, hface_g⟩ :=
    cobordism_ordering_dichotomy hB σ hcov hord
  refine ⟨g, ?_, ?_, ?_, hface_g⟩
  · intro k c γ hγ
    rw [hcut_eq k c] at hγ
    exact (hinter_iff k c γ).1 hγ
  · intro k c γ hγ
    rw [hcut_eq k c] at hγ
    exact ⟨hγ.1, hγ.2⟩
  · intro k c v hv
    obtain ⟨a, b, hab, hfib⟩ := B.fiber_segment c v hv
    have h := (hg_spec k c v hv a b hab hfib).1
    have hmem : g k c v ∈ {t : ℝ | (v, t) ∈ (B.fan c).support} := by rw [hfib]; exact h
    exact hmem

/-- The cut subdivisions of any listing of the circuits of a projective simplicial cobordism
that covers each circuit exactly once, with vertically ordered and vertically convex stars:
they run from the lower to the upper boundary, each step exchanging the lower for the upper
boundary of one star, and they are regular when the cobordism is π-nonsingular. -/
theorem cobordism_ordering_of_enum {B : K.Cobordism} (hB : B.IsProjective) {m : ℕ} (σ : Fin m → OrderingCircuit B)
    (hcov : ∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ)
    (hdisj : ∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
      ¬ IsOrderingCircuitCopy B (σ j) c τ)
    (hord : ∀ (i j : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
      p ∈ (OrderingStarFan B (σ i) c).support →
      q ∈ (OrderingStarFan B (σ j) c).support →
      p.1 = q.1 → p.2 < q.2 → i.val ≤ j.val)
    (hstar_conv : ∀ (i : Fin m) (c : K.Cell) (p q : (K.rays c → ℝ) × ℝ),
      p ∈ (OrderingStarFan B (σ i) c).support →
      q ∈ (OrderingStarFan B (σ i) c).support →
      p.1 = q.1 → p.2 ≤ q.2 →
      ∀ t ∈ Set.Icc p.2 q.2, (p.1, t) ∈ (OrderingStarFan B (σ i) c).support)
    : ∃ (Γ : Fin (m + 1) → K.Subdivision),
      Γ 0 = B.lower ∧ Γ (Fin.last m) = B.upper ∧
      (∀ k : Fin (m + 1), ∀ c, ((Γ k).fan c).cones = OrderingCut B σ k c) ∧
      (∀ i : Fin m, ∀ c, OrderingStarBoundary B (σ i) c (0, -1) ⊆
        ((Γ i.castSucc).fan c).cones) ∧
      (∀ i : Fin m, ∀ c, OrderingStarBoundary B (σ i) c (0, 1) ⊆
        ((Γ i.succ).fan c).cones) ∧
      (∀ i : Fin m, ∀ c, ((Γ i.succ).fan c).cones =
        (((Γ i.castSucc).fan c).cones \
          (OrderingStarBoundary B (σ i) c (0, -1) \ OrderingStarBoundary B (σ i) c (0, 1))) ∪
          OrderingStarBoundary B (σ i) c (0, 1)) ∧
      (B.IsPiNonsingular → ∀ i c, ((Γ i).fan c).IsRegular) := by
  obtain ⟨g, hcut_eq, hinter_iff, hg_spec, hlow_iff, hup_iff, hface_g⟩ :=
    cobordism_ordering_dichotomy hB σ hcov hord
  obtain ⟨hclosed, -⟩ := fiber_isClosed_and_near hB
  have hstar_sub : ∀ x c, OrderingStar B x c ⊆ (B.fan c).cones := by
    rintro x c ρ ⟨γ, hγ, -, hργ⟩; exact (B.fan c).mem_of_isFaceOf hγ hργ
  have hstar_face : ∀ x c {ρ τ}, ρ ∈ OrderingStar B x c → τ.IsFaceOf ρ → τ ∈ OrderingStar B x c := by
    rintro x c ρ τ ⟨γ, hγ, hc, hργ⟩ hτρ; exact ⟨γ, hγ, hc, hτρ.trans hργ⟩
  have hL_face : ∀ k c {γ τ}, γ ∈ OrderingLower B σ k c → τ.IsFaceOf γ →
      τ ∈ OrderingLower B σ k c := by
    rintro k c γ τ (h | ⟨j, hjlt, hj⟩) hτγ
    · exact Or.inl (B.lower_mem_of_isFaceOf c γ h τ hτγ)
    · exact Or.inr ⟨j, hjlt, hstar_face _ c hj hτγ⟩
  have hR_face : ∀ k c {γ τ}, γ ∈ OrderingRemaining B σ k c → τ.IsFaceOf γ →
      τ ∈ OrderingRemaining B σ k c := by
    rintro k c γ τ (h | ⟨j, hjle, hj⟩) hτγ
    · exact Or.inl (B.upper_mem_of_isFaceOf c γ h τ hτγ)
    · exact Or.inr ⟨j, hjle, hstar_face _ c hj hτγ⟩
  have hfst_nonneg : ∀ c {γ}, γ ∈ (B.fan c).cones → ∀ {q}, q ∈ γ → 0 ≤ q.1 := by
    intro c γ hγ q hq
    have hmem : q.1 ∈ Prod.fst '' (B.fan c).support := ⟨q, (B.fan c).subset_support hγ hq, rfl⟩
    rw [B.image_support c] at hmem
    exact (PointedCone.mem_positive _ _).1 hmem
  have hsub : ∀ k : Fin (m + 1), ∃ Γk : K.Subdivision,
      ∀ c, (Γk.fan c).cones = OrderingCut B σ k c := by
    intro k
    have hcut_iff : ∀ c γ, γ ∈ OrderingCutBoundary B σ k c ↔
        γ ∈ (B.fan c).cones ∧ ∀ q ∈ γ, q.2 = g k c q.1 := by
      intro c γ
      rw [hcut_eq k c]
      exact hinter_iff k c γ
    refine cobordism_ordering_subdivision σ k (g k) hcut_iff (hface_g k) ?_
    intro c v hv
    obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c v hv
    obtain ⟨hg_icc, hAL, hAR⟩ := hg_spec k c v hv a b hab_le hab
    have h1 : g k c v ∈ Set.Icc a (g k c v) := ⟨hg_icc.1, le_rfl⟩
    have h2 : g k c v ∈ Set.Icc (g k c v) b := ⟨le_rfl, hg_icc.2⟩
    rw [← hAL] at h1; rw [← hAR] at h2
    obtain ⟨γ₁, hγ₁L, h1'⟩ := h1
    obtain ⟨γ₂, hγ₂R, h2'⟩ := h2
    have hγ₁m : γ₁ ∈ (B.fan c).cones := by
      rcases hγ₁L with h | ⟨j, -, h⟩
      · exact (mem_fanBoundaryCones.1 h).1
      · exact hstar_sub _ c h
    have hγ₂m : γ₂ ∈ (B.fan c).cones := by
      rcases hγ₂R with h | ⟨j, -, h⟩
      · exact (mem_fanBoundaryCones.1 h).1
      · exact hstar_sub _ c h
    refine ⟨γ₁ ⊓ γ₂, ?_, h1', h2'⟩
    rw [hcut_eq k c]
    exact ⟨hL_face k c hγ₁L ((B.fan c).inf_isFaceOf_left hγ₁m hγ₂m),
      hR_face k c hγ₂R (inf_comm γ₁ γ₂ ▸ (B.fan c).inf_isFaceOf_left hγ₂m hγ₁m)⟩
  choose Γ hΓ_cones using hsub
  have hsub_ext : ∀ {Δ₁ Δ₂ : K.Subdivision},
      (∀ c, (Δ₁.fan c).cones = (Δ₂.fan c).cones) → Δ₁ = Δ₂ := by
    rintro ⟨f₁, s₁, fc₁⟩ ⟨f₂, s₂, fc₂⟩ h
    have hf : f₁ = f₂ := funext fun c => Fan.ext (h c)
    subst hf; rfl
  -- Step relation on fibers of OrderingStarFan B (σ i) c.
  have hstar_fiber : ∀ (i : Fin m) (c : K.Cell) (v : K.rays c → ℝ), 0 ≤ v →
      (v ∉ Prod.fst '' (OrderingStarFan B (σ i) c).support → g i.succ c v = g i.castSucc c v) ∧
      (v ∈ Prod.fst '' (OrderingStarFan B (σ i) c).support →
        {t : ℝ | (v, t) ∈ (OrderingStarFan B (σ i) c).support} =
          Set.Icc (g i.castSucc c v) (g i.succ c v)) := by
    intro i c v hv
    obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c v hv
    obtain ⟨hgi_icc, hALi, hARi⟩ := hg_spec i.castSucc c v hv a b hab_le hab
    obtain ⟨hgs_icc, hALs, hARs⟩ := hg_spec i.succ c v hv a b hab_le hab
    let F : Set ℝ := {t : ℝ | (v, t) ∈ (OrderingStarFan B (σ i) c).support}
    have hAL_step : ∀ t, t ∈ Set.Icc a (g i.succ c v) ↔ t ∈ Set.Icc a (g i.castSucc c v) ∨ t ∈ F := by
      intro t
      rw [← hALs, ← hALi]
      simp only [Set.mem_ofPred_eq, OrderingLower, Set.mem_union, Fin.val_succ, Fin.val_castSucc, F,
        Fan.mem_support]
      constructor
      · rintro ⟨γ, hbnd | ⟨j, hjlt, hj⟩, ht⟩
        · exact Or.inl ⟨γ, Or.inl hbnd, ht⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hjlt with hlt | heq
          · exact Or.inl ⟨γ, Or.inr ⟨j, hlt, hj⟩, ht⟩
          · exact Or.inr ⟨γ, Fin.ext heq ▸ hj, ht⟩
      · rintro (⟨γ, hbnd | ⟨j, hjlt, hj⟩, ht⟩ | ⟨γ, hi, ht⟩)
        · exact ⟨γ, Or.inl hbnd, ht⟩
        · exact ⟨γ, Or.inr ⟨j, Nat.lt_succ_of_lt hjlt, hj⟩, ht⟩
        · exact ⟨γ, Or.inr ⟨i, Nat.lt_succ_self _, hi⟩, ht⟩
    have hAR_step : ∀ t, t ∈ Set.Icc (g i.castSucc c v) b ↔ t ∈ Set.Icc (g i.succ c v) b ∨ t ∈ F := by
      intro t
      rw [← hARi, ← hARs]
      simp only [Set.mem_ofPred_eq, OrderingRemaining, Set.mem_union, Fin.val_succ, Fin.val_castSucc, F,
        Fan.mem_support]
      constructor
      · rintro ⟨γ, hbnd | ⟨j, hjle, hj⟩, ht⟩
        · exact Or.inl ⟨γ, Or.inl hbnd, ht⟩
        · rcases Nat.eq_or_lt_of_le hjle with heq | hlt
          · exact Or.inr ⟨γ, (Fin.ext heq.symm) ▸ hj, ht⟩
          · exact Or.inl ⟨γ, Or.inr ⟨j, hlt, hj⟩, ht⟩
      · rintro (⟨γ, hbnd | ⟨j, hjle, hj⟩, ht⟩ | ⟨γ, hi, ht⟩)
        · exact ⟨γ, Or.inl hbnd, ht⟩
        · exact ⟨γ, Or.inr ⟨j, Nat.le_of_succ_le hjle, hj⟩, ht⟩
        · exact ⟨γ, Or.inr ⟨i, le_rfl, hi⟩, ht⟩
    constructor
    · intro hnot
      have hF_empty : ∀ t, t ∉ F := fun t ht => hnot ⟨(v, t), ht, rfl⟩
      have h1 : g i.succ c v ∈ Set.Icc a (g i.castSucc c v) :=
        ((hAL_step _).1 ⟨hgs_icc.1, le_rfl⟩).resolve_right (hF_empty _)
      have h2 : g i.castSucc c v ∈ Set.Icc a (g i.succ c v) :=
        (hAL_step _).2 (Or.inl ⟨hgi_icc.1, le_rfl⟩)
      exact le_antisymm h1.2 h2.2
    · rintro ⟨p₀, hp₀, rfl⟩
      have hF_ne : F.Nonempty := ⟨p₀.2, hp₀⟩
      have hF_sub : F ⊆ Set.Icc (g i.castSucc c p₀.1) (g i.succ c p₀.1) := fun t ht =>
        ⟨((hAR_step t).2 (Or.inr ht)).1, ((hAL_step t).2 (Or.inr ht)).2⟩
      have hF_cl : IsClosed F := by
        have : F = ⋃ γ ∈ OrderingStar B (σ i) c, {t : ℝ | (p₀.1, t) ∈ γ} := by
          ext t; simp only [F, Fan.mem_support, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]; rfl
        rw [this]
        exact ((B.fan c).finite_cones.subset (hstar_sub _ c)).isClosed_biUnion fun γ hγ =>
          hclosed c p₀.1 γ (hstar_sub _ c hγ)
      have hF_bdd_below : BddBelow F := ⟨g i.castSucc c p₀.1, fun t ht => (hF_sub ht).1⟩
      have hF_bdd_above : BddAbove F := ⟨g i.succ c p₀.1, fun t ht => (hF_sub ht).2⟩
      have hinf_mem : sInf F ∈ F := hF_cl.csInf_mem hF_ne hF_bdd_below
      have hsup_mem : sSup F ∈ F := hF_cl.csSup_mem hF_ne hF_bdd_above
      have hinf_eq : sInf F = g i.castSucc c p₀.1 := by
        refine le_antisymm ?_ (hF_sub hinf_mem).1
        by_contra hnot
        have hlt : g i.castSucc c p₀.1 < sInf F := not_le.1 hnot
        have ht_in : (g i.castSucc c p₀.1 + sInf F) / 2 ∈ Set.Icc (g i.castSucc c p₀.1) b :=
          ⟨by linarith, by linarith [(hF_sub hinf_mem).2, hgs_icc.2]⟩
        have ht_notF : (g i.castSucc c p₀.1 + sInf F) / 2 ∉ F :=
          fun ht => by linarith [csInf_le hF_bdd_below ht]
        have ht_Rs : (g i.castSucc c p₀.1 + sInf F) / 2 ∈ Set.Icc (g i.succ c p₀.1) b :=
          ((hAR_step _).1 ht_in).resolve_right ht_notF
        linarith [(hF_sub hinf_mem).2, ht_Rs.1]
      have hsup_eq : sSup F = g i.succ c p₀.1 := by
        refine le_antisymm (hF_sub hsup_mem).2 ?_
        by_contra hnot
        have hlt : sSup F < g i.succ c p₀.1 := not_le.1 hnot
        have ht_in : (sSup F + g i.succ c p₀.1) / 2 ∈ Set.Icc a (g i.succ c p₀.1) :=
          ⟨by linarith [(hF_sub hsup_mem).1, hgi_icc.1], by linarith⟩
        have ht_notF : (sSup F + g i.succ c p₀.1) / 2 ∉ F :=
          fun ht => by linarith [le_csSup hF_bdd_above ht]
        have ht_Li : (sSup F + g i.succ c p₀.1) / 2 ∈ Set.Icc a (g i.castSucc c p₀.1) :=
          ((hAL_step _).1 ht_in).resolve_right ht_notF
        linarith [(hF_sub hsup_mem).1, ht_Li.2]
      refine Set.Subset.antisymm hF_sub fun t ht => ?_
      exact hstar_conv i c (p₀.1, g i.castSucc c p₀.1) (p₀.1, g i.succ c p₀.1)
        (hinf_eq ▸ hinf_mem) (hsup_eq ▸ hsup_mem) rfl (ht.1.trans ht.2) t ht
  -- Characterize lower and upper boundary cones of OrderingStarFan B (σ i) c.
  have hstar_low : ∀ (i : Fin m) (c : K.Cell),
      fanBoundaryCones (OrderingStarFan B (σ i) c) (0, -1) =
        OrderingCutBoundary B σ i.castSucc c ∩ OrderingStar B (σ i) c := by
    intro i c; ext γ
    rw [mem_fanBoundaryCones, hcut_eq i.castSucc c, Set.mem_inter_iff, hinter_iff i.castSucc c γ]
    constructor
    · rintro ⟨hγS, p, hpγ, hrel, hev⟩
      have hγm := hstar_sub _ c hγS
      have hp_supp : p ∈ (OrderingStarFan B (σ i) c).support :=
        (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ, hγS, hpγ⟩
      have hfib := (hstar_fiber i c p.1 (hfst_nonneg c hγm hpγ)).2 ⟨p, hp_supp, rfl⟩
      have hp_icc : p.2 ∈ Set.Icc (g i.castSucc c p.1) (g i.succ c p.1) := by
        rwa [← hfib]
      have hp_eq : p.2 = g i.castSucc c p.1 := by
        by_contra hne
        have hlt : g i.castSucc c p.1 < p.2 := lt_of_le_of_ne hp_icc.1 (Ne.symm hne)
        obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 hlt)) hev).exists
        apply hnot
        have hin : p.2 - ε ∈ Set.Icc (g i.castSucc c p.1) (g i.succ c p.1) :=
          ⟨by linarith, by linarith [hp_icc.2]⟩
        rw [← hfib] at hin
        have hpeq : p + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 - ε) := by
          ext <;> simp [sub_eq_add_neg]
        exact hpeq.symm ▸ hin
      have hγC : γ ∈ OrderingLower B σ i.castSucc c ∩ OrderingRemaining B σ i.castSucc c := by
        obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
        obtain ⟨hg_icc, hAL, -⟩ := hg_spec i.castSucc c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
        have hpL : p.2 ∈ Set.Icc a (g i.castSucc c p.1) := ⟨hp_eq ▸ hg_icc.1, hp_eq.le⟩
        rw [← hAL] at hpL
        obtain ⟨γ', hγ'L, hpγ'⟩ := hpL
        have hγ'm : γ' ∈ (B.fan c).cones := by
          rcases hγ'L with h | ⟨j, -, h⟩
          · exact (mem_fanBoundaryCones.1 h).1
          · exact hstar_sub _ c h
        exact ⟨hL_face i.castSucc c hγ'L (isFaceOf_of_isRelInt_mem hγm hγ'm hpγ hrel hpγ'),
          Or.inr ⟨i, le_rfl, hγS⟩⟩
      exact ⟨(hinter_iff i.castSucc c γ).1 hγC, hγS⟩
    · rintro ⟨⟨hγm, hgr⟩, hγS⟩
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      have hp_supp : p ∈ (OrderingStarFan B (σ i) c).support :=
        (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ, hγS, hpγ⟩
      have hfib := (hstar_fiber i c p.1 (hfst_nonneg c hγm hpγ)).2 ⟨p, hp_supp, rfl⟩
      refine ⟨hγS, p, hpγ, hrel, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε hmem
      have hmem' : (p.1, p.2 - ε) ∈ (OrderingStarFan B (σ i) c).support := by
        have hpeq : p + ε • ((0, -1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 - ε) := by
          ext <;> simp [sub_eq_add_neg]
        exact hpeq ▸ hmem
      rw [← Set.mem_ofPred_eq (p := fun t => (p.1, t) ∈ (OrderingStarFan B (σ i) c).support), hfib] at hmem'
      linarith [hmem'.1, hgr p hpγ, Set.mem_Ioi.1 hε]
  have hstar_up : ∀ (i : Fin m) (c : K.Cell),
      fanBoundaryCones (OrderingStarFan B (σ i) c) (0, 1) =
        OrderingCutBoundary B σ i.succ c ∩ OrderingStar B (σ i) c := by
    intro i c; ext γ
    rw [mem_fanBoundaryCones, hcut_eq i.succ c, Set.mem_inter_iff, hinter_iff i.succ c γ]
    constructor
    · rintro ⟨hγS, p, hpγ, hrel, hev⟩
      have hγm := hstar_sub _ c hγS
      have hp_supp : p ∈ (OrderingStarFan B (σ i) c).support :=
        (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ, hγS, hpγ⟩
      have hfib := (hstar_fiber i c p.1 (hfst_nonneg c hγm hpγ)).2 ⟨p, hp_supp, rfl⟩
      have hp_icc : p.2 ∈ Set.Icc (g i.castSucc c p.1) (g i.succ c p.1) := by
        rwa [← hfib]
      have hp_eq : p.2 = g i.succ c p.1 := by
        by_contra hne
        have hlt : p.2 < g i.succ c p.1 := lt_of_le_of_ne hp_icc.2 hne
        obtain ⟨ε, ⟨hε0, hε1⟩, hnot⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (sub_pos.2 hlt)) hev).exists
        apply hnot
        have hin : p.2 + ε ∈ Set.Icc (g i.castSucc c p.1) (g i.succ c p.1) :=
          ⟨by linarith [hp_icc.1], by linarith⟩
        rw [← hfib] at hin
        have hpeq : p + ε • ((0, 1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 + ε) := by ext <;> simp
        exact hpeq.symm ▸ hin
      have hγC : γ ∈ OrderingLower B σ i.succ c ∩ OrderingRemaining B σ i.succ c := by
        obtain ⟨a, b, hab_le, hab⟩ := B.fiber_segment c p.1 (hfst_nonneg c hγm hpγ)
        obtain ⟨hg_icc, -, hAR⟩ := hg_spec i.succ c p.1 (hfst_nonneg c hγm hpγ) a b hab_le hab
        have hpR : p.2 ∈ Set.Icc (g i.succ c p.1) b := ⟨hp_eq.ge, hp_eq ▸ hg_icc.2⟩
        rw [← hAR] at hpR
        obtain ⟨γ', hγ'R, hpγ'⟩ := hpR
        have hγ'm : γ' ∈ (B.fan c).cones := by
          rcases hγ'R with h | ⟨j, -, h⟩
          · exact (mem_fanBoundaryCones.1 h).1
          · exact hstar_sub _ c h
        exact ⟨Or.inr ⟨i, Nat.lt_succ_self _, hγS⟩,
          hR_face i.succ c hγ'R (isFaceOf_of_isRelInt_mem hγm hγ'm hpγ hrel hpγ')⟩
      exact ⟨(hinter_iff i.succ c γ).1 hγC, hγS⟩
    · rintro ⟨⟨hγm, hgr⟩, hγS⟩
      obtain ⟨p, hpγ, hrel⟩ := exists_isRelInt_of_fg ((B.fan c).isToricCone hγm).fg
      have hp_supp : p ∈ (OrderingStarFan B (σ i) c).support :=
        (OrderingStarFan B (σ i) c).mem_support.2 ⟨γ, hγS, hpγ⟩
      have hfib := (hstar_fiber i c p.1 (hfst_nonneg c hγm hpγ)).2 ⟨p, hp_supp, rfl⟩
      refine ⟨hγS, p, hpγ, hrel, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε hmem
      have hmem' : (p.1, p.2 + ε) ∈ (OrderingStarFan B (σ i) c).support := by
        have hpeq : p + ε • ((0, 1) : (K.rays c → ℝ) × ℝ) = (p.1, p.2 + ε) := by ext <;> simp
        exact hpeq ▸ hmem
      rw [← Set.mem_ofPred_eq (p := fun t => (p.1, t) ∈ (OrderingStarFan B (σ i) c).support), hfib] at hmem'
      linarith [hmem'.2, hgr p hpγ, Set.mem_Ioi.1 hε]
  refine ⟨Γ, ?_, ?_, hΓ_cones, ?_, ?_, ?_, ?_⟩
  · -- Γ 0 = B.lower
    refine hsub_ext fun c => ?_
    rw [hΓ_cones 0 c, B.lower_cones c]
    dsimp only [OrderingCut]
    congr 1; ext γ
    rw [hcut_eq 0 c, hinter_iff 0 c γ, hlow_iff c γ]
  · -- Γ (Fin.last m) = B.upper
    refine hsub_ext fun c => ?_
    rw [hΓ_cones (Fin.last m) c, B.upper_cones c]
    dsimp only [OrderingCut]
    congr 1; ext γ
    rw [hcut_eq (Fin.last m) c, hinter_iff (Fin.last m) c γ, hup_iff c γ]
  · -- A_i^- ⊆ Γ i.castSucc
    intro i c
    rw [hΓ_cones i.castSucc c]
    simp only [OrderingStarBoundary, OrderingCut, hstar_low i c]
    exact Set.image_mono Set.inter_subset_left
  · -- A_i^+ ⊆ Γ i.succ
    intro i c
    rw [hΓ_cones i.succ c]
    simp only [OrderingStarBoundary, OrderingCut, hstar_up i c]
    exact Set.image_mono Set.inter_subset_left
  · -- step transition equation
    intro i c
    have hinj : ∀ k {γ₁ γ₂}, γ₁ ∈ OrderingCutBoundary B σ k c → γ₂ ∈ OrderingCutBoundary B σ k c →
        γ₁.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) = γ₂.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) →
        γ₁ = γ₂ := by
      intro k γ₁ γ₂ h₁ h₂ heq
      have hgr₁ := ((hinter_iff k c γ₁).1 (hcut_eq k c ▸ h₁)).2
      have hgr₂ := ((hinter_iff k c γ₂).1 (hcut_eq k c ▸ h₂)).2
      ext q; constructor
      · intro hq
        have : q.1 ∈ γ₂.map (LinearMap.fst ℝ _ ℝ) := heq ▸ ⟨q, hq, rfl⟩
        obtain ⟨q', hq', hq'1⟩ := this
        have : q' = q := Prod.ext hq'1 ((hgr₂ q' hq').trans ((congrArg (g k c) hq'1).trans (hgr₁ q hq).symm))
        exact this ▸ hq'
      · intro hq
        have : q.1 ∈ γ₁.map (LinearMap.fst ℝ _ ℝ) := heq.symm ▸ ⟨q, hq, rfl⟩
        obtain ⟨q', hq', hq'1⟩ := this
        have : q' = q := Prod.ext hq'1 ((hgr₁ q' hq').trans ((congrArg (g k c) hq'1).trans (hgr₂ q hq).symm))
        exact this ▸ hq'
    have hnotS_iff : ∀ γ, γ ∉ OrderingStar B (σ i) c →
        (γ ∈ OrderingCutBoundary B σ i.succ c ↔ γ ∈ OrderingCutBoundary B σ i.castSucc c) := by
      intro γ hnotS
      rw [hcut_eq i.succ c, hcut_eq i.castSucc c]
      constructor
      · rintro ⟨hL, hR⟩
        refine ⟨?_, ?_⟩
        · rcases hL with hbnd | ⟨j, hjlt, hj⟩
          · exact Or.inl hbnd
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hjlt with hlt | heq
            · exact Or.inr ⟨j, hlt, hj⟩
            · exact absurd (Fin.ext heq ▸ hj) hnotS
        · rcases hR with hbnd | ⟨j, hjle, hj⟩
          · exact Or.inl hbnd
          · exact Or.inr ⟨j, Nat.le_of_succ_le hjle, hj⟩
      · rintro ⟨hL, hR⟩
        refine ⟨?_, ?_⟩
        · rcases hL with hbnd | ⟨j, hjlt, hj⟩
          · exact Or.inl hbnd
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjlt, hj⟩
        · rcases hR with hbnd | ⟨j, hjle, hj⟩
          · exact Or.inl hbnd
          · rcases Nat.eq_or_lt_of_le hjle with heq | hlt
            · exact absurd (Fin.ext heq.symm ▸ hj) hnotS
            · exact Or.inr ⟨j, hlt, hj⟩
    rw [hΓ_cones i.succ c, hΓ_cones i.castSucc c]
    simp only [OrderingStarBoundary, OrderingCut, hstar_low i c, hstar_up i c]
    ext ρ; constructor
    · rintro ⟨γ, hγs, rfl⟩
      by_cases hγS : γ ∈ OrderingStar B (σ i) c
      · exact Or.inr ⟨γ, ⟨hγs, hγS⟩, rfl⟩
      · have hγi := (hnotS_iff γ hγS).1 hγs
        refine Or.inl ⟨⟨γ, hγi, rfl⟩, fun h => ?_⟩
        obtain ⟨γ', ⟨hγ'i, hγ'S⟩, heq⟩ := h.1
        exact hγS (hinj i.castSucc hγ'i hγi heq ▸ hγ'S)
    · rintro (⟨⟨γ, hγi, rfl⟩, hnot⟩ | ⟨γ, ⟨hγs, -⟩, rfl⟩)
      · by_cases hγS : γ ∈ OrderingStar B (σ i) c
        · by_cases hγp : γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) ∈
              (fun γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
                γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) ''
                (OrderingCutBoundary B σ i.succ c ∩ OrderingStar B (σ i) c)
          · obtain ⟨γ', ⟨hγ's, -⟩, heq⟩ := hγp
            exact ⟨γ', hγ's, heq⟩
          · exact absurd ⟨⟨γ, ⟨hγi, hγS⟩, rfl⟩, hγp⟩ hnot
        · exact ⟨γ, (hnotS_iff γ hγS).2 hγi, rfl⟩
      · exact ⟨γ, hγs, rfl⟩
  · -- regularity when π-nonsingular
    intro hns k c
    rw [Fan.isRegular_iff]
    intro ρ hρ
    rw [hΓ_cones k c] at hρ
    obtain ⟨γ, hγC, rfl⟩ := hρ
    obtain ⟨hγm, hgr⟩ := (hinter_iff k c γ).1 (hcut_eq k c ▸ hγC)
    have hind : ¬ IsPiDependent γ := by
      rw [isPiDependent_iff, not_not]
      intro q₁ hq₁ q₂ hq₂ h1
      exact Prod.ext h1 ((hgr q₁ hq₁).trans ((congrArg (g k c) h1).trans (hgr q₂ hq₂).symm))
    exact (K.isPiNonsingularCone_iff.1 (isPiNonsingular_iff.1 hns c γ hγm hind)).2

/-- The circuits of a projective simplicial cobordism can be ordered so that collapsing the
stars in this order gives the subdivisions from the lower to the upper boundary: stage by
stage, `Γ k` is the projected lower boundary of the upper boundary together with the stars
not yet collapsed, and each step removes exactly the lower-boundary cones of the collapsing
star that are not also upper-boundary cones, retaining all other cones. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering"]
theorem cobordism_ordering (hB : B.IsProjective) :
    ∃ (m : ℕ) (σ : Fin m → OrderingCircuit B) (Γ : Fin (m + 1) → K.Subdivision),
      (∀ c τ, IsCircuit B c τ → ∃ i, IsOrderingCircuitCopy B (σ i) c τ) ∧
      (∀ i j, i ≠ j → ∀ c τ, IsOrderingCircuitCopy B (σ i) c τ →
        ¬ IsOrderingCircuitCopy B (σ j) c τ) ∧
      Γ 0 = B.lower ∧ Γ (Fin.last m) = B.upper ∧
      (∀ k : Fin (m + 1), ∀ c, ((Γ k).fan c).cones = OrderingCut B σ k c) ∧
      (∀ i : Fin m, ∀ c, OrderingStarBoundary B (σ i) c (0, -1) ⊆
        ((Γ i.castSucc).fan c).cones) ∧
      (∀ i : Fin m, ∀ c, OrderingStarBoundary B (σ i) c (0, 1) ⊆
        ((Γ i.succ).fan c).cones) ∧
      (∀ i : Fin m, ∀ c, ((Γ i.succ).fan c).cones =
        (((Γ i.castSucc).fan c).cones \
          (OrderingStarBoundary B (σ i) c (0, -1) \ OrderingStarBoundary B (σ i) c (0, 1))) ∪
          OrderingStarBoundary B (σ i) c (0, 1)) ∧
      (B.IsPiNonsingular → ∀ i c, ((Γ i).fan c).IsRegular) := by
  obtain ⟨m, σ, hcov, hdisj, hord, hstar_conv⟩ := cobordism_ordering_enum hB
  obtain ⟨Γ, h⟩ := cobordism_ordering_of_enum hB σ hcov hdisj hord hstar_conv
  exact ⟨m, σ, Γ, hcov, hdisj, h⟩

end ConeComplex.Cobordism

end HodgeAtoms
