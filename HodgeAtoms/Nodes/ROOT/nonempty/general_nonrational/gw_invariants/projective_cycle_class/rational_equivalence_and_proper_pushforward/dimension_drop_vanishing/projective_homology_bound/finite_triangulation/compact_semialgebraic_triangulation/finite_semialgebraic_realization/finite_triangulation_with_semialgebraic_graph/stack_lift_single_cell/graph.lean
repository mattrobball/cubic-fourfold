module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.SimplicialComplex.Rectilinear
public import TauCeti.Analysis.Convex.RegionBetween
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.OpenSimplex
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
public import TauCeti.Analysis.Convex.Function.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.carrier

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftAffinePoly {N0 : ℕ} {β : Type*} [Finite β] [DecidableEq β]
    (π : Fin N0 → β) (f : EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ) :
    ∃ p : MvPolynomial β ℝ, ∀ z : β → ℝ,
      MvPolynomial.eval z p = f (WithLp.toLp 2 (z ∘ π)) := by
  refine ⟨MvPolynomial.C (f 0) + ∑ i, MvPolynomial.C
    (f (WithLp.toLp 2 (Pi.single i 1)) - f 0) * MvPolynomial.X (π i), ?_⟩
  intro z
  have hlin : ∀ y : EuclideanSpace ℝ (Fin N0), f.linear y = f y - f 0 := by
    intro y
    have h := f.toAffineMap.linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at h
    exact h
  have hsum : WithLp.toLp 2 (z ∘ π) =
      ∑ i, (z ∘ π) i • WithLp.toLp 2 (Pi.single i 1) := by
    have h1 : (z ∘ π) = ∑ i, (z ∘ π) i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
    nth_rewrite 1 [h1]
    simp only [WithLp.toLp_sum, WithLp.toLp_smul]
  have hfx : f (WithLp.toLp 2 (z ∘ π)) =
      f 0 + ∑ i, (z ∘ π) i * (f (WithLp.toLp 2 (Pi.single i 1)) - f 0) := by
    have h1 : ∀ y : EuclideanSpace ℝ (Fin N0), f y = f 0 + f.linear y := by
      intro y
      have h := hlin y
      linarith [h]
    rw [hsum, h1, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hlin, smul_eq_mul]
  rw [hfx]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem stackLiftHullDense {N0 : ℕ}
    {L0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) :
    convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ⊆
      closure (intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) := by
  intro y hy
  have hCne : (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))).Nonempty := by
    obtain ⟨v, hv⟩ := L0.nonempty_of_mem_faces hτ
    exact ⟨v, subset_convexHull ℝ _ hv⟩
  obtain ⟨c, hc⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hCne
  have hyIC : y ∈ intrinsicClosure ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
    rw [intrinsicClosure_eq_closure,
      (τ.finite_toSet.isClosed_convexHull ℝ).closure_eq]
    exact hy
  have hseg : ∀ n : ℕ, 1 ≤ n →
      (1 / ((n : ℝ) + 1)) • c + (1 - 1 / ((n : ℝ) + 1)) • y ∈
        intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
    intro n hn
    apply (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc hyIC
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (1 : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one hn1]
      have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    refine ⟨1 / ((n : ℝ) + 1), 1 - 1 / ((n : ℝ) + 1), by positivity, by linarith, by ring, rfl⟩
  have hε : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • c + (1 - 1 / ((n : ℝ) + 1)) • y)
      atTop (𝓝 y) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • c) atTop (𝓝 0) := by
      simpa using hε.smul_const c
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) • y) atTop (𝓝 y) := by
      have h3 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hε
      simpa using h3.smul_const y
    simpa using h1.add h2
  exact mem_closure_of_tendsto htend (eventually_atTop.mpr ⟨1, fun n hn => hseg n hn⟩)

theorem stackLiftHullCoords {N0 : ℕ}
    {L0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) :
    TauCeti.IsSemialgebraic {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
      intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} ∧
    TauCeti.IsSemialgebraic {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
      convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} := by
  classical
  have hint : TauCeti.IsSemialgebraic {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
      intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} := by
    have hset : {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
        intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} =
        (fun zw : (Fin N0 ⊕ τ) → ℝ => zw ∘ Sum.inl) ''
          {zw : (Fin N0 ⊕ τ) → ℝ |
            (∀ i : τ, 0 < zw (Sum.inr i)) ∧
            (∑ i : τ, zw (Sum.inr i)) = 1 ∧
            ∀ j : Fin N0, zw (Sum.inl j) =
              ∑ i : τ, zw (Sum.inr i) * ((i.val) j)} := by
      ext x
      constructor
      · intro hx
        have hx' : WithLp.toLp 2 x ∈ intrinsicInterior ℝ
            (convexHull ℝ (Set.range ((↑) : τ → EuclideanSpace ℝ (Fin N0)))) := by
          rwa [Subtype.range_coe_subtype]
        obtain ⟨w, hwpos, hwsum, hwcomb⟩ :=
          (L0.indep hτ).mem_intrinsicInterior_convexHull_iff.1 hx'
        refine ⟨Sum.elim x w, ⟨hwpos, hwsum, ?_⟩, rfl⟩
        intro j
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin N0) => v j) hwcomb
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum] at hj
        have h2 : ∀ v : EuclideanSpace ℝ (Fin N0), v j = WithLp.ofLp v j := fun v => rfl
        simp only [h2, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul] at hj
        exact hj.symm
      · rintro ⟨zw, ⟨hwpos, hwsum, hzw⟩, rfl⟩
        show WithLp.toLp 2 (zw ∘ Sum.inl) ∈ intrinsicInterior ℝ
          (convexHull ℝ ((τ : Set (EuclideanSpace ℝ (Fin N0)))))
        rw [show ((τ : Set (EuclideanSpace ℝ (Fin N0)))) =
          Set.range ((↑) : τ → EuclideanSpace ℝ (Fin N0)) from by
          rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]]
        apply (L0.indep hτ).mem_intrinsicInterior_convexHull_iff.2
        refine ⟨fun i => zw (Sum.inr i), hwpos, hwsum, ?_⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum]
        ext j
        have h2 : ∀ v : EuclideanSpace ℝ (Fin N0), v j = WithLp.ofLp v j := fun v => rfl
        simp only [h2, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
        exact (hzw j).symm
    rw [hset]
    have hproj : TauCeti.IsSemialgebraicMap
        (fun zw : (Fin N0 ⊕ τ) → ℝ => zw ∘ Sum.inl) := by
      have h := (AffineMap.pi (fun i =>
        (LinearMap.proj (φ := fun _ : Fin N0 ⊕ τ => ℝ) (Sum.inl i)).toAffineMap)).isSemialgebraicMap
      refine h.congr (fun zw => ?_)
      funext i
      rfl
    refine hproj.isSemialgebraic_image ?_
    have h1 : TauCeti.IsSemialgebraic {zw : (Fin N0 ⊕ τ) → ℝ | ∀ i : τ, 0 < zw (Sum.inr i)} := by
      have heq : {zw : (Fin N0 ⊕ τ) → ℝ | ∀ i : τ, 0 < zw (Sum.inr i)} =
          ⋂ i : τ, {zw : (Fin N0 ⊕ τ) → ℝ | 0 < zw (Sum.inr i)} := by
        ext zw
        simp [Set.mem_iInter]
      rw [heq]
      apply TauCeti.IsSemialgebraic.iInter
      intro i
      have h := TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin N0 ⊕ τ) ℝ)
      simpa using h
    have h2 : TauCeti.IsSemialgebraic {zw : (Fin N0 ⊕ τ) → ℝ | (∑ i : τ, zw (Sum.inr i)) = 1} := by
      have h := TauCeti.isSemialgebraic_eval_eq_zero
        (∑ i : τ, MvPolynomial.X (Sum.inr i) - 1 : MvPolynomial (Fin N0 ⊕ τ) ℝ)
      convert h using 1
      ext zw
      simp [sub_eq_zero]
    have h3 : TauCeti.IsSemialgebraic {zw : (Fin N0 ⊕ τ) → ℝ |
        ∀ j : Fin N0, zw (Sum.inl j) = ∑ i : τ, zw (Sum.inr i) * ((i.val) j)} := by
      have heq : {zw : (Fin N0 ⊕ τ) → ℝ |
          ∀ j : Fin N0, zw (Sum.inl j) = ∑ i : τ, zw (Sum.inr i) * ((i.val) j)} =
          ⋂ j : Fin N0, {zw : (Fin N0 ⊕ τ) → ℝ |
            zw (Sum.inl j) = ∑ i : τ, zw (Sum.inr i) * ((i.val) j)} := by
        ext zw
        simp [Set.mem_iInter]
      rw [heq]
      apply TauCeti.IsSemialgebraic.iInter
      intro j
      have h := TauCeti.isSemialgebraic_eval_eq_zero
        (MvPolynomial.X (Sum.inl j) -
          ∑ i : τ, MvPolynomial.C ((i.val) j) * MvPolynomial.X (Sum.inr i) :
          MvPolynomial (Fin N0 ⊕ τ) ℝ)
      convert h using 1
      ext zw
      have hev : MvPolynomial.eval zw (MvPolynomial.X (Sum.inl j) -
          ∑ i : τ, MvPolynomial.C ((i.val) j) * MvPolynomial.X (Sum.inr i)) =
          zw (Sum.inl j) - ∑ i : τ, ((i.val) j) * zw (Sum.inr i) := by
        simp [map_sum]
      show zw (Sum.inl j) = ∑ i : τ, zw (Sum.inr i) * ((i.val) j) ↔
        MvPolynomial.eval zw (MvPolynomial.X (Sum.inl j) -
          ∑ i : τ, MvPolynomial.C ((i.val) j) * MvPolynomial.X (Sum.inr i)) = 0
      rw [hev, sub_eq_zero,
        show (∑ i : τ, zw (Sum.inr i) * ((i.val) j)) =
          ∑ i : τ, ((i.val) j) * zw (Sum.inr i) from
          Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
    exact h1.inter (h2.inter h3)
  refine ⟨hint, ?_⟩
  have hclosed : IsClosed (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
    τ.finite_toSet.isClosed_convexHull ℝ
  have hEq : convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) =
      closure (intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :=
    Subset.antisymm (stackLiftHullDense τ hτ) (closure_minimal intrinsicInterior_subset hclosed)
  have hmem : ∀ (S : Set (EuclideanSpace ℝ (Fin N0))) (x : Fin N0 → ℝ),
      x ∈ (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) '' S ↔ WithLp.toLp 2 x ∈ S := by
    intro S x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h2 : WithLp.toLp 2 x = y := by
        rw [← hyx]
        show WithLp.toLp 2 (WithLp.ofLp y) = y
        exact WithLp.toLp_ofLp 2 y
      rwa [h2]
    · intro hx
      refine ⟨WithLp.toLp 2 x, hx, ?_⟩
      show WithLp.ofLp (WithLp.toLp 2 x) = x
      exact WithLp.ofLp_toLp 2 x
  have hset2 : {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
        convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} =
      closure {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
        intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} := by
    have e1 : {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
          intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} =
        (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
          intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
      ext x
      show WithLp.toLp 2 x ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ↔ _
      exact (hmem _ x).symm
    have e2 : {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
          convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} =
        (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
          convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) := by
      ext x
      show WithLp.toLp 2 x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ↔ _
      exact (hmem _ x).symm
    calc {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
          convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))}
        = (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
          convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) := e2
      _ = (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
          closure (intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :=
        congrArg (⇑(PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) '' ·) hEq
      _ = closure ((PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
          intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :=
        (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)).image_closure _
      _ = closure {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
          intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} := by
        rw [e1]
  rw [hset2]
  exact hint.closure

theorem stackLiftEndpointGraph {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {cellOf : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))), τ ∈ L0.faces → Set (Fin n → ℝ)}
    {σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B)}
    {Ffun : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        EuclideanSpace ℝ (Fin N0) → ℝ}
    {Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ}
    {bpS : K0.space → (Fin n → ℝ)}
    {G0set : Set ((Fin N0 ⊕ Fin n) → ℝ)}
    (hL0space : L0.space = K0.space)
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hG0semi : TauCeti.IsSemialgebraic G0set)
    (hG0char : ∀ z : (Fin N0 ⊕ Fin n) → ℝ, z ∈ G0set ↔
      ∃ hx : WithLp.toLp 2 (z ∘ Sum.inl) ∈ K0.space,
        z ∘ Sum.inr = bpS ⟨WithLp.toLp 2 (z ∘ Sum.inl), hx⟩)
    (hθgraph : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)),
      TauCeti.IsSemialgebraic {z : (Fin n ⊕ Fin 1) → ℝ |
        ∃ hy : z ∘ Sum.inl ∈ B, (z ∘ Sum.inr) 0 = θ B j ⟨z ∘ Sum.inl, hy⟩})
    (hFint : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf τ hτ ⊆ closure D) (i : Fin (k D))
        (x : K0.space),
        (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) →
        Ffun τ hτ D hD hBD i x.val = θ (cellOf τ hτ)
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBD i)
          ⟨bpS x, (hcellOf_spec τ hτ).2 x hx⟩)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hFcont : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf τ hτ ⊆ closure D) (i : Fin (k D)),
        ContinuousOn (Ffun τ hτ D hD hBD i)
          (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
    (hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0)
        (hi2 : i.val ≠ k (cellOf τ hτ) + 1) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0)
    (hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
        (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0)
    (hL0fin : L0.faces.Finite)
    (sC : Finset (EuclideanSpace ℝ (Fin N0))) (hsC : sC ∈ L0.faces)
    (FF : EuclideanSpace ℝ (Fin N0) → ℝ)
    (Lidx : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      τ ⊆ sC → Fin (k (cellOf τ hτ) + 2))
    (hEqOn : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC),
      Set.EqOn FF (Fext τ hτ (Lidx τ hτ hτs))
        (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :
    TauCeti.IsSemialgebraic {z : (Fin N0 ⊕ Fin 1) → ℝ |
      WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (sC : Set (EuclideanSpace ℝ (Fin N0))) ∧
      (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} := by
  classical
  -- The projection to the first coordinates, as a semialgebraic map.
  have hproj1 : TauCeti.IsSemialgebraicMap
      (fun z : (Fin N0 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) := by
    have h := (AffineMap.pi (fun i =>
      (LinearMap.proj (φ := fun _ : Fin N0 ⊕ Fin 1 => ℝ) (Sum.inl i)).toAffineMap)).isSemialgebraicMap
    refine h.congr (fun zw => ?_)
    funext i
    rfl
  have hτgraph : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
      (hτs : τ ⊆ sC),
      TauCeti.IsSemialgebraic {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} := by
    intro τ hτ hτs
    have hEqFF : ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
        FF x = Fext τ hτ (Lidx τ hτ hτs) x := fun x hx => hEqOn τ hτ hτs hx
    by_cases hjeq0 : (Lidx τ hτ hτs).val = 0
    · have hsetEq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} =
          (fun z : (Fin N0 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
            {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} ∩
          {z : (Fin N0 ⊕ Fin 1) → ℝ | (z ∘ Sum.inr) 0 = -C0} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [h2, hEqFF _ h1, hFext0 τ hτ _ hjeq0]
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [hEqFF _ h1, hFext0 τ hτ _ hjeq0]
          exact h2
      rw [hsetEq]
      apply TauCeti.IsSemialgebraic.inter
      · exact hproj1.isSemialgebraic_preimage (stackLiftHullCoords τ hτ).2
      · have h := TauCeti.isSemialgebraic_eval_eq_zero
          (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (-C0) :
            MvPolynomial (Fin N0 ⊕ Fin 1) ℝ)
        convert h using 1
        ext z
        simp only [Set.mem_setOf_eq, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Function.comp_apply]
        constructor <;> intro h <;> linarith [h]
    by_cases hjeqtop : (Lidx τ hτ hτs).val = k (cellOf τ hτ) + 1
    · have hsetEq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} =
          (fun z : (Fin N0 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
            {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} ∩
          {z : (Fin N0 ⊕ Fin 1) → ℝ | (z ∘ Sum.inr) 0 = C0} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [h2, hEqFF _ h1, hFextTop τ hτ _ hjeqtop]
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [hEqFF _ h1, hFextTop τ hτ _ hjeqtop]
          exact h2
      rw [hsetEq]
      apply TauCeti.IsSemialgebraic.inter
      · exact hproj1.isSemialgebraic_preimage (stackLiftHullCoords τ hτ).2
      · have h := TauCeti.isSemialgebraic_eval_eq_zero
          (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C C0 :
            MvPolynomial (Fin N0 ⊕ Fin 1) ℝ)
        convert h using 1
        ext z
        simp [sub_eq_zero]
    · -- Middle case: FF agrees with a continuous extension of a section.
      set j0 : Fin (k (cellOf τ hτ)) :=
        ⟨(Lidx τ hτ hτs).val - 1, by have h1 := (Lidx τ hτ hτs).isLt; omega⟩ with hj0def
      have hFFfun : ∀ x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))),
          FF x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0 x := by
        intro x hx
        rw [hEqFF x hx]
        exact hFextMid τ hτ _ hjeq0 hjeqtop x
      have hsetEq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} =
          {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 =
            Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
              (WithLp.toLp 2 (z ∘ Sum.inl))} := by
        ext z
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2.trans (hFFfun _ h1)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, h2.trans (hFFfun _ h1).symm⟩
      rw [hsetEq]
      -- The graph over the open simplex, via the section graph and the base graph.
      have hGint : TauCeti.IsSemialgebraic {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈
            intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
          (z ∘ Sum.inr) 0 =
            Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
              (WithLp.toLp 2 (z ∘ Sum.inl))} := by
        have hπ : TauCeti.IsSemialgebraicMap
            (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ =>
              Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) := by
          have h := (AffineMap.pi (Sum.elim
            (fun i => (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inl (Sum.inl i))).toAffineMap)
            (fun t => (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inr t)).toAffineMap))).isSemialgebraicMap
          refine h.congr (fun zw => ?_)
          funext c
          cases c with
          | inl i => rfl
          | inr t => rfl
        have hΦa : TauCeti.IsSemialgebraicMap
            (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ => z ∘ Sum.inl) := by
          have h := (AffineMap.pi (fun i =>
            (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inl i)).toAffineMap)).isSemialgebraicMap
          refine h.congr (fun zw => ?_)
          funext i
          rfl
        have hΦb : TauCeti.IsSemialgebraicMap
            (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ =>
              Sum.elim ((z ∘ Sum.inl) ∘ Sum.inr) (z ∘ Sum.inr) :
              (((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ) → ((Fin n ⊕ Fin 1) → ℝ)) := by
          have h := (AffineMap.pi (Sum.elim
            (fun i => (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inl (Sum.inr i))).toAffineMap)
            (fun t => (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inr t)).toAffineMap))).isSemialgebraicMap
          refine h.congr (fun zw => ?_)
          funext c
          cases c with
          | inl i => rfl
          | inr t => rfl
        have hΦc : TauCeti.IsSemialgebraicMap
            (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ => z ∘ Sum.inl ∘ Sum.inl) := by
          have h := (AffineMap.pi (fun i =>
            (LinearMap.proj (φ := fun _ : (Fin N0 ⊕ Fin n) ⊕ Fin 1 => ℝ)
              (Sum.inl (Sum.inl i))).toAffineMap)).isSemialgebraicMap
          refine h.congr (fun zw => ?_)
          funext i
          rfl
        have hSeq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
            WithLp.toLp 2 (z ∘ Sum.inl) ∈
              intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
            (z ∘ Sum.inr) 0 =
              Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                (WithLp.toLp 2 (z ∘ Sum.inl))} =
            (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ =>
              Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) ''
              ((fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹' G0set ∩
                (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ =>
                  Sum.elim ((z ∘ Sum.inl) ∘ Sum.inr) (z ∘ Sum.inr)) ⁻¹'
                  {z : (Fin n ⊕ Fin 1) → ℝ |
                    ∃ hy : z ∘ Sum.inl ∈ cellOf τ hτ,
                      (z ∘ Sum.inr) 0 = θ (cellOf τ hτ) j0 ⟨z ∘ Sum.inl, hy⟩} ∩
                (fun z : ((Fin N0 ⊕ Fin n) ⊕ Fin 1) → ℝ => z ∘ Sum.inl ∘ Sum.inl) ⁻¹'
                  {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
                    intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))}) := by
          ext w
          constructor
          · rintro ⟨hxint, hseq⟩
            have hxK : WithLp.toLp 2 (w ∘ Sum.inl) ∈ K0.space := by
              have h1 := L0.convexHull_subset_space hτ (intrinsicInterior_subset hxint)
              rwa [hL0space] at h1
            have hg0 : Sum.elim (w ∘ Sum.inl)
                (bpS ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩) ∈ G0set := by
              rw [hG0char]
              exact ⟨hxK, rfl⟩
            have h1 := hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
              ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩ hxint
            rw [hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j0
              ⟨bpS ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩,
                (hcellOf_spec τ hτ).2 ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩ hxint⟩] at h1
            refine ⟨Sum.elim (Sum.elim (w ∘ Sum.inl)
              (bpS ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩)) (w ∘ Sum.inr),
              ⟨⟨hg0, ⟨(hcellOf_spec τ hτ).2 ⟨WithLp.toLp 2 (w ∘ Sum.inl), hxK⟩ hxint,
                hseq.trans h1⟩⟩, hxint⟩, ?_⟩
            funext c
            cases c with
            | inl i => rfl
            | inr t =>
              simp only [Sum.elim_inr]
              rfl
          · rintro ⟨zw, hzwS, rfl⟩
            obtain ⟨hzwAB, hzw2⟩ := hzwS
            obtain ⟨hzw0, hzw1⟩ := hzwAB
            have hxint : WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl) ∈
                intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
              hzw2
            obtain ⟨hxK, hbpE⟩ := (hG0char _).mp hzw0
            obtain ⟨hyB, hθeq⟩ := hzw1
            refine ⟨hxint, ?_⟩
            have h1 := hFint τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
              ⟨WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl), hxK⟩ hxint
            rw [hσself (cellOf τ hτ) (hcellOf_spec τ hτ).1 j0
              ⟨bpS ⟨WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl), hxK⟩,
                (hcellOf_spec τ hτ).2 ⟨WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl), hxK⟩ hxint⟩] at h1
            have h2 : (⟨bpS ⟨WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl), hxK⟩,
                (hcellOf_spec τ hτ).2 ⟨WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl), hxK⟩ hxint⟩ :
                cellOf τ hτ) =
              ⟨(zw ∘ Sum.inl) ∘ Sum.inr, hyB⟩ :=
              Subtype.ext hbpE.symm
            show (zw ∘ Sum.inr) 0 =
              Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                (WithLp.toLp 2 (zw ∘ Sum.inl ∘ Sum.inl))
            rw [h1, h2]
            exact hθeq
        rw [hSeq]
        refine hπ.isSemialgebraic_image (TauCeti.IsSemialgebraic.inter
          (TauCeti.IsSemialgebraic.inter
            (hΦa.isSemialgebraic_preimage hG0semi)
            (hΦb.isSemialgebraic_preimage (hθgraph _ (hcellOf_spec τ hτ).1 j0)))
          (hΦc.isSemialgebraic_preimage (stackLiftHullCoords τ hτ).1))
      -- Close the graph over the open simplex to the hull.
      have hclEq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 =
            Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
              (WithLp.toLp 2 (z ∘ Sum.inl))} =
          closure {z : (Fin N0 ⊕ Fin 1) → ℝ |
            WithLp.toLp 2 (z ∘ Sum.inl) ∈
              intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
            (z ∘ Sum.inr) 0 =
              Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                (WithLp.toLp 2 (z ∘ Sum.inl))} ∩
          (fun z : (Fin N0 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
            {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hz1, hz2⟩
          refine ⟨?_, hz1⟩
          rw [mem_closure_iff]
          intro U hUopen hzU
          have hcontF : ContinuousOn
              (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0)
              (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
            hFcont τ hτ _ _ _ _
          have hT : Tendsto (fun y : Fin N0 → ℝ =>
              Sum.elim y (fun _ => Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1
                subset_closure j0 (WithLp.toLp 2 y)))
              (𝓝[{x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
                intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))}]
                (z ∘ Sum.inl)) (𝓝 z) := by
            apply tendsto_pi_nhds.mpr
            intro c
            cases c with
            | inl i =>
              exact ((continuous_apply i).tendsto _).mono_left nhdsWithin_le_nhds
            | inr t =>
              have h1 : Tendsto (fun y : Fin N0 → ℝ => WithLp.toLp 2 y)
                  (𝓝[{x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
                    intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))}]
                    (z ∘ Sum.inl))
                  (𝓝[intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))]
                    (WithLp.toLp 2 (z ∘ Sum.inl))) :=
                tendsto_nhdsWithin_iff.mpr ⟨(PiLp.continuous_toLp 2 _).tendsto _ |>.mono_left
                  nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
              have h2 : Tendsto
                  (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0)
                  (𝓝[intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))]
                    (WithLp.toLp 2 (z ∘ Sum.inl)))
                  (𝓝 (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                    (WithLp.toLp 2 (z ∘ Sum.inl)))) :=
                (hcontF _ hz1).mono_left (nhdsWithin_mono _ intrinsicInterior_subset)
              have h3 := h2.comp h1
              have h5 : z (Sum.inr t) =
                  Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                    (WithLp.toLp 2 (z ∘ Sum.inl)) := by
                have ht0 : t = 0 := Subsingleton.elim t 0
                subst ht0
                exact hz2
              simp only [Sum.elim_inr]
              rw [h5]
              exact h3
          have hEv : ∀ᶠ y in 𝓝[{x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))}]
              (z ∘ Sum.inl),
              Sum.elim y (fun _ => Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1
                subset_closure j0 (WithLp.toLp 2 y)) ∈ U :=
            hT (hUopen.mem_nhds hzU)
          have hclx : (z ∘ Sum.inl) ∈ closure {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} := by
            have h1 : WithLp.toLp 2 (z ∘ Sum.inl) ∈
                closure (intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) :=
              stackLiftHullDense τ hτ hz1
            have h2 : closure {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
                intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} =
                (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
                  closure (intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) := by
              have e1 : {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
                  intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))} =
                  (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)) ''
                    intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) := by
                ext x
                constructor
                · intro hx
                  exact ⟨WithLp.toLp 2 x, hx, by
                    show WithLp.ofLp (WithLp.toLp 2 x) = x
                    exact WithLp.ofLp_toLp 2 x⟩
                · rintro ⟨y, hy, hyx⟩
                  show WithLp.toLp 2 x ∈
                    intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))
                  rw [← hyx]
                  show WithLp.toLp 2 (WithLp.ofLp y) ∈ _
                  rw [WithLp.toLp_ofLp]
                  exact hy
              rw [e1, (PiLp.homeomorph 2 (fun _ : Fin N0 => ℝ)).image_closure]
            rw [h2]
            exact ⟨WithLp.toLp 2 (z ∘ Sum.inl), h1, by
              show WithLp.ofLp (WithLp.toLp 2 (z ∘ Sum.inl)) = z ∘ Sum.inl
              exact WithLp.ofLp_toLp 2 _⟩
          haveI : NeBot (𝓝[{x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
              intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))}]
              (z ∘ Sum.inl)) :=
            mem_closure_iff_nhdsWithin_neBot.mp hclx
          obtain ⟨y, hyU, hys⟩ := (hEv.and self_mem_nhdsWithin).exists
          exact ⟨Sum.elim y (fun _ => Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1
            subset_closure j0 (WithLp.toLp 2 y)), hyU, hys, rfl⟩
        · rintro ⟨hzcl, hz1⟩
          refine ⟨hz1, ?_⟩
          haveI : NeBot (𝓝[{z : (Fin N0 ⊕ Fin 1) → ℝ |
              WithLp.toLp 2 (z ∘ Sum.inl) ∈
                intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
              (z ∘ Sum.inr) 0 =
                Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                  (WithLp.toLp 2 (z ∘ Sum.inl))}] z) :=
            mem_closure_iff_nhdsWithin_neBot.mp hzcl
          have hcontF : ContinuousOn
              (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0)
              (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) :=
            hFcont τ hτ _ _ _ _
          have hA : Tendsto (fun w : (Fin N0 ⊕ Fin 1) → ℝ => (w ∘ Sum.inr) 0)
              (𝓝[{z : (Fin N0 ⊕ Fin 1) → ℝ |
                WithLp.toLp 2 (z ∘ Sum.inl) ∈
                  intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
                (z ∘ Sum.inr) 0 =
                  Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                    (WithLp.toLp 2 (z ∘ Sum.inl))}] z) (𝓝 ((z ∘ Sum.inr) 0)) :=
            ((continuous_apply (Sum.inr 0)).tendsto z).mono_left nhdsWithin_le_nhds
          have hB : Tendsto (fun w : (Fin N0 ⊕ Fin 1) → ℝ =>
              Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                (WithLp.toLp 2 (w ∘ Sum.inl)))
              (𝓝[{z : (Fin N0 ⊕ Fin 1) → ℝ |
                WithLp.toLp 2 (z ∘ Sum.inl) ∈
                  intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
                (z ∘ Sum.inr) 0 =
                  Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                    (WithLp.toLp 2 (z ∘ Sum.inl))}] z)
              (𝓝 (Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                (WithLp.toLp 2 (z ∘ Sum.inl)))) := by
            have h1 : Tendsto (fun w : (Fin N0 ⊕ Fin 1) → ℝ =>
                WithLp.toLp 2 (w ∘ Sum.inl))
                (𝓝[{z : (Fin N0 ⊕ Fin 1) → ℝ |
                  WithLp.toLp 2 (z ∘ Sum.inl) ∈
                    intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
                  (z ∘ Sum.inr) 0 =
                    Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                      (WithLp.toLp 2 (z ∘ Sum.inl))}] z)
                (𝓝[intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))]
                  (WithLp.toLp 2 (z ∘ Sum.inl))) :=
              tendsto_nhdsWithin_iff.mpr ⟨by
                exact ((PiLp.continuous_toLp 2 _).comp
                  (by fun_prop)).tendsto z |>.mono_left nhdsWithin_le_nhds,
                eventually_of_mem self_mem_nhdsWithin (fun w hw => hw.1)⟩
            exact ((hcontF _ hz1).mono_left
              (nhdsWithin_mono _ intrinsicInterior_subset)).comp h1
          have hEqEv : (fun w : (Fin N0 ⊕ Fin 1) → ℝ => (w ∘ Sum.inr) 0) =ᶠ[
              𝓝[{z : (Fin N0 ⊕ Fin 1) → ℝ |
                WithLp.toLp 2 (z ∘ Sum.inl) ∈
                  intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
                (z ∘ Sum.inr) 0 =
                  Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                    (WithLp.toLp 2 (z ∘ Sum.inl))}] z]
              (fun w : (Fin N0 ⊕ Fin 1) → ℝ =>
                Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure j0
                  (WithLp.toLp 2 (w ∘ Sum.inl))) :=
            eventually_of_mem self_mem_nhdsWithin (fun w hw => hw.2)
          exact tendsto_nhds_unique hA (hB.congr' hEqEv.symm)
      rw [hclEq]
      exact hGint.closure.inter
        (hproj1.isSemialgebraic_preimage (stackLiftHullCoords τ hτ).2)
  have hsetEq : {z : (Fin N0 ⊕ Fin 1) → ℝ |
      WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (sC : Set (EuclideanSpace ℝ (Fin N0))) ∧
      (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} =
      ⋃ τ ∈ {τ : Finset (EuclideanSpace ℝ (Fin N0)) | τ ∈ L0.faces ∧ τ ⊆ sC},
        {z : (Fin N0 ⊕ Fin 1) → ℝ |
          WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))) ∧
          (z ∘ Sum.inr) 0 = FF (WithLp.toLp 2 (z ∘ Sum.inl))} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hz1, hz2⟩
      obtain ⟨τ, hτ, hτs, hzτ⟩ :=
        Geometry.SimplicialComplex.exists_mem_faces_subset_mem_intrinsicInterior hsC hz1
      exact ⟨τ, ⟨hτ, hτs⟩, intrinsicInterior_subset hzτ, hz2⟩
    · rintro ⟨τ, ⟨-, hτs⟩, hz1, hz2⟩
      exact ⟨convexHull_mono (Finset.coe_subset.mpr hτs) hz1, hz2⟩
  rw [hsetEq]
  exact TauCeti.IsSemialgebraic.biUnion
    (hL0fin.subset (t := {τ : Finset (EuclideanSpace ℝ (Fin N0)) | τ ∈ L0.faces ∧ τ ⊆ sC}) (fun τ hτ => hτ.1))
    (fun τ hτ => hτgraph τ hτ.1 hτ.2)

theorem stackLiftProjMap {σ τ : Type*} [Finite σ] [Finite τ] (π : τ → σ) :
    TauCeti.IsSemialgebraicMap (fun z : σ → ℝ => z ∘ π) := by
  have h := (AffineMap.pi (fun i =>
    (LinearMap.proj (φ := fun _ : σ => ℝ) (π i)).toAffineMap)).isSemialgebraicMap
  refine h.congr (fun zw => ?_)
  funext i
  rfl

theorem stackLiftGraphSemialgebraic {n N0 : ℕ} {C0 : ℝ}
    {𝒟 : Set (Set (Fin n → ℝ))} {k : Set (Fin n → ℝ) → ℕ}
    {θ : ∀ D : Set (Fin n → ℝ), Fin (k D) → D → ℝ}
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {L0 K0 : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N0))}
    {Sfam : Set (Finset (EuclideanSpace ℝ (Fin N0)) × (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ))}
    {σfun : ∀ (C : Set (Fin n → ℝ)), C ∈ 𝒟 → ∀ (B : Set (Fin n → ℝ)), B ∈ 𝒟 →
      B ⊆ closure C → Fin (k C) → Fin (k B)}
    {cellOf : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))), τ ∈ L0.faces → Set (Fin n → ℝ)}
    {Ffun : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟), cellOf τ hτ ⊆ closure D → Fin (k D) →
        EuclideanSpace ℝ (Fin N0) → ℝ}
    {Fext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → EuclideanSpace ℝ (Fin N0) → ℝ}
    {Aext : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
        Fin (k (cellOf τ hτ) + 2) → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {sC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → Finset (EuclideanSpace ℝ (Fin N0))}
    {F1C F2C : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → EuclideanSpace ℝ (Fin N0) → ℝ}
    {aC bC : ∀ C : Set (EuclideanSpace ℝ (Fin N0) × ℝ),
      C ∈ TauCeti.rectilinearCells Sfam → (EuclideanSpace ℝ (Fin N0) →ᴬ[ℝ] ℝ)}
    {Φ : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin N0) × ℝ}
    {bpS : K0.space → (Fin n → ℝ)} {bpE : EuclideanSpace ℝ (Fin N0) → (Fin n → ℝ)}
    {e0 : K0.space ≃ₜ ↥(WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A))))}
    {eTot : (EuclideanSpace ℝ (Fin N0) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N0 + 1))}
    {KD : ↥𝒟 → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (N0 + 1)))}
    {chart : ∀ D : ↥𝒟, (KD D).space ≃ₜ
      ↥(closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)))}
    {Dom : ↥𝒟 → Set (EuclideanSpace ℝ (Fin N0) × ℝ)}
    {rec : EuclideanSpace ℝ (Fin N0) × ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hstack : BoundaryMatchingSemialgebraicStacks 𝒟 k θ)
    (hLspace : L.space = ⋃₀ TauCeti.rectilinearCells Sfam)
    (hL0space : L0.space = K0.space)
    (hsC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam), sC C hC ∈ L0.faces)
    (hCeqC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      C = TauCeti.closedRegionBetween (⇑(aC C hC)) (⇑(bC C hC))
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (haffleC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        (aC C hC) x ≤ (bC C hC) x)
    (hcollapseC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (x : EuclideanSpace ℝ (Fin N0)),
      x ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) →
        ((aC C hC) x = (bC C hC) x ↔ F1C C hC x = F2C C hC x))
    (hBoxOfL : ∀ p : EuclideanSpace ℝ (Fin N0) × ℝ, p ∈ L.space →
      p.1 ∈ L0.space ∧ p.2 ∈ Set.Icc (-C0) C0)
    (hΦfst : ∀ (p : EuclideanSpace ℝ (Fin N0) × ℝ), p.1 ∈ L0.space →
      p.2 ∈ Set.Icc (-C0) C0 → (Φ p).1 = p.1)
    (hΦcell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p = vertInterp (F1C C hC) (F2C C hC) (⇑(aC C hC)) (⇑(bC C hC)) p)
    (hΦmemTC : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (p : EuclideanSpace ℝ (Fin N0) × ℝ),
      p ∈ C → Φ p ∈ TauCeti.closedRegionBetween (F1C C hC) (F2C C hC)
        (convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))))
    (hCanonCell : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam)
      (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces) (hτs : τ ⊆ sC C hC),
      ∃ L1 L2 : Fin (k (cellOf τ hτ) + 2),
        L1.val ≤ L2.val ∧ L2.val ≤ L1.val + 1 ∧
        Set.EqOn (F1C C hC) (Fext τ hτ L1) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (F2C C hC) (Fext τ hτ L2) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(aC C hC)) (⇑(Aext τ hτ L1)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) ∧
        Set.EqOn (⇑(bC C hC)) (⇑(Aext τ hτ L2)) (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
    (hcellOf_spec : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces),
      cellOf τ hτ ∈ 𝒟 ∧ ∀ x : K0.space,
        x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))) →
          bpS x ∈ cellOf τ hτ)
    (hbpE : ∀ (x : EuclideanSpace ℝ (Fin N0)) (hx : x ∈ K0.space), bpE x = bpS ⟨x, hx⟩)
    (hbpSdef : ∀ x : K0.space, bpS x = WithLp.ofLp (e0 x).val)
    (hFint : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf τ hτ ⊆ closure D) (i : Fin (k D))
        (x : K0.space),
        (hx : x.val ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0))))) →
        Ffun τ hτ D hD hBD i x.val = θ (cellOf τ hτ)
          (σfun D hD (cellOf τ hτ) (hcellOf_spec τ hτ).1 hBD i)
          ⟨bpS x, (hcellOf_spec τ hτ).2 x hx⟩)
    (hσself : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)) (x : B),
      σfun B hB B hB subset_closure j = j)
    (hFcont : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (D : Set (Fin n → ℝ)) (hD : D ∈ 𝒟) (hBD : cellOf τ hτ ⊆ closure D) (i : Fin (k D)),
        ContinuousOn (Ffun τ hτ D hD hBD i)
          (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin N0)))))
    (hFextMid : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val ≠ 0)
        (hi2 : i.val ≠ k (cellOf τ hτ) + 1) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = Ffun τ hτ (cellOf τ hτ) (hcellOf_spec τ hτ).1 subset_closure
        (⟨i.val - 1, by have h1 := i.isLt; omega⟩ : Fin (k (cellOf τ hτ))) x)
    (hFext0 : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = 0) (x : EuclideanSpace ℝ (Fin N0)),
      Fext τ hτ i x = -C0)
    (hFextTop : ∀ (τ : Finset (EuclideanSpace ℝ (Fin N0))) (hτ : τ ∈ L0.faces)
        (i : Fin (k (cellOf τ hτ) + 2)) (hi : i.val = k (cellOf τ hτ) + 1)
        (x : EuclideanSpace ℝ (Fin N0)), Fext τ hτ i x = C0)
    (hL0fin : L0.faces.Finite)
    (hgraph0 : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range fun x : K0.space =>
      WithLp.toLp 2 (Fin.append (fun i => x.val i) (fun j => (e0 x).val j))))
    (hRectFin : (TauCeti.rectilinearCells Sfam).Finite)
    (hadaptedA : ∀ (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (E : Set (Fin (n + 1) → ℝ)),
      E ∈ TauCeti.stackCells C (θ C) →
        E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) ∨ Disjoint E (u '' (WithLp.toLp 2 ⁻¹' A)))
    (hWUdecomp : ∀ (D : ↥𝒟) (w : Fin (n + 1) → ℝ),
      w ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      ∃ E ∈ TauCeti.stackCells D.val (θ D.val), E ⊆ u '' (WithLp.toLp 2 ⁻¹' A) ∧
        w ∈ closure E)
    (hmemClosurePiece : ∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      rec q ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)) ↔
      Fin.cons q.2 (bpE q.1) ∈ closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
        ⋃₀ TauCeti.stackCells D.val (θ D.val)))
    (hrecU : ∀ q, u (WithLp.ofLp (rec q)) = Fin.cons q.2 (bpE q.1))
    (hKDspace : ∀ D : ↥𝒟, (KD D).space = eTot '' Dom D)
    (hDomiff : ∀ (D : ↥𝒟) (q : EuclideanSpace ℝ (Fin N0) × ℝ),
      q ∈ Dom D ↔ q ∈ L.space ∧ rec (Φ q) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
        ⋃₀ TauCeti.stackCells D.val (θ D.val)))
    (hchart_apply : ∀ (D : ↥𝒟) (x : (KD D).space), (chart D x).val = rec (Φ (eTot.symm x.val))) :
    ∀ i : ↥𝒟, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' Set.range fun x : (KD i).space =>
      WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (chart i x).val j))) := by
  classical
  -- The graph of bpS in sum coordinates, from the graph of e0.
  set G0set : Set ((Fin N0 ⊕ Fin n) → ℝ) :=
    (fun z : (Fin N0 ⊕ Fin n) → ℝ => z ∘ finSumFinEquiv.symm) ⁻¹'
      (WithLp.toLp 2 ⁻¹' Set.range fun x : K0.space =>
        WithLp.toLp 2 (Fin.append (fun i => x.val i) (fun j => (e0 x).val j))) with hG0def
  have hG0semi : TauCeti.IsSemialgebraic G0set :=
    (stackLiftProjMap finSumFinEquiv.symm).isSemialgebraic_preimage hgraph0
  have hG0char : ∀ z : (Fin N0 ⊕ Fin n) → ℝ, z ∈ G0set ↔
      ∃ hx : WithLp.toLp 2 (z ∘ Sum.inl) ∈ K0.space,
        z ∘ Sum.inr = bpS ⟨WithLp.toLp 2 (z ∘ Sum.inl), hx⟩ := by
    intro z
    have hΦz : ∀ x : K0.space, z ∘ finSumFinEquiv.symm =
        Fin.append (fun i => x.val i) (fun j => (e0 x).val j) ↔
        (z ∘ Sum.inl) = (fun i => x.val i) ∧ (z ∘ Sum.inr) = (fun j => (e0 x).val j) := by
      intro x
      constructor
      · intro h
        constructor
        · funext i
          have hi := congrFun h (Fin.castAdd n i)
          simp only [Fin.append_left] at hi
          have h2 : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
          simp only [Function.comp_apply] at hi
          rw [h2] at hi
          exact hi
        · funext j
          have hj := congrFun h (Fin.natAdd N0 j)
          simp only [Fin.append_right] at hj
          have h2 : finSumFinEquiv.symm (Fin.natAdd N0 j) = Sum.inr j := finSumFinEquiv_symm_apply_natAdd j
          simp only [Function.comp_apply] at hj
          rw [h2] at hj
          exact hj
      · rintro ⟨h1, h2⟩
        funext k
        refine Fin.addCases ?_ ?_ k
        · intro i
          have h3 : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
          simp only [Function.comp_apply]
          rw [h3]
          simp only [Fin.append_left]
          exact congrFun h1 i
        · intro j
          have h3 : finSumFinEquiv.symm (Fin.natAdd N0 j) = Sum.inr j := finSumFinEquiv_symm_apply_natAdd j
          simp only [Function.comp_apply]
          rw [h3]
          simp only [Fin.append_right]
          exact congrFun h2 j
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := hz
      have hΦ : z ∘ finSumFinEquiv.symm =
          Fin.append (fun i => x.val i) (fun j => (e0 x).val j) :=
        WithLp.toLp_injective 2 hx.symm
      obtain ⟨h1, h2⟩ := (hΦz x).mp hΦ
      have hxK : WithLp.toLp 2 (z ∘ Sum.inl) ∈ K0.space := by
        have h3 : WithLp.toLp 2 (z ∘ Sum.inl) = x.val := by
          rw [h1]
        rw [h3]
        exact x.property
      refine ⟨hxK, ?_⟩
      have h4 : (⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩ : K0.space) = x :=
        Subtype.ext (by
          show WithLp.toLp 2 (z ∘ Sum.inl) = x.val
          rw [h1])
      rw [congrArg bpS h4]
      funext j
      have h5 := congrFun h2 j
      exact h5.trans (congrFun (hbpSdef x) j).symm
    · rintro ⟨hxK, hz2⟩
      refine ⟨⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩, ?_⟩
      have h1 : z ∘ Sum.inl = fun i => (⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩ : K0.space).val i :=
        rfl
      have h2 : z ∘ Sum.inr =
          fun j => (e0 ⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩).val j := by
        funext j
        have h3 := congrFun hz2 j
        exact h3.trans (congrFun (hbpSdef ⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩) j)
      have hΦ : z ∘ finSumFinEquiv.symm =
          Fin.append (fun i => (⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩ : K0.space).val i)
            (fun j => (e0 ⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩).val j) :=
        (hΦz _).mpr ⟨h1, h2⟩
      exact (congrArg (WithLp.toLp 2) hΦ).symm
  -- Graphs of the section functions in sum coordinates.
  have hθgraph : ∀ (B : Set (Fin n → ℝ)) (hB : B ∈ 𝒟) (j : Fin (k B)),
      TauCeti.IsSemialgebraic {z : (Fin n ⊕ Fin 1) → ℝ |
        ∃ hy : z ∘ Sum.inl ∈ B, (z ∘ Sum.inr) 0 = θ B j ⟨z ∘ Sum.inl, hy⟩} := by
    intro B hB j
    have hΨc : TauCeti.IsSemialgebraicMap
        (fun z : (Fin n ⊕ Fin 1) → ℝ => Fin.cons ((z ∘ Sum.inr) 0) (z ∘ Sum.inl)) := by
      have h := (AffineMap.pi (Fin.cases
        (LinearMap.proj (φ := fun _ : Fin n ⊕ Fin 1 => ℝ) (Sum.inr 0)).toAffineMap
        (fun i => (LinearMap.proj (φ := fun _ : Fin n ⊕ Fin 1 => ℝ)
          (Sum.inl i)).toAffineMap))).isSemialgebraicMap
      refine h.congr (fun zw => ?_)
      funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro i
        simp
    have hEq : {z : (Fin n ⊕ Fin 1) → ℝ |
        ∃ hy : z ∘ Sum.inl ∈ B, (z ∘ Sum.inr) 0 = θ B j ⟨z ∘ Sum.inl, hy⟩} =
        (fun z : (Fin n ⊕ Fin 1) → ℝ => Fin.cons ((z ∘ Sum.inr) 0) (z ∘ Sum.inl)) ⁻¹'
          (TauCeti.cylinder B '' TauCeti.sectionSet (θ B) j) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      rw [TauCeti.mem_image_cylinder]
      constructor
      · rintro ⟨hy, hEq0⟩
        refine ⟨by simpa using hy, ?_⟩
        rw [TauCeti.mem_sectionSet]
        simp only [Fin.tail_cons, Fin.cons_zero]
        exact hEq0.symm
      · rintro ⟨hy, hmem⟩
        refine ⟨by simpa using hy, ?_⟩
        have h2 := TauCeti.mem_sectionSet.mp hmem
        simp only [Fin.tail_cons, Fin.cons_zero] at h2
        exact h2.symm
    rw [hEq]
    exact hΨc.isSemialgebraic_preimage
      ((hstack.stack B hB).isSemialgebraic_sectionSet j)
  -- Endpoint graphs over each rectilinear cell.
  have hG1 : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      TauCeti.IsSemialgebraic {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F1C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} := by
    intro C hC
    exact stackLiftEndpointGraph hL0space hcellOf_spec hG0semi hG0char hθgraph hFint
      hσself hFcont hFextMid hFext0 hFextTop hL0fin (sC C hC) (hsC C hC)
      (F1C C hC)
      (fun τ hτ hτs => (hCanonCell C hC τ hτ hτs).choose)
      (fun τ hτ hτs => (hCanonCell C hC τ hτ hτs).choose_spec.choose_spec.2.2.1)
  have hG2 : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      TauCeti.IsSemialgebraic {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F2C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} := by
    intro C hC
    exact stackLiftEndpointGraph hL0space hcellOf_spec hG0semi hG0char hθgraph hFint
      hσself hFcont hFextMid hFext0 hFextTop hL0fin (sC C hC) (hsC C hC)
      (F2C C hC)
      (fun τ hτ hτs => (hCanonCell C hC τ hτ hτs).choose_spec.choose)
      (fun τ hτ hτs => (hCanonCell C hC τ hτ hτs).choose_spec.choose_spec.2.2.2.1)
  -- The chart map in expanded coordinates.
  have heTotSemi : TauCeti.IsSemialgebraicMap
      (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
        WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0))))) := by
    have h := ((WithLp.linearEquiv 2 ℝ (Fin (N0 + 1) → ℝ)).toLinearMap.comp
      (eTot.toLinearMap.comp (LinearMap.prod
        ((WithLp.linearEquiv 2 ℝ (Fin N0 → ℝ)).symm.toLinearMap.comp
          (LinearMap.pi (fun i => LinearMap.proj (φ :=
            fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ) (Sum.inl i))))
        (LinearMap.proj (φ := fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ)
          (Sum.inr (Sum.inl 0)))))).toAffineMap.isSemialgebraicMap
    refine h.congr (fun z => ?_)
    funext r
    simp [WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply]
    rfl
  have hchartSemi : TauCeti.IsSemialgebraicMap
      (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
        u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
          (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl))) := by
    have h := (u.symm.toLinearMap.comp (LinearMap.pi (Fin.cases
      (LinearMap.proj (φ := fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ)
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
      (fun j => LinearMap.proj (φ :=
        fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ)
        (Sum.inr (Sum.inr (Sum.inl j))))))).toAffineMap.isSemialgebraicMap
    refine h.congr (fun z => ?_)
    have hz : (LinearMap.pi (Fin.cons (α := fun _ : Fin (n + 1) =>
        ((Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ) →ₗ[ℝ] ℝ)
        (LinearMap.proj (φ := fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ)
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
        (fun j => LinearMap.proj (φ := fun _ : Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1 => ℝ)
          (Sum.inr (Sum.inr (Sum.inl j)))))) z =
        Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
          (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) := by
      funext k
      cases k using Fin.cases with
      | zero => simp
      | succ j => simp
    exact congrArg u.symm hz
  have hTmapSemi : TauCeti.IsSemialgebraicMap
      (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
        Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0)))))
          (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
            (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))) :=
    heTotSemi.sumElim hchartSemi
  -- The append-to-sum conversion for the target graph.
  have hΦsumSemi : TauCeti.IsSemialgebraicMap
      (fun z : (Fin (N0 + 1) ⊕ Fin (n + 1)) → ℝ => z ∘ finSumFinEquiv.symm) :=
    stackLiftProjMap finSumFinEquiv.symm
  intro i
  have htarget : WithLp.toLp 2 ⁻¹' Set.range (fun x : (KD i).space =>
        WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (chart i x).val j))) =
      (fun z : (Fin (N0 + 1) ⊕ Fin (n + 1)) → ℝ => z ∘ finSumFinEquiv.symm) ''
        Set.range (fun x : (KD i).space =>
          Sum.elim (fun r => x.val r) (fun j => (chart i x).val j)) := by
    have hΦ : ∀ x : (KD i).space,
        (Sum.elim (fun r => x.val r) (fun j => (chart i x).val j)) ∘ finSumFinEquiv.symm =
          Fin.append (fun r => x.val r) (fun j => (chart i x).val j) := by
      intro x
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro r
        simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl,
          Fin.append_left]
      · intro j
        simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
          Fin.append_right]
    ext w
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Sum.elim (fun r => x.val r) (fun j => (chart i x).val j), ⟨x, rfl⟩, ?_⟩
      have h2 : Fin.append (fun r => x.val r) (fun j => (chart i x).val j) = w :=
        WithLp.toLp_injective 2 hx
      show (Sum.elim (fun r => x.val r) (fun j => (chart i x).val j)) ∘
          finSumFinEquiv.symm = w
      rw [hΦ x, h2]
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      exact congrArg (WithLp.toLp 2) (hΦ x).symm
  rw [htarget]
  -- Polynomial forms for the affine cell boundaries, chosen once per cell.
  have haPolyExist : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ∃ p : MvPolynomial (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ,
        ∀ z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ,
          MvPolynomial.eval z p = (aC C hC) (WithLp.toLp 2 (z ∘ Sum.inl)) :=
    fun C hC => stackLiftAffinePoly Sum.inl (aC C hC)
  choose aPolyF haPolyF using haPolyExist
  have hbPolyExist : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam),
      ∃ p : MvPolynomial (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ,
        ∀ z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ,
          MvPolynomial.eval z p = (bC C hC) (WithLp.toLp 2 (z ∘ Sum.inl)) :=
    fun C hC => stackLiftAffinePoly Sum.inl (bC C hC)
  choose bPolyF hbPolyF using hbPolyExist
  have hΦceq : ∀ z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ,
      z ∘ Fin.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))
          (fun j => Sum.inr (Sum.inr (Sum.inl j))) =
        Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
          (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) := by
    intro z
    funext k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp
  set Sdef : (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ)) →
      C ∈ TauCeti.rectilinearCells Sfam → Set (Fin (n + 1) → ℝ) →
      Set ((Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ) := fun C hC E =>
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
      {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
        convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | MvPolynomial.eval z (aPolyF C hC) ≤ z (Sum.inr (Sum.inl 0))} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | z (Sum.inr (Sum.inl 0)) ≤ MvPolynomial.eval z (bPolyF C hC)} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | MvPolynomial.eval z (((bPolyF C hC - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) - (MvPolynomial.X (Sum.inr (Sum.inl 0)) - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0)))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))))) = 0} ∩
    ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
      MvPolynomial.eval z (bPolyF C hC - aPolyF C hC) = 0} ∩
      ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))} ∪
       {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))}))ᶜ ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' G0set ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) ⁻¹'
      {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F1C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))) ⁻¹'
      {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F2C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Fin.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))
        (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' closure E with hSdef
  -- Each piece is semialgebraic.
  have hpiece : ∀ (C : Set (EuclideanSpace ℝ (Fin N0) × ℝ))
      (hC : C ∈ TauCeti.rectilinearCells Sfam) (E : Set (Fin (n + 1) → ℝ))
      (hEmem : E ∈ TauCeti.stackCells i.val (θ i.val)),
      TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0)))))
            (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
              (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))) '' Sdef C hC E) := by
    intro C hC E hEmem
    have hS1 : TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
          {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
            convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))}) :=
      (stackLiftProjMap Sum.inl).isSemialgebraic_preimage
        (stackLiftHullCoords (sC C hC) (hsC C hC)).2
    have hS2 : TauCeti.IsSemialgebraic
        {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
          MvPolynomial.eval z (aPolyF C hC) ≤ z (Sum.inr (Sum.inl 0))} := by
      have h := (TauCeti.isSemialgebraic_eval_pos
        (aPolyF C hC - MvPolynomial.X (Sum.inr (Sum.inl 0)))).compl
      convert h using 1
      ext z
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, map_sub, MvPolynomial.eval_X]
      constructor <;> intro hz <;> linarith [hz]
    have hS3 : TauCeti.IsSemialgebraic
        {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
          z (Sum.inr (Sum.inl 0)) ≤ MvPolynomial.eval z (bPolyF C hC)} := by
      have h := (TauCeti.isSemialgebraic_eval_pos
        (MvPolynomial.X (Sum.inr (Sum.inl 0)) - bPolyF C hC)).compl
      convert h using 1
      ext z
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, map_sub, MvPolynomial.eval_X]
      constructor <;> intro hz <;> linarith [hz]
    have hS4 : TauCeti.IsSemialgebraic
        {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | MvPolynomial.eval z (((bPolyF C hC - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) - (MvPolynomial.X (Sum.inr (Sum.inl 0)) - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0)))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))))) = 0} :=
      TauCeti.isSemialgebraic_eval_eq_zero _
    have hS5 : TauCeti.IsSemialgebraic
        ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
      MvPolynomial.eval z (bPolyF C hC - aPolyF C hC) = 0} ∩
      ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))} ∪
       {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))}))ᶜ := by
      apply TauCeti.IsSemialgebraic.compl
      apply TauCeti.IsSemialgebraic.inter
      · exact TauCeti.isSemialgebraic_eval_eq_zero _
      · apply TauCeti.IsSemialgebraic.union
        · exact TauCeti.isSemialgebraic_eval_pos _
        · exact TauCeti.isSemialgebraic_eval_pos _
    have hS6 : TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          z ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' G0set) :=
      (stackLiftProjMap _).isSemialgebraic_preimage hG0semi
    have hS7 : TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) ⁻¹'
          {z : (Fin N0 ⊕ Fin 1) → ℝ |
            WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
            (z ∘ Sum.inr) 0 = F1C C hC (WithLp.toLp 2 (z ∘ Sum.inl))}) :=
      (stackLiftProjMap _).isSemialgebraic_preimage (hG1 C hC)
    have hS8 : TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))) ⁻¹'
          {z : (Fin N0 ⊕ Fin 1) → ℝ |
            WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
            (z ∘ Sum.inr) 0 = F2C C hC (WithLp.toLp 2 (z ∘ Sum.inl))}) :=
      (stackLiftProjMap _).isSemialgebraic_preimage (hG2 C hC)
    have hS9 : TauCeti.IsSemialgebraic
        ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          z ∘ Fin.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))
            (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' closure E) :=
      (stackLiftProjMap _).isSemialgebraic_preimage
        (((hstack.stack i.val i.property).isSemialgebraic hEmem).closure)
    refine hTmapSemi.isSemialgebraic_image ?_
    show TauCeti.IsSemialgebraic
      ((fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ => z ∘ Sum.inl) ⁻¹'
      {x : Fin N0 → ℝ | WithLp.toLp 2 x ∈
        convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | MvPolynomial.eval z (aPolyF C hC) ≤ z (Sum.inr (Sum.inl 0))} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | z (Sum.inr (Sum.inl 0)) ≤ MvPolynomial.eval z (bPolyF C hC)} ∩
    {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ | MvPolynomial.eval z (((bPolyF C hC - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) - (MvPolynomial.X (Sum.inr (Sum.inl 0)) - aPolyF C hC) * (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0)))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))))) = 0} ∩
    ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
      MvPolynomial.eval z (bPolyF C hC - aPolyF C hC) = 0} ∩
      ({z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))} ∪
       {z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ |
        0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) - MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))}))ᶜ ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' G0set ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))) ⁻¹'
      {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F1C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Sum.elim Sum.inl (fun t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))))) ⁻¹'
      {z : (Fin N0 ⊕ Fin 1) → ℝ |
        WithLp.toLp 2 (z ∘ Sum.inl) ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) ∧
        (z ∘ Sum.inr) 0 = F2C C hC (WithLp.toLp 2 (z ∘ Sum.inl))} ∩
    (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
      z ∘ Fin.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))
        (fun j => Sum.inr (Sum.inr (Sum.inl j)))) ⁻¹' closure E)
    exact (((((((hS1.inter hS2).inter hS3).inter hS4).inter hS5).inter hS6).inter hS7).inter hS8).inter hS9
  -- The graph is the union of the pieces.
  have hℰfin : {E : Set (Fin (n + 1) → ℝ) | E ∈ TauCeti.stackCells i.val (θ i.val) ∧
      E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)}.Finite :=
    (TauCeti.finite_stackCells _ _).subset (fun E hE => hE.1)
  have hUnion : Set.range (fun x : (KD i).space =>
        Sum.elim (fun r => x.val r) (fun j => (chart i x).val j)) =
      ⋃ (C : {C : Set (EuclideanSpace ℝ (Fin N0) × ℝ) // C ∈ TauCeti.rectilinearCells Sfam})
        (E : Set (Fin (n + 1) → ℝ))
        (_ : E ∈ {E : Set (Fin (n + 1) → ℝ) | E ∈ TauCeti.stackCells i.val (θ i.val) ∧
          E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)}),
        (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0)))))
            (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
              (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))) '' Sdef C.val C.property E := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      have hpDom : eTot.symm x.val ∈ Dom i := by
        have hx2 : x.val ∈ eTot '' Dom i := by
          rw [← hKDspace i]
          exact x.property
        obtain ⟨p', hp', hpp'⟩ := hx2
        have hpp : p' = eTot.symm x.val := by
          rw [← hpp']
          exact (LinearEquiv.symm_apply_apply eTot p').symm
        rwa [hpp] at hp'
      set p : EuclideanSpace ℝ (Fin N0) × ℝ := eTot.symm x.val with hpdef
      have hpL : p ∈ L.space := ((hDomiff i p).mp hpDom).1
      obtain ⟨C, hC, hpC⟩ := Set.mem_sUnion.mp (hLspace ▸ hpL)
      have hp1 : (Φ p).1 = p.1 := hΦfst p (hBoxOfL p hpL).1 (hBoxOfL p hpL).2
      have hrecmem : Fin.cons (Φ p).2 (bpE p.1) ∈
          closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩ ⋃₀ TauCeti.stackCells i.val (θ i.val)) := by
        have h1 : rec (Φ p) ∈ closure (A ∩ (fun x => u (WithLp.ofLp x)) ⁻¹'
            ⋃₀ TauCeti.stackCells i.val (θ i.val)) := ((hDomiff i p).mp hpDom).2
        have h2 := (hmemClosurePiece i (Φ p)).mp h1
        rwa [hp1] at h2
      obtain ⟨E, hE, hEsub, hconsE⟩ := (hWUdecomp i _).mp hrecmem
      have hp1hull : p.1 ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) := by
        have hcc := hpC
        rw [hCeqC C hC] at hcc
        exact (TauCeti.mem_closedRegionBetween.mp hcc).1
      have hpband : (aC C hC) p.1 ≤ p.2 ∧ p.2 ≤ (bC C hC) p.1 := by
        have hcc := hpC
        rw [hCeqC C hC] at hcc
        exact (TauCeti.mem_closedRegionBetween.mp hcc).2
      have hpK0 : p.1 ∈ K0.space := by
        have h1 := L0.convexHull_subset_space (hsC C hC) hp1hull
        rwa [hL0space] at h1
      refine Set.mem_iUnion.mpr ⟨⟨C, hC⟩, ?_⟩
      refine Set.mem_iUnion.mpr ⟨E, ?_⟩
      refine Set.mem_iUnion.mpr ⟨⟨hE, hEsub⟩, ?_⟩
      refine ⟨Sum.elim (WithLp.ofLp p.1)
        (Sum.elim (fun _ => p.2)
          (Sum.elim (bpE p.1)
            (Sum.elim (fun _ => (Φ p).2)
              (Sum.elim (fun _ => F1C C hC p.1) (fun _ => F2C C hC p.1))))), ?_, ?_⟩
      · simp only [hSdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · show WithLp.toLp 2 (WithLp.ofLp p.1) ∈
            convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))
          rw [WithLp.toLp_ofLp]
          exact hp1hull
        · simp only [haPolyF, Function.comp_apply, Sum.elim_comp_inl, WithLp.toLp_ofLp]
          exact hpband.1
        · simp only [hbPolyF, Function.comp_apply, Sum.elim_comp_inl, WithLp.toLp_ofLp]
          exact hpband.2
        · simp only [map_sub, map_mul, MvPolynomial.eval_X, haPolyF, hbPolyF,
            Function.comp_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
            Sum.elim_inr, WithLp.toLp_ofLp]
          by_cases hab : (aC C hC) p.1 = (bC C hC) p.1
          · have hs1 : (Φ p).2 = F1C C hC p.1 := by
              rw [hΦcell C hC p hpC]
              exact vertInterp_snd_of_eq _ _ _ _ _ hab
            have ht : p.2 = (aC C hC) p.1 := le_antisymm (hab ▸ hpband.2) hpband.1
            rw [hs1, ht]
            simp
          · have hsformula : (Φ p).2 = F1C C hC p.1 +
                (p.2 - (aC C hC) p.1) / ((bC C hC) p.1 - (aC C hC) p.1) *
                  (F2C C hC p.1 - F1C C hC p.1) := by
              rw [hΦcell C hC p hpC]
              exact vertInterp_snd_of_ne _ _ _ _ _ hab
            have hne : ((bC C hC) p.1 - (aC C hC) p.1) ≠ 0 :=
              sub_ne_zero.mpr (fun h => hab h.symm)
            rw [hsformula]
            field_simp
            ring
        · intro hcon
          obtain ⟨hba, hne⟩ := hcon
          have hab : (aC C hC) p.1 = (bC C hC) p.1 := by
            simp only [Set.mem_setOf_eq, map_sub, haPolyF, hbPolyF, Function.comp_apply,
              Sum.elim_comp_inl, WithLp.toLp_ofLp] at hba
            linarith [hba]
          have hs1 : (Φ p).2 = F1C C hC p.1 := by
            rw [hΦcell C hC p hpC]
            exact vertInterp_snd_of_eq _ _ _ _ _ hab
          simp only [Set.mem_setOf_eq, Set.mem_union, map_sub, MvPolynomial.eval_X,
            Function.comp_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
            Sum.elim_inr] at hne
          rw [hs1] at hne
          simp at hne
        · refine (hG0char _).mpr ⟨?_, ?_⟩
          · show WithLp.toLp 2 (WithLp.ofLp p.1) ∈ K0.space
            rw [WithLp.toLp_ofLp]
            exact hpK0
          · show bpE p.1 = bpS ⟨WithLp.toLp 2 (WithLp.ofLp p.1), _⟩
            exact hbpE p.1 _
        · refine ⟨?_, ?_⟩
          · show WithLp.toLp 2 (WithLp.ofLp p.1) ∈
              convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))
            rw [WithLp.toLp_ofLp]
            exact hp1hull
          · rfl
        · refine ⟨?_, ?_⟩
          · show WithLp.toLp 2 (WithLp.ofLp p.1) ∈
              convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0)))
            rw [WithLp.toLp_ofLp]
            exact hp1hull
          · rfl
        · rw [hΦceq]
          exact hconsE
      · have hcomp1 : WithLp.ofLp (eTot (WithLp.toLp 2
            (WithLp.ofLp p.1), p.2)) = fun r => x.val r := by
          have h2 : eTot (p.1, p.2) = x.val := LinearEquiv.apply_symm_apply eTot x.val
          rw [WithLp.toLp_ofLp, h2]
        have hcomp2 : u.symm (Fin.cons (Φ p).2 (bpE p.1)) =
            fun j => (chart i x).val j := by
          have h1 : u (WithLp.ofLp (rec (Φ p))) = Fin.cons (Φ p).2 (bpE p.1) := by
            rw [hrecU, hp1]
          have h2 : WithLp.ofLp (rec (Φ p)) = u.symm (Fin.cons (Φ p).2 (bpE p.1)) := by
            rw [← h1]
            exact (LinearEquiv.symm_apply_apply u _).symm
          have h3 : (chart i x).val = rec (Φ p) := by
            rw [hchart_apply]
          show u.symm (Fin.cons (Φ p).2 (bpE p.1)) = _
          rw [← h2, ← h3]
        show Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (WithLp.ofLp p.1), p.2)))
            (u.symm (Fin.cons (Φ p).2 (bpE p.1))) = _
        rw [hcomp1, hcomp2]
    · intro hw
      rw [Set.mem_iUnion] at hw
      obtain ⟨⟨C, hC⟩, hw⟩ := hw
      rw [Set.mem_iUnion] at hw
      obtain ⟨E, hw⟩ := hw
      rw [Set.mem_iUnion] at hw
      obtain ⟨hEℰ, hw⟩ := hw
      obtain ⟨z, hzS, hzEq⟩ := hw
      subst hzEq
      obtain ⟨hE, hEsub⟩ := hEℰ
      simp only [hSdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq] at hzS
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hzS
      set p : EuclideanSpace ℝ (Fin N0) × ℝ :=
        (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0))) with hpdef
      have hp1hull : p.1 ∈ convexHull ℝ ((sC C hC) : Set (EuclideanSpace ℝ (Fin N0))) := h1
      have hpband1 : (aC C hC) p.1 ≤ p.2 := by
        rw [haPolyF] at h2
        exact h2
      have hpband2 : p.2 ≤ (bC C hC) p.1 := by
        rw [hbPolyF] at h3
        exact h3
      have hpC : p ∈ C := by
        rw [hCeqC C hC]
        exact TauCeti.mem_closedRegionBetween.mpr ⟨hp1hull, hpband1, hpband2⟩
      have hpL : p ∈ L.space := hLspace.symm ▸ Set.subset_sUnion_of_mem hC hpC
      have hpK0 : p.1 ∈ K0.space := by
        have h1' := L0.convexHull_subset_space (hsC C hC) hp1hull
        rwa [hL0space] at h1'
      have hy_eq : (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) = bpE p.1 := by
        obtain ⟨hxK, hbpEeq⟩ := (hG0char _).mp h6
        have h3 : bpS ⟨WithLp.toLp 2 (z ∘ Sum.inl), hxK⟩ = bpE p.1 := (hbpE p.1 hpK0).symm
        exact hbpEeq.trans h3
      have hs1eq : z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) =
          F1C C hC p.1 := h7.2
      have hs2eq : z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))) =
          F2C C hC p.1 := h8.2
      have h4' : ((bC C hC) p.1 - (aC C hC) p.1) *
            (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) -
              z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) -
          (z (Sum.inr (Sum.inl 0)) - (aC C hC) p.1) *
            (z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))) -
              z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))) = 0 := by
        have h4'' := h4
        simp only [map_sub, map_mul, MvPolynomial.eval_X, haPolyF, hbPolyF] at h4''
        exact h4''
      rw [hs1eq, hs2eq] at h4'
      have hseq : z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) = (Φ p).2 := by
        by_cases hab : (aC C hC) p.1 = (bC C hC) p.1
        · have hs1 : z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) = F1C C hC p.1 := by
            by_contra hne
            apply h5
            refine ⟨?_, ?_⟩
            · simp only [map_sub, MvPolynomial.eval_X, haPolyF, hbPolyF]
              show (bC C hC) p.1 - (aC C hC) p.1 = 0
              rw [← hab]
              exact sub_self _
            · have hne2 : z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) -
                  z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))) ≠ 0 := by
                rw [hs1eq]
                exact sub_ne_zero.mpr hne
              simp only [Set.mem_setOf_eq, Set.mem_union, map_sub, MvPolynomial.eval_X]
              rcases lt_or_gt_of_ne hne2 with hlt | hgt
              · exact Or.inr (by linarith [hlt])
              · exact Or.inl (by linarith [hgt])
          rw [hs1, hΦcell C hC p hpC]
          exact (vertInterp_snd_of_eq _ _ _ _ _ hab).symm
        · have hsformula : (Φ p).2 = F1C C hC p.1 +
              (p.2 - (aC C hC) p.1) / ((bC C hC) p.1 - (aC C hC) p.1) *
                (F2C C hC p.1 - F1C C hC p.1) := by
            rw [hΦcell C hC p hpC]
            exact vertInterp_snd_of_ne _ _ _ _ _ hab
          have hne : ((bC C hC) p.1 - (aC C hC) p.1) ≠ 0 :=
            sub_ne_zero.mpr (fun h => hab h.symm)
          have key : z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - F1C C hC p.1 =
              (p.2 - (aC C hC) p.1) * (F2C C hC p.1 - F1C C hC p.1) /
                ((bC C hC) p.1 - (aC C hC) p.1) := by
            rw [eq_div_iff hne]
            linear_combination h4'
          rw [hsformula]
          linear_combination key
      have hconsE : Fin.cons (Φ p).2 (bpE p.1) ∈ closure E := by
        have h9' : Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
            (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) ∈ closure E := by
          rw [← hΦceq z]
          exact h9
        rw [← hseq, ← hy_eq]
        exact h9'
      have hpDom : p ∈ Dom i := by
        refine (hDomiff i p).mpr ⟨hpL, ?_⟩
        have h1 : Fin.cons (Φ p).2 (bpE (Φ p).1) ∈
            closure ((u '' (WithLp.toLp 2 ⁻¹' A)) ∩
              ⋃₀ TauCeti.stackCells i.val (θ i.val)) := by
          rw [hΦfst p (hBoxOfL p hpL).1 (hBoxOfL p hpL).2]
          exact closure_mono (Set.subset_inter hEsub (Set.subset_sUnion_of_mem hE)) hconsE
        exact (hmemClosurePiece i (Φ p)).mpr h1
      refine ⟨⟨eTot p, by rw [hKDspace i]; exact ⟨p, hpDom, rfl⟩⟩, ?_⟩
      have hcomp1 : WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl),
          z (Sum.inr (Sum.inl 0)))) =
          (fun r => (eTot p) r) := rfl
      have hcomp2 : u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
          (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)) =
          (fun j => (chart i ⟨eTot p, by rw [hKDspace i]; exact ⟨p, hpDom, rfl⟩⟩).val j) := by
        rw [hseq, hy_eq]
        have h1 : u (WithLp.ofLp (rec (Φ p))) = Fin.cons (Φ p).2 (bpE p.1) := by
          rw [hrecU, hΦfst p (hBoxOfL p hpL).1 (hBoxOfL p hpL).2]
        have h2 : WithLp.ofLp (rec (Φ p)) = u.symm (Fin.cons (Φ p).2 (bpE p.1)) := by
          rw [← h1]
          exact (LinearEquiv.symm_apply_apply u _).symm
        have h3 : (chart i ⟨eTot p, by rw [hKDspace i]; exact ⟨p, hpDom, rfl⟩⟩).val =
            rec (Φ p) := by
          rw [hchart_apply]
          congr 2
          exact LinearEquiv.symm_apply_apply eTot p
        rw [← h2, ← h3]
      show Sum.elim (fun r => (⟨eTot p, by rw [hKDspace i]; exact ⟨p, hpDom, rfl⟩⟩ :
            (KD i).space).val r)
          (fun j => (chart i ⟨eTot p, by rw [hKDspace i]; exact ⟨p, hpDom, rfl⟩⟩).val j) =
        Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl),
          z (Sum.inr (Sum.inl 0)))))
          (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
            (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))
      rw [hcomp1, hcomp2]
  have hUnionSemi : TauCeti.IsSemialgebraic
      (⋃ (C : {C : Set (EuclideanSpace ℝ (Fin N0) × ℝ) // C ∈ TauCeti.rectilinearCells Sfam})
        (E : Set (Fin (n + 1) → ℝ))
        (_ : E ∈ {E : Set (Fin (n + 1) → ℝ) | E ∈ TauCeti.stackCells i.val (θ i.val) ∧
          E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)}),
        (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0)))))
            (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
              (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))) '' Sdef C.val C.property E) := by
    haveI : Fintype ↥(TauCeti.rectilinearCells Sfam) := hRectFin.fintype
    refine TauCeti.IsSemialgebraic.iUnion (σ := Fin (N0 + 1) ⊕ Fin (n + 1))
      (R := ℝ) (ι := {C : Set (EuclideanSpace ℝ (Fin N0) × ℝ) //
        C ∈ TauCeti.rectilinearCells Sfam})
      (s := fun C => ⋃ E ∈ {E : Set (Fin (n + 1) → ℝ) |
          E ∈ TauCeti.stackCells i.val (θ i.val) ∧ E ⊆ u '' (WithLp.toLp 2 ⁻¹' A)},
        (fun z : (Fin N0 ⊕ Fin 1 ⊕ Fin n ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) → ℝ =>
          Sum.elim (WithLp.ofLp (eTot (WithLp.toLp 2 (z ∘ Sum.inl), z (Sum.inr (Sum.inl 0)))))
            (u.symm (Fin.cons (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))
              (z ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl)))) '' Sdef C.val C.property E) (fun C => ?_)
    refine TauCeti.IsSemialgebraic.biUnion (σ := Fin (N0 + 1) ⊕ Fin (n + 1))
      (R := ℝ) hℰfin (fun E hE => ?_)
    exact hpiece C.val C.property E hE.1
  rw [hUnion]
  exact hΦsumSemi.isSemialgebraic_image hUnionSemi

end HodgeAtoms
