module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.generic_support_function
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective.cut_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering.api
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# A circuit ordering of a projective prism cobordism with projective cuts

For a projective simplicial cobordism whose support lies below height `0`, contains the zero
section, and has convex lower boundary height, the circuits can be ordered (by slope, after
making the slopes distinct) so that besides all properties of `cobordism_ordering`, every cut
subdivision is projective (AKMW, arXiv:math/9904135, 2.7.1 and the GIT chambers of 2.5).
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- A linear functional nonnegative on a cone and vanishing at a point of the cone lying in no
proper face vanishes on the whole cone. -/
theorem eq_zero_of_mem_relint {V : Type*} [AddCommGroup V] [Module ℝ V]
    {γ : PointedCone ℝ V} (f : V →ₗ[ℝ] ℝ) (hf : ∀ x ∈ γ, 0 ≤ f x) {p : V} (hp : p ∈ γ)
    (hrel : ∀ τ : PointedCone ℝ V, τ.IsFaceOf γ → τ ≠ γ → p ∉ τ) (hfp : f p = 0) :
    ∀ x ∈ γ, f x = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx, hfx⟩ := hcon
  have hface := PointedCone.isFaceOf_inf_ker (C := γ) (φ := f) hf
  refine hrel _ hface ?_ ⟨hp, PointedCone.mem_ofSubmodule_iff.2 (LinearMap.mem_ker.2 hfp)⟩
  intro heq
  have hx' : x ∈ γ ⊓ PointedCone.ofSubmodule (LinearMap.ker f) := by rw [heq]; exact hx
  exact hfx (LinearMap.mem_ker.1 (PointedCone.mem_ofSubmodule_iff.1 hx'.2))

/-- The circuits of a projective simplicial prism cobordism can be ordered as in
`cobordism_ordering` with a monotone list of slopes `s` such that two circuits with equal slope
never occur over a common cell, and the cut subdivision `Γ k` is projective whenever every slope
before `k` is smaller than every slope from `k` on. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_projective"]
theorem cobordism_ordering_projective (hB : B.IsProjective)
    (hb0 : ∀ c, ∀ p ∈ (B.fan c).support, p.2 ≤ 0)
    (hbtop : ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v → (v, 0) ∈ (B.fan c).support)
    (hbot : ∀ c, ∀ γ ∈ fanBoundaryCones (B.fan c) (0, -1),
      ∃ ℓ : (K.rays c → ℝ) →ₗ[ℝ] ℝ, (∀ n : K.rays c → ℤ, ∃ z : ℤ, ℓ (K.cellLattice c n) = z) ∧
        (∀ p ∈ (B.fan c).support, ℓ p.1 ≤ p.2) ∧ ∀ p ∈ γ, ℓ p.1 = p.2) :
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
      (B.IsPiNonsingular → ∀ i c, ((Γ i).fan c).IsRegular) ∧
      ∃ s : Fin m → ℝ, Monotone s ∧
        (∀ i j : Fin m, i ≠ j → s i = s j → ∀ c,
          ¬ ((∃ τ, IsOrderingCircuitCopy B (σ i) c τ) ∧ ∃ τ, IsOrderingCircuitCopy B (σ j) c τ)) ∧
        ∀ k : Fin (m + 1), (∀ i j : Fin m, i.val < k.val → k.val ≤ j.val → s i < s j) →
          (Γ k).IsProjective := by
  obtain ⟨ψ, M, hψ, hM, hgen⟩ := exists_supportFunction_slope_injective hB
  obtain ⟨m, σ, s, hmono, hslope, hcov, hdisj, hord, hstar_conv⟩ :=
    cobordism_ordering_enum_of ψ hψ M (fun c γ hγ => (hM c γ hγ).2)
  have hmem : ∀ i : Fin m, (σ i).2.1 ∈ (B.fan (σ i).1).cones := fun i =>
    (isCircuit_iff.1 (σ i).2.2).1.1
  have hself : ∀ i : Fin m, IsOrderingCircuitCopy B (σ i) (σ i).1 (σ i).2.1 := fun i =>
    isOrderingCircuitCopy_iff.2 ⟨(σ i).2.2, hmem i, hmem i, rfl⟩
  have hsep : ∀ i j : Fin m, i ≠ j → s i = s j → ∀ c,
      ¬ ((∃ τ, IsOrderingCircuitCopy B (σ i) c τ) ∧ ∃ τ, IsOrderingCircuitCopy B (σ j) c τ) := by
    rintro i j hne hij c ⟨⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩
    have hi := hslope i _ _ _ (hself i) (hmem i) le_rfl
    have hj := hslope j _ _ _ (hself j) (hmem j) le_rfl
    obtain ⟨_, hτ₁, _, he₁⟩ := isOrderingCircuitCopy_iff.1 h₁
    obtain ⟨_, hτ₂, _, he₂⟩ := isOrderingCircuitCopy_iff.1 h₂
    rcases hgen _ _ _ _ (hmem i) (hmem j) (σ i).2.2 (σ j).2.2 (hi.trans (hij.trans hj.symm))
      with hg | hg
    · exact hdisj i j hne _ _ (hself i)
        (isOrderingCircuitCopy_iff.2 ⟨(σ i).2.2, hmem i, hmem j, hg⟩)
    · exact hg c τ₁ τ₂ hτ₁ hτ₂ he₁ he₂
  obtain ⟨Γ, h0, hlast, hcut, hlow, hup, hstep, hreg⟩ :=
    cobordism_ordering_of_enum hB σ hcov hdisj hord hstar_conv
  obtain ⟨g, hgraph, hside, hgsupp, hgface⟩ := orderingCut_heights hB σ hcov hord
  -- Upper boundary cones lie at height `0`.
  have htop : ∀ c, ∀ γ ∈ fanBoundaryCones (B.fan c) (0, 1), ∀ p ∈ γ, p.2 = 0 := by
    intro c γ hγ
    obtain ⟨hγmem, p, hp, hrel, hev⟩ := mem_fanBoundaryCones.1 hγ
    have hpsupp : p ∈ (B.fan c).support := (B.fan c).subset_support hγmem hp
    have hp0 : p.2 = 0 := by
      by_contra hne
      have hlt : p.2 < 0 := lt_of_le_of_ne (hb0 c p hpsupp) hne
      have hv : 0 ≤ p.1 := by
        have h1 : p.1 ∈ Prod.fst '' (B.fan c).support := ⟨p, hpsupp, rfl⟩
        rw [B.image_support c] at h1
        exact (PointedCone.mem_positive _ _).1 h1
      obtain ⟨a, b, hab, hfib⟩ := B.fiber_segment c p.1 hv
      have hpa : p.2 ∈ Set.Icc a b := by
        rw [← hfib]
        show (p.1, p.2) ∈ (B.fan c).support
        exact hpsupp
      have h0b : (0 : ℝ) ∈ Set.Icc a b := by rw [← hfib]; exact hbtop c p.1 hv
      have hev' : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          p + ε • ((0 : K.rays c → ℝ), (1 : ℝ)) ∈ (B.fan c).support := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < -p.2 by linarith)] with ε hε
        have hmem : p.2 + ε ∈ Set.Icc a b := ⟨by linarith [hpa.1, hε.1], by linarith [hε.2, h0b.2]⟩
        rw [← hfib] at hmem
        have heq : p + ε • ((0 : K.rays c → ℝ), (1 : ℝ)) = (p.1, p.2 + ε) := by
          ext <;> simp
        rw [heq]
        exact hmem
      obtain ⟨ε, h1, h2⟩ := (hev.and hev').exists
      exact h1 h2
    intro q hq
    have h := eq_zero_of_mem_relint (-(LinearMap.snd ℝ (K.rays c → ℝ) ℝ))
      (fun x hx => by
        simp only [LinearMap.neg_apply, LinearMap.snd_apply, neg_nonneg]
        exact hb0 c x ((B.fan c).subset_support hγmem hx))
      hp hrel (by simp [hp0]) q hq
    simpa using h
  exact ⟨m, σ, Γ, hcov, hdisj, h0, hlast, hcut, hlow, hup, hstep, hreg, s, hmono, hsep,
    orderingCut_isProjective_of_slope ψ M hψ hM hb0 σ s hslope Γ hcut g hgraph hside hgsupp
      hgface hbot htop⟩

end ConeComplex.Cobordism

end HodgeAtoms
