module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# A rational cone is determined by its dual semigroup

If every integral character that is nonnegative on a rational cone `τ` is nonnegative on a rational
cone `σ`, then `σ` lies in `τ`. In particular a lattice vector on which all these characters are
nonnegative lies in `τ`.
-/

public section

namespace HodgeAtoms

/-- Lattice-rational cone duality: if every integral character nonnegative on `τ` is nonnegative on
`σ`, then `σ ≤ τ`. -/
theorem cone_le_of_dualSemigroup_le {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i)
    {σ τ : PointedCone ℝ V}
    (hσ : TauCeti.Toric.IsLatticeRational i σ) (hτ : TauCeti.Toric.IsLatticeRational i τ)
    (hdual : TauCeti.Toric.dualSemigroup hi τ ≤ TauCeti.Toric.dualSemigroup hi σ) :
    σ ≤ τ := by
  classical
  have := hi.free
  obtain ⟨s, rfl⟩ := TauCeti.Toric.isLatticeRational_iff.1 hσ
  obtain ⟨t, rfl⟩ := TauCeti.Toric.isLatticeRational_iff.1 hτ
  rw [PointedCone.hull, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  by_contra hnot
  let f : Option t → N := fun j => j.elim (-a) Subtype.val
  obtain ⟨x, m, hsum, hm, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos f
  simp only [Fintype.sum_option, f, Option.elim_none, Option.elim_some, smul_neg] at hsum
  have hmt : m ∈ TauCeti.Toric.dualSemigroup hi (PointedCone.hull ℝ (i '' (t : Set N))) := by
    rw [TauCeti.Toric.mem_dualSemigroup_hull_image]
    intro b hb
    exact hm (some ⟨b, hb⟩)
  have hms : m ∈ TauCeti.Toric.dualSemigroup hi (PointedCone.hull ℝ (i '' (s : Set N))) :=
    hdual hmt
  have hma_nonneg : 0 ≤ m a :=
    (TauCeti.Toric.mem_dualSemigroup_hull_image hi (s : Set N) m).1 hms a ha
  have hma_nonpos : m a ≤ 0 := by
    have h0 := hm none
    simp only [f, Option.elim_none, map_neg, neg_nonneg] at h0
    exact h0
  have hma0 : m a = 0 := le_antisymm hma_nonpos hma_nonneg
  have hx0_pos : 0 < x none := by
    have hp := hpos none
    simp only [f, Option.elim_none, map_neg, hma0, neg_zero, add_zero] at hp
    exact_mod_cast hp
  have heq : (x none : ℝ) • i a = ∑ b : t, (x (some b) : ℝ) • i b.val := by
    have h1 : x none • a = ∑ b : t, x (some b) • b.val := neg_add_eq_zero.mp hsum
    have h3 := congrArg i h1
    simp only [map_nsmul, map_sum] at h3
    simpa only [Nat.cast_smul_eq_nsmul] using h3
  have hsum_mem : ∑ b : t, (x (some b) : ℝ) • i b.val ∈ PointedCone.hull ℝ (i '' (t : Set N)) :=
    Submodule.sum_mem _ fun b _ =>
      PointedCone.smul_mem _ (Nat.cast_nonneg _) (PointedCone.subset_hull ⟨b.val, b.2, rfl⟩)
  rw [← heq] at hsum_mem
  exact hnot ((PointedCone.smul_mem_iff _ (Nat.cast_pos.mpr hx0_pos)).mp hsum_mem)

/-- A lattice vector on which every character of the dual semigroup of a rational cone is
nonnegative lies in the cone. -/
theorem mem_cone_of_forall_dualSemigroup_nonneg {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : TauCeti.Toric.IsIntegralLattice i) {τ : PointedCone ℝ V}
    (hτ : TauCeti.Toric.IsLatticeRational i τ) {n : N}
    (h : ∀ m ∈ TauCeti.Toric.dualSemigroup hi τ, 0 ≤ m n) : i n ∈ τ := by
  have hσ : TauCeti.Toric.IsLatticeRational i (PointedCone.hull ℝ (i '' (({n} : Finset N) : Set N))) :=
    TauCeti.Toric.isLatticeRational_iff.2 ⟨{n}, rfl⟩
  refine cone_le_of_dualSemigroup_le hi hσ hτ (fun m hm => ?_)
    (PointedCone.subset_hull ⟨n, by simp, rfl⟩)
  rw [TauCeti.Toric.mem_dualSemigroup_hull_image]
  intro a ha
  rw [Finset.mem_coe, Finset.mem_singleton] at ha
  exact ha ▸ h m hm

end HodgeAtoms
