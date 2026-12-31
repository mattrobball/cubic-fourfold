module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_power
import TauCeti.Algebra.BigOperators.Group.List
public import Mathlib.Algebra.Module.End

public section
namespace HodgeAtoms

/-- Transfer a corrected cycle down the matching cover and expand the retained
markings. The sole Whitney equality compares the two sides of the virtual
bundle identity after adding the same stabilizing bundle on each side.
At a free slot the target and smoothing factors are both the identity. -/
theorem bigJFixed_matching_caps {K M N L : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [AddCommMonoid L] {n : ℕ}
    (push : M →+ N) (test : N →+ L) (x : N) (y z : M)
    (g₀ g₁ a₀ a₁ b : Module.End K M)
    (hx : ∀ w, x = push w ↔ push (g₀ w) = push (g₁ y)) (hz : a₀ z = a₁ y)
    (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ) (ψ : Fin (n+1) → Module.End K M)
    (E : Fin n → Module.End K M) (u d : Fin n → (Module.End K M)ˣ) (m : Fin n → ℕ)
    (hf : ∀ i ∈ free, E i = 1 ∧ d i = 1)
    (hn : ∀ i ∉ free, ψ i.castSucc ^ m i = 0)
    (he : ∀ i ∉ free, ∀ a, Commute (E i) (ψ a))
    (hu : ∀ i ∉ free, ∀ a, Commute (u i : Module.End K M) (ψ a))
    (hd : ∀ i ∉ free, (d i : Module.End K M) = -ψ i.castSucc - (u i : Module.End K M))
    (hψ : ∀ i a, Commute (ψ i) (ψ a))
    (hde : ∀ i l, Commute (d i : Module.End K M) (E l))
    (hdd : ∀ i l, Commute (d i : Module.End K M) (d l : Module.End K M)) :
    let A := (List.ofFn E).prod
    let D := (List.ofFn fun i => (d i : Module.End K M)).prod
    let F := (List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k i else 1).prod
    let out := ψ (Fin.last n) ^ j
    Function.Injective ⇑(b * a₀ * D) →
    Commute D g₀ → Commute a₀ (g₀ * A) →
    b * a₀ * D * g₁ = b * g₀ * A * a₁ →
    ∀ cap : N →+ N, (∀ w, cap (push w) = push ((F * out) w)) →
    test (cap x) =
      ∑ᶠ t : Fin n → ℕ, test (push (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * E i *
            (↑(u i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) z)) := by
  intro A D F out hi hg ha hw cap hcap
  let B (i : Fin n) := E i * (↑((d i)⁻¹) : Module.End K M)
  let W := (List.ofFn B).prod
  have splitProd (v w : Fin n → Module.End K M) (h : ∀ i l, Commute (w i) (v l)) :
      (List.ofFn fun i => v i * w i).prod = (List.ofFn v).prod * (List.ofFn w).prod := by
    simp only [List.ofFn_eq_map]
    exact List.prod_map_mul_of_pairwise_commute (List.pairwise_of_forall h)
  have cancel : D * W = A := by
    dsimp only [D, W, A]
    rw [← splitProd _ _ (fun i l =>
      ((hde l i).mul_right (hdd l i).units_inv_right).symm)]
    congr 2
    funext i
    rw [← mul_assoc, (hde i i).eq, mul_assoc, Units.mul_inv, mul_one]
  have hcorr : x = push (W z) := by
    apply (hx _).mpr
    apply congrArg push
    apply hi
    change (b * a₀ * D * (g₀ * W)) z = (b * a₀ * D * g₁) y
    rw [hw, mul_assoc (b * a₀) D, ← mul_assoc D, hg.eq, mul_assoc g₀ D,
      cancel, mul_assoc b a₀, ha.eq, ← mul_assoc b (g₀ * A) a₀]
    change (b * (g₀ * A)) (a₀ z) = (b * g₀ * A) (a₁ y)
    rw [hz, mul_assoc b g₀]
  have commute (i : Fin n) (a : Fin (n+1)) : Commute (B i) (ψ a) := by
    by_cases h : i ∈ free
    · simp [B, (hf i h).1, (hf i h).2, Commute.one_left]
    · exact (he i h a).mul_left (Commute.units_inv_left (by
        rw [hd i h]
        exact (hψ _ _).neg_left.sub_left (hu i h a)))
  have hprod : (List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k i else B i).prod =
      F * W := by
    dsimp only [F, W]
    rw [← splitProd _ _ (fun i l => by
      split
      · exact (commute i _).pow_right _
      · exact Commute.one_right _)]
    congr 2
    funext i
    by_cases h : i ∈ free
    · simp [h, B, (hf i h).1, (hf i h).2]
    · simp [h]
  have hout : Commute W out := by
    apply Commute.list_prod_left
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact (commute i _).pow_right _
  let P : Module.End K M →+ L := {
    toFun := fun v => test (push (v z))
    map_add' := by intros; simp
    map_zero' := by simp }
  rw [hcorr, hcap]
  refine Eq.trans ?_ (bigJFixed_matching_power free k j ψ E u d m hn he hu hd P)
  rw [hprod, mul_assoc F, hout.eq, ← mul_assoc]
  rfl

end HodgeAtoms
