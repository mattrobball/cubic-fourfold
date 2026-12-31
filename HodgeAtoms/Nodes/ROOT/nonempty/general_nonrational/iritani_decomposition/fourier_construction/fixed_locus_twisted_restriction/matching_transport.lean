module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_sum

public section
namespace HodgeAtoms

/-- Transfer the ordered marked expansion from a component to the tower.
Intertwining the positive cotangent caps suffices for all inverse powers. -/
theorem bigJFixed_matching_transport {K M N H : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommMonoid H] {n : ℕ} (free : Finset (Fin n)) (k : Fin n → ℕ) (j : ℕ)
    (ψ : Fin (n+1) → Module.End K M) (E : Fin n → Module.End K M)
    (u : Fin n → (Module.End K M)ˣ)
    (φ : Fin (n+1) → Module.End K N) (D : Fin n → Module.End K N)
    (v : Fin n → (Module.End K N)ˣ)
    (incl : M →+ N) (test : N → H)
    (hp : ∀ i x, incl (ψ i x) = φ i (incl x))
    (he : ∀ i ∉ free, ∀ x, incl (E i x) = D i (incl x))
    (hu : ∀ i ∉ free, ∀ x, incl ((u i : Module.End K M) x) = (v i : Module.End K N) (incl x))
    (z : M) (w : N) (hz : incl z = w) :
    (∑ᶠ t : Fin n → ℕ, test (incl (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * E i *
            (↑(u i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) z))) =
      ∑ᶠ t : Fin n → ℕ, test (((List.ofFn fun a =>
        φ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K N) else 0)
          else (-1 : Module.End K N) ^ (t i + 1) * D i *
            (↑(v i ^ (-(t i : ℤ) - 1)) : Module.End K N)).prod) w) := by
  let P (a : Module.End K M) (b : Module.End K N) := ∀ x, incl (a x) = b (incl x)
  have one : P 1 1 := fun _ => rfl
  have mul {a b c d} (h : P a b) (g : P c d) : P (a*c) (b*d) :=
    fun x => (h (c x)).trans (congrArg b (g x))
  have pow {a b} (h : P a b) (l : ℕ) : P (a ^ l) (b ^ l) := by
    induction l with
    | zero => simpa only [pow_zero] using one
    | succ l ih => rw [pow_succ,pow_succ]; exact mul ih h
  have prod {s : ℕ} (a : Fin s → Module.End K M) (b : Fin s → Module.End K N)
      (h : ∀ i, P (a i) (b i)) : P (List.ofFn a).prod (List.ofFn b).prod := by
    rw [List.ofFn_eq_map,List.ofFn_eq_map]
    induction List.finRange s with
    | nil => exact one
    | cons i l ih => exact mul (h i) ih
  have inv (i) (h : i ∉ free) : P (↑(u i)⁻¹) (↑(v i)⁻¹) := by
    intro x
    have eq := congrArg (fun b => (↑(v i)⁻¹ : Module.End K N) b)
      (hu i h ((↑(u i)⁻¹ : Module.End K M) x))
    simp only [← mul_apply_eq_comp, Units.mul_inv, Units.inv_mul, one_apply_eq_self] at eq
    exact eq.symm
  subst w
  apply congrArg finsum
  funext t
  apply congrArg test
  suffices key : P ((List.ofFn fun a => ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * E i *
            (↑(u i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod)
      ((List.ofFn fun a => φ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k i then (1 : Module.End K N) else 0)
          else (-1 : Module.End K N) ^ (t i + 1) * D i *
            (↑(v i ^ (-(t i : ℤ) - 1)) : Module.End K N)).prod) from key z
  refine mul (prod _ _ (fun i => pow (hp i) _)) (prod _ _ ?_)
  intro i
  by_cases h : i ∈ free
  · rw [ite_eq_left h,ite_eq_left h]
    split
    · exact one
    · intro x; simp
  · rw [ite_eq_right h,ite_eq_right h]
    have neg : P (-1) (-1) := by intro x; simp
    refine mul (mul (pow neg _) (he i h)) ?_
    rw [show -(t i : ℤ) - 1 = -((t i + 1 : ℕ) : ℤ) by omega,
      zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,← inv_pow,Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    exact pow (inv i h) _
end HodgeAtoms
