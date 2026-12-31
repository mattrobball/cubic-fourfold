module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic

/-!
# Exponents as characters

The integral linear forms which are nonnegative on a cone of real vectors with finitely many
coordinates, written through the coordinate characters.
-/

public section

open TauCeti.Toric

namespace HodgeAtoms

variable {n : Type*} [Fintype n] {i : (n → ℤ) →+ (n → ℝ)} (hi : IsIntegralLattice i)
  (hin : ∀ z r, i z r = z r) {σ : PointedCone ℝ (n → ℝ)}

/-- The values of a character on the unit vectors determine it. -/
private theorem character_apply_eq_sum (m : (n → ℤ) →+ ℤ) [DecidableEq n] (z : n → ℤ) :
    m z = ∑ r, m (Pi.single r 1) * z r := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (Pi.single r (z r) : n → ℤ) = z r • Pi.single r 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, smul_eq_mul, mul_comm]

include hin in
/-- The real extension of a character is the linear form with the same values on the unit
vectors. -/
private theorem realCharacter_eq_sum (m : (n → ℤ) →+ ℤ) [DecidableEq n] (x : n → ℝ) :
    hi.realCharacter m x = ∑ r, (m (Pi.single r 1) : ℝ) * x r := by
  let φ : Module.Dual ℝ (n → ℝ) := ∑ r, (m (Pi.single r 1) : ℝ) • LinearMap.proj r
  have hφ (x : n → ℝ) : φ x = ∑ r, (m (Pi.single r 1) : ℝ) * x r := by
    simp [φ, LinearMap.sum_apply]
  rw [← hφ, ← hi.eq_realCharacter (m := m) (φ := φ) fun z => ?_]
  rw [hφ, character_apply_eq_sum m z]
  push_cast
  exact Finset.sum_congr rfl fun r _ => by rw [hin]

variable {g : n → dualSemigroup hi σ} (hg : ∀ r (z : n → ℤ), (g r : (n → ℤ) →+ ℤ) z = z r)

include hg in
private theorem sum_apply_single [DecidableEq n] (a : n → ℕ) (s : n) :
    ((∑ r, a r • g r : dualSemigroup hi σ) : (n → ℤ) →+ ℤ) (Pi.single s 1) = a s := by
  let ev : dualSemigroup hi σ →+ ℤ :=
    (AddMonoidHom.eval (Pi.single s 1 : n → ℤ)).comp (dualSemigroup hi σ).subtype
  have h1 (r : n) : ev (g r) = (Pi.single s 1 : n → ℤ) r := hg r _
  have h2 : ev (∑ r, a r • g r) = a s := by
    rw [map_sum, Finset.sum_eq_single s]
    · rw [map_nsmul, h1, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    · intro r _ hr
      rw [map_nsmul, h1, Pi.single_eq_of_ne hr, smul_zero]
    · exact fun h => (h (Finset.mem_univ s)).elim
  exact h2

private theorem ext_single [DecidableEq n] {u v : dualSemigroup hi σ}
    (h : ∀ r, (u : (n → ℤ) →+ ℤ) (Pi.single r 1) = (v : (n → ℤ) →+ ℤ) (Pi.single r 1)) : u = v := by
  refine Subtype.ext (AddMonoidHom.ext fun z => ?_)
  rw [character_apply_eq_sum, character_apply_eq_sum (v : (n → ℤ) →+ ℤ)]
  exact Finset.sum_congr rfl fun r _ => by rw [h r]

include hg in
/-- Different exponents give different characters. -/
theorem injective_sum_nsmul_coordinate :
    Function.Injective fun a : n → ℕ => (∑ r, a r • g r : dualSemigroup hi σ) := by
  classical
  intro a a' h
  funext s
  have h1 := congrArg (fun u : dualSemigroup hi σ => (u : (n → ℤ) →+ ℤ) (Pi.single s 1)) h
  exact Int.ofNat.inj (((sum_apply_single hi hg a s).symm.trans h1).trans
    (sum_apply_single hi hg a' s))

include hg hin in
/-- If the exponent `a₀` is not larger than `a` on the cone, the character of `a` is the character of
`a₀` plus a character which is nonnegative on the cone. -/
theorem exists_eq_add_of_forall_le {a a₀ : n → ℕ}
    (h : ∀ v ∈ σ, ∑ r, (a₀ r : ℝ) * v r ≤ ∑ r, (a r : ℝ) * v r) :
    ∃ u : dualSemigroup hi σ, ∑ r, a r • g r = u + ∑ r, a₀ r • g r := by
  classical
  let m : (n → ℤ) →+ ℤ := ((∑ r, a r • g r : dualSemigroup hi σ) : (n → ℤ) →+ ℤ) -
    ((∑ r, a₀ r • g r : dualSemigroup hi σ) : (n → ℤ) →+ ℤ)
  have hm : m ∈ dualSemigroup hi σ := by
    refine (mem_dualSemigroup hi m).2 fun x hx => ?_
    rw [realCharacter_eq_sum hi hin]
    have h1 (r : n) : (m (Pi.single r 1) : ℝ) * x r = (a r : ℝ) * x r - (a₀ r : ℝ) * x r := by
      rw [show m (Pi.single r 1) = (a r : ℤ) - a₀ r from
        congrArg₂ (· - ·) (sum_apply_single hi hg a r) (sum_apply_single hi hg a₀ r)]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_sub_distrib]
    exact sub_nonneg.2 (h x hx)
  exact ⟨⟨m, hm⟩, Subtype.ext (sub_add_cancel _ _).symm⟩

include hg hin in
/-- If the differences `a - a₀` with `a ∈ A` generate the integral vectors which are nonnegative on
the cone, the corresponding characters generate the characters which are nonnegative on the cone. -/
theorem mem_closure_of_forall_mem_closure {A : Set (n → ℕ)} {a₀ : n → ℕ}
    (hle : ∀ a ∈ A, ∀ v ∈ σ, ∑ r, (a₀ r : ℝ) * v r ≤ ∑ r, (a r : ℝ) * v r)
    (hgen : ∀ u : n → ℤ, (∀ v ∈ σ, 0 ≤ ∑ r, (u r : ℝ) * v r) →
      u ∈ AddSubmonoid.closure ((fun a r => (a r : ℤ) - a₀ r) '' A)) (u : dualSemigroup hi σ) :
    u ∈ AddSubmonoid.closure
      {u : dualSemigroup hi σ | ∃ a ∈ A, ∑ r, a r • g r = u + ∑ r, a₀ r • g r} := by
  classical
  let vec : dualSemigroup hi σ →+ (n → ℤ) :=
    { toFun := fun u r => (u : (n → ℤ) →+ ℤ) (Pi.single r 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h1 : vec u ∈ AddSubmonoid.closure ((fun a r => (a r : ℤ) - a₀ r) '' A) :=
    hgen _ fun v hv => (realCharacter_eq_sum hi hin (u : (n → ℤ) →+ ℤ) v) ▸
      (mem_dualSemigroup hi _).1 u.2 hv
  have h2 : (fun (a : n → ℕ) r => (a r : ℤ) - a₀ r) '' A ⊆
      vec '' {u : dualSemigroup hi σ | ∃ a ∈ A, ∑ r, a r • g r = u + ∑ r, a₀ r • g r} := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw⟩ := exists_eq_add_of_forall_le hi hin hg (hle a ha)
    refine ⟨w, ⟨a, ha, hw⟩, funext fun r => ?_⟩
    have h3 := congrArg (fun k => vec k r) hw
    have h4 : vec (∑ r, a r • g r) r = vec w r + vec (∑ r, a₀ r • g r) r :=
      h3.trans (congrFun (map_add vec _ _) r)
    have h5 : vec (∑ r, a r • g r) r = a r := sum_apply_single hi hg a r
    have h6 : vec (∑ r, a₀ r • g r) r = a₀ r := sum_apply_single hi hg a₀ r
    rw [h5, h6] at h4
    exact (sub_eq_iff_eq_add.2 h4).symm
  have h3 := AddSubmonoid.closure_mono h2 h1
  rw [← AddMonoidHom.map_mclosure] at h3
  obtain ⟨u', hu', h4⟩ := h3
  exact ext_single hi (fun r => congrFun h4 r) ▸ hu'

end HodgeAtoms
