module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.plus_locus_of_weights_extreme
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Variant of `minusLocus_iff_of_weights` with the witness `z₁` of a weight strictly below `A`
replaced by: a missing zero-limit forces the least occurring weight below `A/2`.
Used for the outer minus twist `A - 1` when no ranking weight below `A` is available.
Proved from `plusLocus_iff_of_weights_extreme` by negating all weights and ranks and
exchanging the two ends. -/
@[blueprint "minus_locus_of_weights_extreme"]
theorem minusLocus_iff_of_weights_extreme {P Zt Comp : Type*} (Fixed : Set P) (mk : Fixed → Comp)
    (χ : Comp → ℤ) (e : Zt → Comp) (w : Zt → ℤ) (occ : P → Set ℤ) (Lim : Bool → P → P → Prop)
    (InU SS : P → Prop) (A k : ℤ) (hk : A = 2 * k)
    (crit : ∀ x, SS x ↔ ∃ b ∈ occ x, ∃ b' ∈ occ x, 2 * b ≤ A - 1 ∧ A - 1 ≤ 2 * b')
    (hχ : ∀ z, χ (e z) = 2 * w z)
    (hfixedWt : ∀ y (hy : y ∈ Fixed), ∃ z, e z = mk ⟨y, hy⟩ ∧ occ y = {w z})
    (horbit : ∀ x, x ∉ Fixed → ∃ b₀ bInf : ℤ, IsLeast (occ x) b₀ ∧ IsGreatest (occ x) bInf ∧
      b₀ < bInf ∧
      (∀ y, Lim false x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = b₀) ∧
      (∀ y, Lim true x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = bInf))
    (hbound : ∀ x, x ∉ Fixed → ∀ b₀ bInf : ℤ, IsLeast (occ x) b₀ → IsGreatest (occ x) bInf →
      ∀ z, ((¬∃ y, Lim false x y) → b₀ ≤ w z) ∧ ((¬∃ y, Lim true x y) → w z ≤ bInf))
    (hself : ∀ b y, y ∈ Fixed → Lim b y y)
    (huniq : ∀ b x y z, Lim b x y → Lim b x z → y = z)
    (memU : ∀ x, InU x ↔
      (∀ F, χ F < A → ¬∃ y : Fixed, mk y = F ∧ Lim true x y.val) ∧
      (∀ F, A < χ F → ¬∃ y : Fixed, mk y = F ∧ Lim false x y.val))
    (z₀ : Zt) (hz₀ : 2 * w z₀ = A)
    (hstrict0 : ∀ x, x ∉ Fixed → (¬∃ y, Lim false x y) →
      ∀ b₀ bInf : ℤ, IsLeast (occ x) b₀ → IsGreatest (occ x) bInf → 2 * b₀ < A) :
    ∀ x, SS x ↔ InU x ∧ ¬∃ y, InU y ∧ Lim false x y := by
  have hleast : ∀ (x : P) (b : ℤ), IsGreatest {c : ℤ | -c ∈ occ x} b → IsLeast (occ x) (-b) := by
    intro x b hb
    refine ⟨hb.1, fun c hc => ?_⟩
    have : -c ≤ b := hb.2 (show - -c ∈ occ x by simpa using hc)
    omega
  have hgreatest : ∀ (x : P) (b : ℤ), IsLeast {c : ℤ | -c ∈ occ x} b →
      IsGreatest (occ x) (-b) := by
    intro x b hb
    refine ⟨hb.1, fun c hc => ?_⟩
    have : b ≤ -c := hb.2 (show - -c ∈ occ x by simpa using hc)
    omega
  refine plusLocus_iff_of_weights_extreme Fixed mk (fun F => -χ F) e (fun z => -w z)
    (fun x => {c : ℤ | -c ∈ occ x}) (fun b => Lim (!b)) InU SS (-A) (-k) (by omega)
    ?_ ?_ ?_ ?_ ?_ (fun b y hy => hself (!b) y hy) (fun b x y z => huniq (!b) x y z) ?_
    z₀ (by omega) ?_
  · intro x
    rw [crit]
    constructor
    · rintro ⟨b, hb, b', hb', h1, h2⟩
      exact ⟨-b', by simpa using hb', -b, by simpa using hb, by omega, by omega⟩
    · rintro ⟨b, hb, b', hb', h1, h2⟩
      exact ⟨-b', hb', -b, hb, by omega, by omega⟩
  · intro z
    have := hχ z
    change -χ (e z) = 2 * -w z
    omega
  · intro y hy
    obtain ⟨z, hz, hocc⟩ := hfixedWt y hy
    refine ⟨z, hz, ?_⟩
    ext c
    change -c ∈ occ y ↔ c = -w z
    rw [hocc, Set.mem_singleton_iff]
    omega
  · intro x hx
    obtain ⟨b₀, bInf, hl, hg, hlt, h0, hinf⟩ := horbit x hx
    refine ⟨-bInf, -b₀, ⟨show - -bInf ∈ occ x by simpa using hg.1, fun c hc => ?_⟩,
      ⟨show - -b₀ ∈ occ x by simpa using hl.1, fun c hc => ?_⟩, by omega, ?_, ?_⟩
    · have : -c ≤ bInf := hg.2 hc
      omega
    · have : b₀ ≤ -c := hl.2 hc
      omega
    · intro y hy
      obtain ⟨hy', z, hz, hw⟩ := hinf y hy
      exact ⟨hy', z, hz, by simp [hw]⟩
    · intro y hy
      obtain ⟨hy', z, hz, hw⟩ := h0 y hy
      exact ⟨hy', z, hz, by simp [hw]⟩
  · intro x hx b₀ bInf hl hg z
    have h := hbound x hx (-bInf) (-b₀) (hleast x bInf hg) (hgreatest x b₀ hl) z
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · have := h.2 hn
      change b₀ ≤ -w z
      omega
    · have := h.1 hn
      change -w z ≤ bInf
      omega
  · intro x
    rw [memU]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun F hF => h2 F (by omega), fun F hF => h1 F (by omega)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun F hF => h2 F (by omega), fun F hF => h1 F (by omega)⟩
  · intro x hx hxlim b₀ bInf hl hg
    have hlim : ¬∃ y, Lim false x y := hxlim
    have hlt := hstrict0 x hx hlim (-bInf) (-b₀) (hleast x bInf hg) (hgreatest x b₀ hl)
    omega

end HodgeAtoms
