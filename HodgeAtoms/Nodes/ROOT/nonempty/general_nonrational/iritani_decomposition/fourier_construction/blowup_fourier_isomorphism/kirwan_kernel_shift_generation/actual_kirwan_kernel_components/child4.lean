module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic

public section

namespace HodgeAtoms

/-- The coefficientwise polynomial extension preserves both endpoint surjections and the
three-image description of the kernel. Only the finitely many coefficients of the input
need witnesses. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components.child4"]
theorem polynomialKirwanSupport
    {V A B C U : Type*}
    [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup U]
    (rA : V →+ A) (rB : V →+ B) (κ : V →+ U)
    (s : A →+ V) (x : B →+ V) (u : C →+ V)
    (hA : Function.Surjective rA) (hB : Function.Surjective rB)
    (hker : ∀ v, κ v = 0 ↔ ∃ a b c, v = s a + x b + u c) :
    Function.Surjective (Finsupp.mapRange rA rA.map_zero : (ℕ →₀ V) → ℕ →₀ A) ∧
    Function.Surjective (Finsupp.mapRange rB rB.map_zero : (ℕ →₀ V) → ℕ →₀ B) ∧
    ∀ f : ℕ →₀ V, Finsupp.mapRange κ κ.map_zero f = 0 ↔
      ∃ (a : ℕ →₀ A) (b : ℕ →₀ B) (c : ℕ →₀ C),
        f = Finsupp.mapRange s s.map_zero a + Finsupp.mapRange x x.map_zero b +
          Finsupp.mapRange u u.map_zero c := by
  classical
  refine ⟨Finsupp.mapRange_surjective _ _ hA, Finsupp.mapRange_surjective _ _ hB, ?_⟩
  intro f
  constructor
  · intro hf
    have h : ∀ n, ∃ a b c, f n = s a + x b + u c := fun n =>
      (hker (f n)).mp (by simpa using congrArg (fun g : ℕ →₀ U => g n) hf)
    choose a b c h using h
    let a' : ℕ →₀ A := Finsupp.onFinset f.support
      (fun n => if n ∈ f.support then a n else 0) (by intro n hn; by_contra h; exact hn (ite_eq_right h))
    let b' : ℕ →₀ B := Finsupp.onFinset f.support
      (fun n => if n ∈ f.support then b n else 0) (by intro n hn; by_contra h; exact hn (ite_eq_right h))
    let c' : ℕ →₀ C := Finsupp.onFinset f.support
      (fun n => if n ∈ f.support then c n else 0) (by intro n hn; by_contra h; exact hn (ite_eq_right h))
    refine ⟨a', b', c', ?_⟩
    ext n
    by_cases hn : n ∈ f.support
    · simpa [a', b', c', Finsupp.mem_support_iff.mp hn] using h n
    · simp [a', b', c', Finsupp.notMem_support_iff.mp hn]
  · rintro ⟨a, b, c, rfl⟩
    ext n
    simpa using (hker (s (a n) + x (b n) + u (c n))).2 ⟨a n, b n, c n, rfl⟩

end HodgeAtoms
