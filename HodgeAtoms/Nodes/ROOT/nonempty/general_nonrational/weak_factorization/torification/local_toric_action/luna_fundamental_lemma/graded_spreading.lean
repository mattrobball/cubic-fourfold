module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Span.Defs
public import Hironaka.Resolution.Algebraic.Wlo05.ChainIdealCorners

public section

namespace HodgeAtoms

universe u v w

/-- Spreading out: a `B₀`-algebra map `ψ : A → B` between finitely generated algebras over a
Noetherian ring `B₀`, whose kernel is killed pointwise outside a prime `n` and whose cokernel
is likewise killed outside `n`, becomes bijective after inverting a single element outside
`n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_spreading"]
theorem exists_away_bijective_of_torsion
    {B0 : Type u} {A : Type v} {B : Type w} [CommRing B0] [CommRing A] [CommRing B]
    [Algebra B0 A] [Algebra B0 B] [IsNoetherianRing B0]
    [Algebra.FiniteType B0 A] [Algebra.FiniteType B0 B]
    (ψ : A →ₐ[B0] B) (n : Ideal B0) [n.IsPrime]
    (hker : ∀ x : A, ψ x = 0 → ∃ a ∉ n, a • x = 0)
    (hcok : ∀ y : B, ∃ a ∉ n, ∃ x : A, a • y = ψ x) :
    ∃ a ∉ n, Function.Bijective
      (IsLocalization.map (S := Localization.Away (algebraMap B0 A a))
        (Q := Localization.Away (algebraMap B0 B a))
        (M := Submonoid.powers (algebraMap B0 A a))
        (T := Submonoid.powers (algebraMap B0 B a)) ψ.toRingHom
        (by
          intro x hx
          obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
          exact (Submonoid.mem_powers_iff _ _).mpr ⟨k, by
            show (algebraMap B0 B a)^k = ψ ((algebraMap B0 A a)^k)
            rw [map_pow, AlgHom.commutes ψ a]⟩)) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B0 A
  -- The kernel is killed by a single `a₁ ∉ n`.
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker ψ)
  have hψs : ∀ x ∈ s, ψ x = 0 := by
    intro x hx
    have hxK : x ∈ RingHom.ker ψ := hs ▸ Submodule.subset_span hx
    exact hxK
  let aker : ∀ x : A, ψ x = 0 → B0 := fun x hx => Classical.choose (hker x hx)
  have haker : ∀ x (hx : ψ x = 0), aker x hx ∉ n ∧ aker x hx • x = 0 :=
    fun x hx => Classical.choose_spec (hker x hx)
  set a₁ : B0 := ∏ x ∈ s, (if hx : ψ x = 0 then aker x hx else 1) with ha₁def
  have ha₁n : a₁ ∉ n := by
    apply Hironaka.Resolution.prod_notMem_of_forall_notMem inferInstance
    intro x hx
    rw [dite_eq_left (hψs x hx)]
    exact (haker x (hψs x hx)).1
  have ha₁ker : ∀ x ∈ RingHom.ker ψ, a₁ • x = 0 := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => if hx : ψ x = 0 then aker x hx else 1) hy
      have hy0 : (if hx : ψ y = 0 then aker y hx else 1) • y = 0 := by
        rw [dite_eq_left (hψs y hy)]
        exact (haker y (hψs y hy)).2
      rw [ha₁def, hc, mul_smul, smul_comm, hy0, smul_zero]
    | zero => simp
    | add y z _ _ ihy ihz => rw [smul_add, ihy, ihz, add_zero]
    | smul r y _ ih => rw [smul_comm, ih, smul_zero]
  -- Generators of `B` are hit by `ψ` after multiplying by some power of `a₂ ∉ n`.
  obtain ⟨sB, hsB⟩ := Algebra.FiniteType.out (R := B0) (A := B)
  let acok : B → B0 := fun y => Classical.choose (hcok y)
  have hacok : ∀ y, acok y ∉ n ∧ ∃ x : A, acok y • y = ψ x :=
    fun y => Classical.choose_spec (hcok y)
  let xcok : B → A := fun y => Classical.choose (hacok y).2
  have hxcok : ∀ y, acok y • y = ψ (xcok y) :=
    fun y => Classical.choose_spec (hacok y).2
  set a₂ : B0 := ∏ y ∈ sB, acok y with ha₂def
  have ha₂n : a₂ ∉ n := by
    apply Hironaka.Resolution.prod_notMem_of_forall_notMem inferInstance
    intro y _
    exact (hacok y).1
  have ha₂gen : ∀ y ∈ sB, ∃ x : A, a₂ • y = ψ x := by
    intro y hy
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem acok hy
    refine ⟨c • xcok y, ?_⟩
    rw [ha₂def, hc, mul_smul, smul_comm, hxcok y, map_smul]
  have ha₂pow : ∀ z : B, ∃ (N : ℕ) (x : A), (a₂^N) • z = ψ x := by
    intro z
    have hz : z ∈ Algebra.adjoin B0 (↑sB : Set B) := by
      rw [hsB]
      exact trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨x, hx⟩ := ha₂gen y hy
      exact ⟨1, x, by simpa using hx⟩
    | algebraMap r =>
      exact ⟨0, algebraMap B0 A r, by rw [pow_zero, one_smul, AlgHom.commutes ψ r]⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨Ny, xy, hxy⟩ := ihy
      obtain ⟨Nz, xz, hxz⟩ := ihz
      refine ⟨max Ny Nz, a₂^(max Ny Nz - Ny) • xy + a₂^(max Ny Nz - Nz) • xz, ?_⟩
      rw [smul_add, map_add]
      congr 1
      · have e1 : (a₂^(max Ny Nz)) • y = a₂^(max Ny Nz - Ny) • ((a₂^Ny) • y) := by
          rw [← mul_smul, ← pow_add, Nat.sub_add_cancel (le_max_left Ny Nz)]
        rw [e1, hxy, map_smul]
      · have e2 : (a₂^(max Ny Nz)) • z = a₂^(max Ny Nz - Nz) • ((a₂^Nz) • z) := by
          rw [← mul_smul, ← pow_add, Nat.sub_add_cancel (le_max_right Ny Nz)]
        rw [e2, hxz, map_smul]
    | mul y z _ _ ihy ihz =>
      obtain ⟨Ny, xy, hxy⟩ := ihy
      obtain ⟨Nz, xz, hxz⟩ := ihz
      refine ⟨Ny + Nz, xy * xz, ?_⟩
      rw [pow_add, map_mul, ← hxy, ← hxz, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def, map_mul]
      ring
  set a : B0 := a₁ * a₂ with hadef
  have han : a ∉ n := Ideal.IsPrime.mul_notMem inferInstance ha₁n ha₂n
  refine ⟨a, han, ?_⟩
  set SA := Localization.Away (algebraMap B0 A a) with hSAdef
  set SB := Localization.Away (algebraMap B0 B a) with hSBdef
  set ψa : SA →+* SB :=
    IsLocalization.map (S := SA) (Q := SB)
      (M := Submonoid.powers (algebraMap B0 A a))
      (T := Submonoid.powers (algebraMap B0 B a)) ψ.toRingHom
      (by
        intro x hx
        obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hx
        exact (Submonoid.mem_powers_iff _ _).mpr ⟨k, by
          show (algebraMap B0 B a)^k = ψ ((algebraMap B0 A a)^k)
          rw [map_pow, AlgHom.commutes ψ a]⟩) with hψadef
  show Function.Bijective ψa
  constructor
  · -- injectivity
    have hker0 : ∀ p : SA, ψa p = 0 → p = 0 := by
      intro p hp
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap B0 A a)) p
      rw [hψadef, IsLocalization.map_mk'] at hp
      rw [IsLocalization.mk'_eq_zero_iff] at hp
      obtain ⟨t, ht⟩ := hp
      obtain ⟨l, hl⟩ := (Submonoid.mem_powers_iff _ _).mp t.2
      have h1 : (a^l) • x ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker]
        show ψ ((a^l) • x) = 0
        rw [map_smul, Algebra.smul_def, map_pow, hl]
        exact ht
      have h2 : (a₁ * a^l) • x = 0 := by
        rw [mul_smul]
        exact ha₁ker _ h1
      have h3 : (a^(l+1)) • x = 0 := by
        have e : (a^(l+1)) • x = a₂ • ((a₁ * a^l) • x) := by
          calc (a^(l+1)) • x = (a^l * a) • x := by rw [pow_succ]
            _ = (a₂ * (a₁ * a^l)) • x := by
              congr 1
              rw [hadef]
              ring
            _ = a₂ • ((a₁ * a^l) • x) := mul_smul _ _ _
        rw [e, h2, smul_zero]
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨(algebraMap B0 A a)^(l+1), (Submonoid.mem_powers_iff _ _).mpr ⟨l+1, rfl⟩⟩, by
        show (algebraMap B0 A a)^(l+1) * x = 0
        rw [← map_pow, ← Algebra.smul_def]
        exact h3⟩
    intro p q hpq
    have hsub : ψa (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    exact sub_eq_zero.mp (hker0 _ hsub)
  · -- surjectivity
    intro z
    obtain ⟨⟨b₀, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers (algebraMap B0 B a)) z
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp m.2
    rw [← hk] at hm
    obtain ⟨N, x, hx⟩ := ha₂pow b₀
    refine ⟨IsLocalization.mk' SA ((a₁^N) • x)
      ⟨(algebraMap B0 A a)^(k+N), (Submonoid.mem_powers_iff _ _).mpr ⟨k+N, rfl⟩⟩, ?_⟩
    have hψnum : ψ ((a₁^N) • x) = (a^N) • b₀ := by
      rw [map_smul, ← hx, ← mul_smul, ← mul_pow, ← hadef]
    have key : ψa (IsLocalization.mk' SA ((a₁^N) • x)
        ⟨(algebraMap B0 A a)^(k+N), (Submonoid.mem_powers_iff _ _).mpr ⟨k+N, rfl⟩⟩) *
        algebraMap B SB ((algebraMap B0 B a)^(k+N)) =
      z * algebraMap B SB ((algebraMap B0 B a)^(k+N)) := by
      calc ψa (IsLocalization.mk' SA ((a₁^N) • x)
            ⟨(algebraMap B0 A a)^(k+N), (Submonoid.mem_powers_iff _ _).mpr ⟨k+N, rfl⟩⟩) *
            algebraMap B SB ((algebraMap B0 B a)^(k+N))
          = algebraMap B SB (ψ ((a₁^N) • x)) := by
            rw [hψadef, IsLocalization.map_mk']
            have eψ : ψ.toRingHom ((algebraMap B0 A a)^(k+N)) =
                (algebraMap B0 B a)^(k+N) := by
              show ψ ((algebraMap B0 A a)^(k+N)) = (algebraMap B0 B a)^(k+N)
              rw [map_pow, AlgHom.commutes ψ a]
            rw [← eψ]
            exact IsLocalization.mk'_spec (S := SB) (ψ.toRingHom ((a₁^N) • x))
              ⟨ψ.toRingHom ((algebraMap B0 A a)^(k+N)), by
                rw [eψ]
                exact (Submonoid.mem_powers_iff _ _).mpr ⟨k+N, rfl⟩⟩
        _ = algebraMap B SB ((a^N) • b₀) := by rw [hψnum]
        _ = algebraMap B SB b₀ * algebraMap B SB ((algebraMap B0 B a)^N) := by
            rw [Algebra.smul_def, map_mul, map_pow]
            ring
        _ = z * algebraMap B SB ((algebraMap B0 B a)^(k+N)) := by
            have hfactor : algebraMap B SB ((algebraMap B0 B a)^(k+N)) =
                algebraMap B SB ((algebraMap B0 B a)^k) *
                  algebraMap B SB ((algebraMap B0 B a)^N) := by
              rw [pow_add, map_mul]
            rw [hfactor, ← hm, mul_assoc]
    exact IsUnit.mul_right_cancel
      (IsLocalization.map_units (S := SB) (M := Submonoid.powers (algebraMap B0 B a))
        ⟨(algebraMap B0 B a)^(k+N), (Submonoid.mem_powers_iff _ _).mpr ⟨k+N, rfl⟩⟩) key

end HodgeAtoms
