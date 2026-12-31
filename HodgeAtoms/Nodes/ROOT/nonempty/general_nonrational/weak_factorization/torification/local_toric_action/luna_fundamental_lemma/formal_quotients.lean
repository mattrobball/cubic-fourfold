module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import TauCeti.RingTheory.Ideal.Maps

public section

namespace HodgeAtoms

universe u v w

/-- If `A → B` is formally étale, `I ⊆ A` and `J ⊆ B` are ideals with `I` contained in the
preimage of `J`, and the induced map `A ⧸ I → B ⧸ J` is bijective, then the induced map
`A ⧸ I^j → B ⧸ J^j` is bijective for every `j`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.formal_quotients"]
theorem formallyEtale_quotient_pow_bijective
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B]
    (I : Ideal A) (J : Ideal B) (hIJ : I ≤ J.comap (Algebra.ofId A B))
    (hbij : Function.Bijective
      (Ideal.quotientMapₐ (J^1) (Algebra.ofId A B)
        (Ideal.pow_le_comap_pow_of_le_comap (Algebra.ofId A B) hIJ 1))) :
    ∀ j, Function.Bijective
      (Ideal.quotientMapₐ (J^j) (Algebra.ofId A B)
        (Ideal.pow_le_comap_pow_of_le_comap (Algebra.ofId A B) hIJ j)) := by
  classical
  -- The induced maps on quotients by powers.
  set ψ : ∀ j, (A ⧸ I^j) →ₐ[A] (B ⧸ J^j) := fun j =>
    Ideal.quotientMapₐ (J^j) (Algebra.ofId A B)
      (Ideal.pow_le_comap_pow_of_le_comap (Algebra.ofId A B) hIJ j) with hψdef
  have hψapply : ∀ (j : ℕ) (a : A), ψ j (Ideal.Quotient.mk (I^j) a) =
      Ideal.Quotient.mk (J^j) (algebraMap A B a) := by
    intro j a
    simp [hψdef, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  -- Factor maps between quotients, as `A`-algebra homs.
  set fB : ∀ (j k : ℕ), J^j ≤ J^k → (B ⧸ J^j) →ₐ[A] (B ⧸ J^k) := fun j k h =>
    Ideal.quotientMapₐ (J^k) (AlgHom.id A B) (by simpa using h) with hfBdef
  have hfBapply : ∀ (j k : ℕ) (h : J^j ≤ J^k) (b : B),
      fB j k h (Ideal.Quotient.mk (J^j) b) = Ideal.Quotient.mk (J^k) b := by
    intro j k h b
    simp [hfBdef, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  have hfBfactor : ∀ (j k : ℕ) (h : J^j ≤ J^k) (x : B ⧸ J^j),
      fB j k h x = Ideal.Quotient.factor h x := by
    intro j k h x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hfBapply j k h b, Ideal.Quotient.factor_mk]
  set fA : ∀ (j k : ℕ), I^j ≤ I^k → (A ⧸ I^j) →ₐ[A] (A ⧸ I^k) := fun j k h =>
    Ideal.quotientMapₐ (I^k) (AlgHom.id A A) (by simpa using h) with hfAdef
  have hfAapply : ∀ (j k : ℕ) (h : I^j ≤ I^k) (a : A),
      fA j k h (Ideal.Quotient.mk (I^j) a) = Ideal.Quotient.mk (I^k) a := by
    intro j k h a
    simp [hfAdef, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  have hfAfactor : ∀ (j k : ℕ) (h : I^j ≤ I^k) (x : A ⧸ I^j),
      fA j k h x = Ideal.Quotient.factor h x := by
    intro j k h x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hfAapply j k h a, Ideal.Quotient.factor_mk]
  have hpowB : ∀ {j k : ℕ}, k ≤ j → J^j ≤ J^k := fun h => Ideal.pow_le_pow_right h
  have hpowA : ∀ {j k : ℕ}, k ≤ j → I^j ≤ I^k := fun h => Ideal.pow_le_pow_right h
  -- Compatibility of `ψ` with factor maps.
  have hcompat : ∀ (j k : ℕ) (hjk : k ≤ j) (x : A ⧸ I^j),
      fB j k (hpowB hjk) (ψ j x) = ψ k (fA j k (hpowA hjk) x) := by
    intro j k hjk x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hψapply, hfBapply j k (hpowB hjk), hfAapply j k (hpowA hjk), hψapply]
  -- Uniqueness of lifts modulo `J`: two `A`-algebra maps `B → B ⧸ J^(m+1)` agreeing
  -- after composing with the factor map to `B ⧸ J^1` are equal.
  have huniq : ∀ (m : ℕ) (f g : B →ₐ[A] (B ⧸ J^(m+1))),
      (∀ b, fB (m+1) 1 (hpowB (by omega)) (f b) = fB (m+1) 1 (hpowB (by omega)) (g b)) →
      f = g := by
    intro m
    induction m with
    | zero =>
      intro f g h
      ext b
      have hb := h b
      rw [hfBfactor (0+1) 1 (hpowB (by omega)) (f b),
        hfBfactor (0+1) 1 (hpowB (by omega)) (g b)] at hb
      have hid : ∀ y : B ⧸ J^(0+1), Ideal.Quotient.factor (hpowB (show 1 ≤ 0+1 by omega)) y = y := by
        intro y
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.Quotient.factor_mk]
      rw [hid, hid] at hb
      exact hb
    | succ m ih =>
      intro f g h
      have hcomp : ∀ b, fB (m+1) 1 (hpowB (by omega))
          (fB (m+2) (m+1) (hpowB (by omega)) (f b)) =
        fB (m+1) 1 (hpowB (by omega)) (fB (m+2) (m+1) (hpowB (by omega)) (g b)) := by
        intro b
        have e1 : ∀ x : B ⧸ J^(m+2), fB (m+1) 1 (hpowB (by omega))
            (fB (m+2) (m+1) (hpowB (by omega)) x) = fB (m+2) 1 (hpowB (by omega)) x := by
          intro x
          rw [hfBfactor (m+1) 1 (hpowB (by omega)), hfBfactor (m+2) (m+1) (hpowB (by omega)),
            hfBfactor (m+2) 1 (hpowB (by omega)), Ideal.Quotient.factor_comp_apply]
        rw [e1, e1]
        exact h b
      have hfg : (fB (m+2) (m+1) (hpowB (by omega))).comp f =
          (fB (m+2) (m+1) (hpowB (by omega))).comp g := ih _ _ hcomp
      apply Algebra.FormallyUnramified.ext
        (I := (J^(m+1)).map (Ideal.Quotient.mk (J^(m+2)))) ?_ ?_
      · -- nilpotence of the kernel
        refine ⟨2, ?_⟩
        have hle : (J^(m+1))^2 ≤ J^(m+2) := by
          rw [← pow_mul]
          exact Ideal.pow_le_pow_right (by omega)
        rw [← Ideal.map_pow]
        apply le_antisymm _ bot_le
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)
      · intro b
        rw [Ideal.Quotient.eq]
        have hmem : f b - g b ∈ RingHom.ker
            (Ideal.Quotient.factor (hpowB (show m+1 ≤ m+2 by omega))) := by
          rw [RingHom.mem_ker, map_sub]
          have hb2 := congrFun (congrArg DFunLike.coe hfg) b
          simp only [AlgHom.comp_apply] at hb2
          rw [hfBfactor (m+2) (m+1) (hpowB (by omega)) (f b),
            hfBfactor (m+2) (m+1) (hpowB (by omega)) (g b)] at hb2
          rw [hb2, sub_self]
        rwa [Ideal.Quotient.factor_ker] at hmem
  -- Main proof.
  intro j
  show Function.Bijective (ψ j)
  cases j with
  | zero =>
    haveI : Subsingleton (A ⧸ I^0) := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      simp⟩
    haveI : Subsingleton (B ⧸ J^0) := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      simp⟩
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro b
      exact ⟨0, Subsingleton.elim _ _⟩
  | succ m =>
    have hbij1 : Function.Bijective (ψ 1) := hbij
    set e : (A ⧸ I^1) ≃ₐ[A] (B ⧸ J^1) := AlgEquiv.ofBijective (ψ 1) hbij1 with hedef
    have heapply : ∀ x, e x = ψ 1 x := fun x => rfl
    set f₀ : B →ₐ[A] (A ⧸ I^1) :=
      e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ A (J^1)) with hf₀def
    set g₀ : (A ⧸ I^(m+1)) →ₐ[A] (A ⧸ I^1) := fA (m+1) 1 (hpowA (by omega)) with hg₀def
    have hg₀surj : Function.Surjective g₀ := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (I^(m+1)) a, hfAapply (m+1) 1 (hpowA (by omega)) a⟩
    have hg₀factor : (g₀ : (A ⧸ I^(m+1)) →+* (A ⧸ I^1)) =
        Ideal.Quotient.factor (hpowA (show 1 ≤ m+1 by omega)) := by
      ext x
      exact hfAfactor (m+1) 1 (hpowA (by omega)) x
    have hg₀nilp : IsNilpotent (RingHom.ker (g₀ : (A ⧸ I^(m+1)) →+* (A ⧸ I^1))) := by
      refine ⟨m+1, ?_⟩
      rw [hg₀factor, Ideal.Quotient.factor_ker, ← Ideal.map_pow]
      have hle : (I^1)^(m+1) = I^(m+1) := by rw [pow_one]
      rw [hle]
      apply le_antisymm _ bot_le
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    set β : B →ₐ[A] (A ⧸ I^(m+1)) :=
      Algebra.FormallySmooth.liftOfSurjective f₀ g₀ hg₀surj hg₀nilp with hβdef
    have hβ : ∀ b, g₀ (β b) = f₀ b := fun b =>
      Algebra.FormallySmooth.liftOfSurjective_apply f₀ g₀ hg₀surj hg₀nilp b
    have hβφ : ∀ a : A, β (algebraMap A B a) = Ideal.Quotient.mk (I^(m+1)) a := by
      intro a
      rw [AlgHom.commutes]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have hβJ : ∀ b ∈ J, β b ∈ RingHom.ker
        (Ideal.Quotient.factor (hpowA (show 1 ≤ m+1 by omega))) := by
      intro b hb
      rw [RingHom.mem_ker]
      have e1 : Ideal.Quotient.factor (hpowA (show 1 ≤ m+1 by omega)) (β b) = g₀ (β b) :=
        (hfAfactor (m+1) 1 (hpowA (by omega)) (β b)).symm
      rw [e1, hβ]
      have hb1 : b ∈ J^1 := by rw [pow_one]; exact hb
      have hb0 : (Ideal.Quotient.mkₐ A (J^1)) b = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hb1
      have hb2 : f₀ b = e.symm ((Ideal.Quotient.mkₐ A (J^1)) b) := rfl
      rw [hb2, hb0, map_zero]
    set γ : (B ⧸ J^(m+1)) →ₐ[A] (A ⧸ I^(m+1)) := Ideal.Quotient.liftₐ (J^(m+1)) β (by
      intro b hb
      have hmapJ : J.map (β : B →+* (A ⧸ I^(m+1))) ≤ RingHom.ker
          (Ideal.Quotient.factor (hpowA (show 1 ≤ m+1 by omega))) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        exact hβJ x hx
      have hker : (RingHom.ker
          (Ideal.Quotient.factor (hpowA (show 1 ≤ m+1 by omega))))^(m+1) = ⊥ := by
        rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
        have hle : (I^1)^(m+1) = I^(m+1) := by rw [pow_one]
        rw [hle]
        apply le_antisymm _ bot_le
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, Ideal.mem_bot]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hmem : β b ∈ (J^(m+1)).map (β : B →+* (A ⧸ I^(m+1))) :=
        Ideal.mem_map_of_mem (β : B →+* (A ⧸ I^(m+1))) hb
      rw [Ideal.map_pow] at hmem
      have hmem2 := pow_le_pow_left' hmapJ (m+1) hmem
      rw [hker] at hmem2
      exact Ideal.mem_bot.mp hmem2
      ) with hγdef
    have hγapply : ∀ b : B, γ (Ideal.Quotient.mk (J^(m+1)) b) = β b := by
      intro b
      have h2 : γ.comp (Ideal.Quotient.mkₐ A (J^(m+1))) = β := by
        rw [hγdef]
        exact Ideal.Quotient.liftₐ_comp (J^(m+1)) β _
      have hb := congrFun (congrArg DFunLike.coe h2) b
      simpa [Ideal.Quotient.mkₐ_eq_mk] using hb
    have hγψ : Function.LeftInverse γ (ψ (m+1)) := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hψapply, hγapply, hβφ]
    constructor
    · exact hγψ.injective
    · have hagree : ∀ b, fB (m+1) 1 (hpowB (by omega))
          ((Ideal.Quotient.mkₐ A (J^(m+1))) b) =
        fB (m+1) 1 (hpowB (by omega)) (((ψ (m+1)).comp β) b) := by
        intro b
        rw [AlgHom.comp_apply]
        have eL : fB (m+1) 1 (hpowB (by omega)) ((Ideal.Quotient.mkₐ A (J^(m+1))) b) =
            Ideal.Quotient.mk (J^1) b := by
          rw [Ideal.Quotient.mkₐ_eq_mk]
          exact hfBapply (m+1) 1 (hpowB (by omega)) b
        have eR : fB (m+1) 1 (hpowB (by omega)) (ψ (m+1) (β b)) =
            Ideal.Quotient.mk (J^1) b := by
          have step1 : fB (m+1) 1 (hpowB (by omega)) (ψ (m+1) (β b)) = ψ 1 (g₀ (β b)) :=
            hcompat (m+1) 1 (by omega) (β b)
          rw [step1, hβ]
          have hb0 : f₀ b = e.symm ((Ideal.Quotient.mkₐ A (J^1)) b) := rfl
          rw [hb0, Ideal.Quotient.mkₐ_eq_mk, ← heapply, AlgEquiv.apply_symm_apply]
        rw [eL, eR]
      have hEq := huniq m (Ideal.Quotient.mkₐ A (J^(m+1))) ((ψ (m+1)).comp β) hagree
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨β b, ?_⟩
      have hb2 := congrFun (congrArg DFunLike.coe hEq) b
      simpa [Ideal.Quotient.mkₐ_eq_mk] using hb2.symm

end HodgeAtoms
