module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.RingTheory.Ideal.RadicalMaximalQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_spreading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.closed_orbit_surjective

public section

open scoped TensorProduct

namespace HodgeAtoms

universe u v

/-- The functions all of whose homogeneous parts vanish at `x`: the ideal of the orbit of `x`. -/
private theorem exists_orbit_ideal {K : Type u} [Field K] {B : Type u} [CommRing B] [Algebra K B]
    {B₀ : Type u} [CommRing B₀] [Algebra B₀ B] (ℬ : ℤ → Submodule B₀ B) [GradedRing ℬ]
    (x : B →ₐ[K] K) :
    ∃ J : Ideal B, ∀ b, b ∈ J ↔ ∀ d, x (DirectSum.decompose ℬ b d) = 0 := by
  classical
  refine ⟨{ carrier := {b | ∀ d, x (DirectSum.decompose ℬ b d) = 0}
            add_mem' := fun {a b} ha hb d => by
              rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, ha, hb,
                add_zero]
            zero_mem' := fun d => by simp
            smul_mem' := fun c b hb d => ?_ }, fun b => Iff.rfl⟩
  induction c using DirectSum.Decomposition.inductionOn ℬ generalizing d with
  | zero => simp
  | add c c' hc hc' =>
    rw [add_smul, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hc, hc',
      add_zero]
  | @homogeneous i c =>
    have h : ((DirectSum.decompose ℬ ((c : B) * b) (i + (d - i))) : B) =
        c * DirectSum.decompose ℬ b (d - i) := DirectSum.coe_decompose_mul_add_of_left_mem ℬ c.2
    rw [add_sub_cancel] at h
    rw [smul_eq_mul, h, map_mul, hb, mul_zero]

/-- A power of the kernel of a `K`-point of a finitely generated `K`-algebra has Artinian
quotient. -/
private theorem isArtinianRing_quotient_ker_pow {K : Type u} [Field K] {R : Type u} [CommRing R]
    [Algebra K R] [IsNoetherianRing R] (x : R →ₐ[K] K) (k : ℕ) :
    IsArtinianRing (R ⧸ (RingHom.ker x) ^ k) := by
  have hmax : (RingHom.ker x).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x fun c => ⟨algebraMap K R c, x.commutes c⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (R ⧸ (RingHom.ker x) ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  · exact Stacks.isArtinianRing_quotient_pow_of_isMaximal _ hk.ne'

/-- Bijectivity of the localization of a ring map does not depend on the chosen localizations. -/
private theorem bijective_of_isLocalization_map {P B : Type*} [CommRing P] [CommRing B]
    (M : Submonoid P) (N : Submonoid B) (ψ : P →+* B) (h : M ≤ N.comap ψ)
    {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra P R'] [Algebra B S']
    [IsLocalization M R'] [IsLocalization N S']
    (hb : Function.Bijective (IsLocalization.map S' ψ h : R' →+* S'))
    {R S : Type*} [CommRing R] [CommRing S] [Algebra P R] [Algebra B S]
    [IsLocalization M R] [IsLocalization N S] (f : R →+* S)
    (hf : f.comp (algebraMap P R) = (algebraMap B S).comp ψ) : Function.Bijective f := by
  have h1 : f = ((IsLocalization.algEquiv N S' S).toRingEquiv.toRingHom.comp
      (IsLocalization.map S' ψ h : R' →+* S')).comp
        (IsLocalization.algEquiv M R R').toRingEquiv.toRingHom := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun p => ?_)
    rw [hf]
    change algebraMap B S (ψ p) = IsLocalization.algEquiv N S' S
      (IsLocalization.map S' ψ h (IsLocalization.algEquiv M R R' (algebraMap P R p)))
    rw [AlgEquiv.commutes, IsLocalization.map_eq, AlgEquiv.commutes]
  rw [h1]
  exact ((IsLocalization.algEquiv N S' S).bijective.comp hb).comp
    (IsLocalization.algEquiv M R R').bijective

/-- Luna's cartesian square for gradings. Let `A → B` be a graded étale map of finitely generated
`ℤ`-graded algebras over an algebraically closed field `K` of characteristic zero, with degree
zero parts the images of `A₀` and `B₀`, and `x` a `K`-point of `B` whose image has a closed orbit
and the same stabilizer as `x`. Then `A ⊗[A₀] B₀ → B` becomes bijective after inverting one
element of `B₀` which does not vanish at `x`. -/
theorem exists_away_bijective_of_graded_etale (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {A₀ B₀ A B : Type u} [CommRing A₀] [CommRing B₀] [CommRing A] [CommRing B]
    [Algebra K A₀] [Algebra K B₀] [Algebra K A] [Algebra K B]
    [Algebra A₀ B₀] [Algebra A₀ A] [Algebra B₀ B] [Algebra A B] [Algebra A₀ B]
    [IsScalarTower A₀ A B] [IsScalarTower A₀ B₀ B]
    [IsScalarTower K A₀ A] [IsScalarTower K B₀ B] [IsScalarTower K A B]
    [Algebra.FiniteType K B₀] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FormallyEtale A B]
    (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜]
    (h𝒜 : ∀ a, a ∈ 𝒜 0 ↔ ∃ r : A₀, algebraMap A₀ A r = a)
    (ℬ : ℤ → Submodule B₀ B) [GradedRing ℬ]
    (hℬ : ∀ b, b ∈ ℬ 0 ↔ ∃ r : B₀, algebraMap B₀ B r = b)
    (hAnoeth : IsNoetherianRing A₀)
    (hφ : ∀ d, ∀ a ∈ 𝒜 d, algebraMap A B a ∈ ℬ d)
    (hB₀ : Function.Injective (algebraMap B₀ B)) (x : B →ₐ[K] K)
    (hclosed : ∀ y : A →ₐ[K] K,
      (∀ a, (∀ d, x (algebraMap A B (DirectSum.decompose 𝒜 a d)) = 0) → y a = 0) →
        ∃ t : Kˣ, ∀ d, ∀ a ∈ 𝒜 d, y a = ((t ^ d : Kˣ) : K) * x (algebraMap A B a))
    (hstab : ∀ t : Kˣ,
      (∀ d, ∀ a ∈ 𝒜 d, ((t ^ d : Kˣ) : K) * x (algebraMap A B a) = x (algebraMap A B a)) →
      ∀ d, ∀ b ∈ ℬ d, ((t ^ d : Kˣ) : K) * x b = x b)
    (ψ : A ⊗[A₀] B₀ →+* B)
    (hψ : ∀ a b, ψ (a ⊗ₜ b) = algebraMap A B a * algebraMap B₀ B b) :
    ∃ r : B₀, x (algebraMap B₀ B r) ≠ 0 ∧
      ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra (A ⊗[A₀] B₀) R] [Algebra B S]
        [IsLocalization.Away ((1 : A) ⊗ₜ[A₀] r) R] [IsLocalization.Away (algebraMap B₀ B r) S]
        (f : R →+* S), f.comp (algebraMap (A ⊗[A₀] B₀) R) = (algebraMap B S).comp ψ →
          Function.Bijective f := by
  classical
  let : Algebra B₀ (A ⊗[A₀] B₀) := Algebra.TensorProduct.rightAlgebra
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have hBn : IsNoetherianRing B₀ := Algebra.FiniteType.isNoetherianRing K B₀
  let φK : A →ₐ[K] B := IsScalarTower.toAlgHom K A B
  let x₀ : B₀ →ₐ[K] K := x.comp (IsScalarTower.toAlgHom K B₀ B)
  let y₀ : A₀ →ₐ[K] K := (x.comp φK).comp (IsScalarTower.toAlgHom K A₀ A)
  obtain ⟨J, hJ⟩ := exists_orbit_ideal ℬ x
  have hdec : ∀ a d, (DirectSum.decompose ℬ (algebraMap A B a) d : B) =
      algebraMap A B (DirectSum.decompose 𝒜 a d) := by
    intro a d
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a a' ha ha' =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ha, ha',
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
    | @homogeneous i a =>
      by_cases h : i = d
      · subst h
        rw [DirectSum.decompose_of_mem_same ℬ (hφ i a a.2), DirectSum.decompose_of_mem_same 𝒜 a.2]
      · rw [DirectSum.decompose_of_mem_ne ℬ (hφ i a a.2) h,
          DirectSum.decompose_of_mem_ne 𝒜 a.2 h, map_zero]
  let I : Ideal A := J.comap (Algebra.ofId A B)
  have hI : ∀ a, a ∈ I ↔ ∀ d, x (algebraMap A B (DirectSum.decompose 𝒜 a d)) = 0 := by
    intro a
    change algebraMap A B a ∈ J ↔ _
    rw [hJ]
    simp only [hdec]
  have hJhom : ∀ b ∈ J, ∀ d, (DirectSum.decompose ℬ b d : B) ∈ J := by
    intro b hb d
    rw [hJ] at hb ⊢
    intro i
    by_cases h : d = i
    · subst h
      rw [DirectSum.decompose_of_mem_same ℬ (SetLike.coe_mem _)]
      exact hb d
    · rw [DirectSum.decompose_of_mem_ne ℬ (SetLike.coe_mem _) h, map_zero]
  have hIhom : ∀ a ∈ I, ∀ d, (DirectSum.decompose 𝒜 a d : A) ∈ I := by
    intro a ha d
    change algebraMap A B _ ∈ J
    rw [← hdec]
    exact hJhom _ ha d
  have hmem0 : ∀ b ∈ ℬ 0, b ∈ J ↔ x b = 0 := by
    intro b hb
    rw [hJ]
    constructor
    · intro h
      have := h 0
      rwa [DirectSum.decompose_of_mem_same ℬ hb] at this
    · intro h d
      by_cases hd : (0 : ℤ) = d
      · subst hd
        rwa [DirectSum.decompose_of_mem_same ℬ hb]
      · rw [DirectSum.decompose_of_mem_ne ℬ hb hd, map_zero]
  have hn : J.comap (algebraMap B₀ B) = RingHom.ker x₀ := by
    ext r
    rw [Ideal.mem_comap, hmem0 _ ((hℬ _).mpr ⟨r, rfl⟩)]
    rfl
  have hm : I.comap (algebraMap A₀ A) = RingHom.ker y₀ := by
    ext r
    rw [Ideal.mem_comap]
    change algebraMap A B (algebraMap A₀ A r) ∈ J ↔ _
    rw [hmem0 _ (hφ 0 _ ((h𝒜 _).mpr ⟨r, rfl⟩))]
    rfl
  have hbij : Function.Bijective (Ideal.quotientMapₐ (J ^ 1) (Algebra.ofId A B)
      (Ideal.pow_le_comap_pow_of_le_comap (Algebra.ofId A B) (le_refl I) 1)) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : algebraMap A B a ∈ J ^ 1 := Ideal.Quotient.eq_zero_iff_mem.mp hq
      rw [pow_one] at h1
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      rw [pow_one]
      exact h1
    · intro q
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨a, ha⟩ := exists_sub_vanishing_of_closed_orbit 𝒜
        (fun c => (h𝒜 _).mpr ⟨algebraMap K A₀ c, (IsScalarTower.algebraMap_apply K A₀ A c).symm⟩)
        ℬ φK hφ x hclosed hstab b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      refine (Ideal.Quotient.eq.mpr ?_ : Ideal.Quotient.mk (J ^ 1) (algebraMap A B a) = _)
      rw [pow_one, ← neg_mem_iff, neg_sub]
      exact (hJ _).mpr ha
  let ψ' : A ⊗[A₀] B₀ →ₐ[B₀] B :=
    { ψ with
      commutes' := fun r => by
        change ψ ((1 : A) ⊗ₜ r) = _
        rw [hψ, map_one, one_mul] }
  have hprime : (RingHom.ker x₀).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hker, hcok⟩ := gradedTensor_torsion_bijective 𝒜
    (fun r => (h𝒜 _).mpr ⟨r, rfl⟩) (fun a ha => (h𝒜 a).mp ha) ℬ
    (fun r => (hℬ _).mpr ⟨r, rfl⟩) (fun b hb => (hℬ b).mp hb)
    (IsScalarTower.toAlgHom A₀ A B) (fun _ => rfl) hφ ψ' (fun _ => rfl) hψ I J
    (RingHom.ker y₀) (RingHom.ker x₀) hIhom hJhom hm hn le_rfl hbij
    (isArtinianRing_quotient_ker_pow y₀) (isArtinianRing_quotient_ker_pow x₀) hB₀
  have hft : Algebra.FiniteType B₀ (A ⊗[A₀] B₀) := by
    have h1 : Algebra.FiniteType A₀ A := by
      have := (inferInstance : Algebra.FiniteType K A)
      exact Algebra.FiniteType.of_restrictScalars_finiteType K A₀ A
    exact Algebra.FiniteType.equiv (Algebra.FiniteType.baseChange B₀)
      (Algebra.TensorProduct.commRight A₀ B₀ A)
  have hftB : Algebra.FiniteType B₀ B := Algebra.FiniteType.of_restrictScalars_finiteType K B₀ B
  obtain ⟨r, hr, hbijr⟩ := exists_away_bijective_of_torsion ψ' (RingHom.ker x₀) hker hcok
  refine ⟨r, hr, ?_⟩
  intro R S _ _ _ _ hR hS f hf
  have : IsLocalization (Submonoid.powers (algebraMap B₀ (A ⊗[A₀] B₀) r)) R := hR
  exact bijective_of_isLocalization_map _ _ ψ'.toRingHom _ hbijr f hf

end HodgeAtoms
