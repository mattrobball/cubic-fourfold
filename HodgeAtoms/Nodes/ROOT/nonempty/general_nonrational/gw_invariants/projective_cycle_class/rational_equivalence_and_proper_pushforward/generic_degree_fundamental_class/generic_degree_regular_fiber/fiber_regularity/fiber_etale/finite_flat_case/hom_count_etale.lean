module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.Pi
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- A finite-dimensional commutative algebra over a field with as many algebra homomorphisms
into an extension field as its dimension is étale over the base field. -/
@[blueprint "finite_algebra_hom_count_etale"]
theorem finite_algebra_hom_count_etale
    (K L R : Type*) [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Module.Finite K R]
    (h : Nat.card (R →ₐ[K] L) = Module.finrank K R) :
    RingHom.Etale (algebraMap K R) := by
  classical
  set S := L ⊗[K] R with hS
  -- dimension and count of homomorphisms of the base change
  have hdimS : Module.finrank L S = Module.finrank K R := Module.finrank_baseChange ..
  have hcardS : Nat.card (S →ₐ[L] L) = Module.finrank K R := by
    have hc := (Nat.card_congr (AlgHom.liftEquiv K L R L)).symm.trans h
    simpa [hS] using hc
  -- the type of homomorphisms is finite
  have hfine : Finite (S →ₐ[L] L) := by
    by_cases he0 : Module.finrank K R = 0
    · -- then `S` is the zero ring, which admits no homomorphism into the field `L`
      have hS0 : Subsingleton S := by
        rw [← hdimS] at he0
        exact Module.finrank_zero_iff.mp he0
      have hEmpty : IsEmpty (S →ₐ[L] L) := by
        constructor
        intro f
        have h01 : (0 : S) = (1 : S) := Subsingleton.elim (α := S) 0 1
        exact zero_ne_one (α := L) (by
          rw [← map_zero f, ← map_one f, h01])
      exact Finite.intro (Equiv.equivOfIsEmpty _ (Fin 0))
    · exact Nat.finite_of_card_ne_zero (by rw [hcardS]; exact fun hh ↦ he0 hh)
  haveI : Fintype (S →ₐ[L] L) := Fintype.ofFinite (S →ₐ[L] L)
  have hcardι : Fintype.card (S →ₐ[L] L) = Module.finrank K R := by
    rw [Nat.card_eq_fintype_card] at hcardS
    exact hcardS
  -- the evaluation homomorphism into the product of copies of `L`
  set ev : S →ₐ[L] ((S →ₐ[L] L) → L) :=
    AlgHom.pi (fun i : S →ₐ[L] L => i) with hev
  have hsurj : Function.Surjective ev := by
    have hli : LinearIndependent L
        (AlgHom.toLinearMap : (S →ₐ[L] L) → (S →ₗ[L] L)) :=
      linearIndependent_algHom_toLinearMap L S L
    intro w
    by_contra hw
    have hW : LinearMap.range ev.toLinearMap < ⊤ := by
      refine lt_of_le_of_ne le_top (fun htop ↦ hw ?_)
      have hw' : w ∈ LinearMap.range ev.toLinearMap := by
        rw [htop]
        exact Submodule.mem_top
      exact (LinearMap.mem_range).mp hw'
    obtain ⟨lam, hlam0, hlam⟩ :=
      (LinearMap.range ev.toLinearMap).exists_dual_map_eq_bot_of_lt_top hW
        (inferInstance : Module.Projective L (((S →ₐ[L] L) → L) ⧸ LinearMap.range ev.toLinearMap))
    have hvanish : ∀ s : S, lam (ev s) = 0 := by
      intro s
      have h2 : lam (ev s) ∈ Submodule.map lam (LinearMap.range ev.toLinearMap) :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ s)
      rw [hlam] at h2
      exact (Submodule.mem_bot L).mp h2
    -- expand `lam` on the standard basis and use independence
    have hcoef : ∀ i : S →ₐ[L] L, lam (fun j => if i = j then (1 : L) else 0) = 0 := by
      have hzero : ∑ j : S →ₐ[L] L, lam (fun k => if j = k then (1 : L) else 0) •
          (AlgHom.toLinearMap j) = 0 := by
        apply LinearMap.ext
        intro s
        have h1 := LinearMap.pi_apply_eq_sum_univ lam (ev s)
        rw [hvanish s] at h1
        calc (∑ j : S →ₐ[L] L, lam (fun k => if j = k then (1 : L) else 0) •
                (AlgHom.toLinearMap j)) s
            = ∑ j : S →ₐ[L] L, lam (fun k => if j = k then (1 : L) else 0) •
                (AlgHom.toLinearMap j) s := by
              simp only [LinearMap.sum_apply, LinearMap.smul_apply]
          _ = ∑ j : S →ₐ[L] L, (ev s) j • lam (fun k => if j = k then (1 : L) else 0) := by
              refine Finset.sum_congr rfl (fun j _ ↦ ?_)
              simp only [AlgHom.toLinearMap_apply, hev, AlgHom.pi_apply]
              exact mul_comm _ _
          _ = 0 := h1.symm
      have hlin := (linearIndependent_iff'.mp hli Finset.univ
        (fun j ↦ lam (fun k => if j = k then (1 : L) else 0)) hzero)
      intro i
      exact hlin i (Finset.mem_univ i)
    exact hlam0 (LinearMap.ext (fun x => by
      have hx := LinearMap.pi_apply_eq_sum_univ lam x
      rw [hx]
      simp [hcoef]))
  -- the evaluation homomorphism is an algebra isomorphism
  have hdims : Module.finrank L S = Fintype.card (S →ₐ[L] L) := by
    rw [hdimS, hcardι]
  have hpi : Module.finrank L ((S →ₐ[L] L) → L) = Fintype.card (S →ₐ[L] L) := by
    rw [Module.finrank_pi]
  have hfinEq : Module.finrank L S = Module.finrank L ((S →ₐ[L] L) → L) := by
    rw [hdims, hpi]
  have hinj : Function.Injective ev := by
    show Function.Injective ev.toLinearMap
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinEq]
    exact hsurj
  set evE : S ≃ₐ[L] ((S →ₐ[L] L) → L) := AlgEquiv.ofBijective ev ⟨hinj, hsurj⟩ with hevE
  -- `S` is formally unramified over `L`
  haveI hess : Algebra.EssFiniteType L S := by
    have : Algebra.FiniteType L S := inferInstance
    infer_instance
  haveI hFE : Algebra.FormallyEtale L S := by
    rw [Algebra.FormallyEtale.iff_of_equiv evE, Algebra.FormallyEtale.pi_iff]
    intro i
    infer_instance
  have hFUS : Algebra.FormallyUnramified L S := inferInstance
  -- descend to `Ω[R⁄K] = 0`
  have hΩR : Subsingleton Ω[R⁄K] := by
    letI : Algebra R (L ⊗[K] R) := Algebra.TensorProduct.rightAlgebra
    have e := KaehlerDifferential.tensorKaehlerEquivBase K L R (L ⊗[K] R)
    have hLΩ : Subsingleton (L ⊗[K] Ω[R⁄K]) :=
      ⟨fun a b ↦ e.injective (Subsingleton.elim (e a) (e b))⟩
    refine ⟨fun a b ↦ ?_⟩
    have h1 : (TensorProduct.mk K L Ω[R⁄K]) 1 a = (TensorProduct.mk K L Ω[R⁄K]) 1 b :=
      Subsingleton.elim _ _
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (M := Ω[R⁄K]) h1
  -- conclude
  have hFU : Algebra.FormallyUnramified K R := by
    rw [Algebra.formallyUnramified_iff]
    exact hΩR
  rw [RingHom.Etale.iff_flat_and_formallyUnramified, RingHom.formallyUnramified_algebraMap,
    RingHom.flat_algebraMap_iff, RingHom.finitePresentation_algebraMap]
  refine ⟨inferInstance, hFU, ?_⟩
  haveI : IsNoetherianRing K := inferInstance
  have hft : Algebra.FiniteType K R := inferInstance
  exact Algebra.FinitePresentation.of_finiteType.mp hft

end HodgeAtoms
