module
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.ProjectiveCover.Surjection

public section

namespace HodgeAtoms.Stack
open scoped TensorProduct Pointwise

theorem coneSpecialization_liftFiber {R : Type} [CommRing R] (m : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] (y : (R ⧸ m) ⊗[R] M) :
    ∃ x : M, 1 ⊗ₜ[R] x = y := by
  let e := TensorProduct.quotTensorEquivQuotSMul M m
  obtain ⟨x,hx⟩ := (m • (⊤ : Submodule R M)).mkQ_surjective (e y)
  exact ⟨x,e.injective ((TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul m x).trans hx)⟩

theorem coneSpecialization_adjustFiber {R B C D : Type} [CommRing R]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D]
    (v : B →ₗ[R] D) (d : C →ₗ[R] D)
    (sur : ∀ y, ∃ z, v z - y ∈ LinearMap.range d)
    (hr : ∀ q : PrimeSpectrum R, Module.rankAtStalk B q = Module.rankAtStalk D q)
    (p : MaximalSpectrum R) :
    ∃ h : B →ₗ[R] C, ∀ y : D, ∃ z : B, v z + d (h z) - y ∈ p.asIdeal • (⊤ : Submodule R D) := by
  let m := p.asIdeal
  let := Ideal.Quotient.field m
  let k := R ⧸ m
  let V := v.baseChange k
  let L := LinearMap.range (d.baseChange k)
  have hs : Function.Surjective (L.mkQ.comp V) := by
    intro y
    obtain ⟨y,rfl⟩ := L.mkQ_surjective y
    obtain ⟨y,rfl⟩ := coneSpecialization_liftFiber m D y
    obtain ⟨z,c,hc⟩ := sur y
    refine ⟨1 ⊗ₜ[R] z, (Submodule.Quotient.eq L).mpr ⟨1 ⊗ₜ[R] c, ?_⟩⟩
    simp only [V, LinearMap.baseChange_tmul,hc,TensorProduct.tmul_sub]
  have he : Module.finrank k (k ⊗[R] B) = Module.finrank k (k ⊗[R] D) :=
    (Module.finrank_quotient_tensorProduct_eq_rankAtStalk B p).trans
      ((hr _).trans (Module.finrank_quotient_tensorProduct_eq_rankAtStalk D p).symm)
  let e := LinearEquiv.ofFinrankEq _ _ he
  have hl : IsFiniteLength k (k ⊗[R] B) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨θ,hθ⟩ := TauCeti.exists_linearEquiv_comp_eq_of_range_eq hl
    ((LinearMap.range_eq_top.mpr hs).trans
      (LinearMap.range_eq_top.mpr (show Function.Surjective (L.mkQ.comp e.toLinearMap) from
        L.mkQ_surjective.comp e.surjective)).symm)
  let a := θ.trans e
  let f := (a.toLinearMap - V).restrictScalars R ∘ₗ TensorProduct.mk R k B 1
  let g := TensorProduct.mk R k D 1 ∘ₗ d
  have hfg (z : B) : f z ∈ LinearMap.range g := by
    obtain ⟨c,hc⟩ := (Submodule.Quotient.eq L).mp (show L.mkQ (a (1 ⊗ₜ[R] z)) =
      L.mkQ (V (1 ⊗ₜ[R] z)) from LinearMap.congr_fun hθ _)
    obtain ⟨c,rfl⟩ := coneSpecialization_liftFiber m C c
    exact ⟨c, (LinearMap.baseChange_tmul d 1 c).symm.trans hc⟩
  obtain ⟨h,hh⟩ := Module.projective_lifting_property g.rangeRestrict
    (f.codRestrict _ hfg) (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  refine ⟨h,fun y => ?_⟩
  obtain ⟨b,hb⟩ := a.surjective (1 ⊗ₜ[R] y)
  obtain ⟨z,rfl⟩ := coneSpecialization_liftFiber m B b
  have hz : (1 : k) ⊗ₜ[R] d (h z) = a (1 ⊗ₜ[R] z) - V (1 ⊗ₜ[R] z) :=
    congrArg Subtype.val (LinearMap.congr_fun hh z)
  rw [hb,show V (1 ⊗ₜ[R] z) = 1 ⊗ₜ[R] v z from LinearMap.baseChange_tmul v 1 z] at hz
  refine ⟨z,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_add,hz,add_sub_cancel,sub_self,map_zero]

/-- A homotopy makes the negative arrow surjective on one basic neighbourhood. -/
theorem coneSpecialization_adjustLinear {R A B C D : Type} [CommRing R]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
    [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D]
    (δ : A →ₗ[R] B) (u : A →ₗ[R] C) (v : B →ₗ[R] D) (d : C →ₗ[R] D)
    (w : ∀ x, v (δ x) = d (u x))
    (hk : ∀ y, d y = 0 → ∃ x, δ x = 0 ∧ u x = y)
    (hi : ∀ z, v z ∈ LinearMap.range d → z ∈ LinearMap.range δ)
    (sur : ∀ y, ∃ z, v z - y ∈ LinearMap.range d)
    (hr : ∀ q : PrimeSpectrum R, Module.rankAtStalk B q = Module.rankAtStalk D q)
    (q : PrimeSpectrum R) :
    ∃ (h : B →ₗ[R] C) (r : R), r ∉ q.asIdeal ∧ ∀ y : C, ∃ x, u x + h (δ x) = r • y := by
  obtain ⟨m,hm,hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  obtain ⟨h,hh⟩ := coneSpecialization_adjustFiber v d sur hr ⟨m,hm⟩
  let N := LinearMap.range (v + d.comp h)
  have hs : (⊤ : Submodule R D) ≤ N ⊔ m • (⊤ : Submodule R D) := by
    intro y _
    obtain ⟨z,hz⟩ := hh y
    exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩,_,Submodule.neg_mem _ hz,by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, neg_sub, add_sub_cancel]⟩
  obtain ⟨r,hrm,hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := D)) le_rfl hs
  refine ⟨h,r,fun hrq => hm.ne_top ((Ideal.eq_top_iff_one m).mpr ?_),fun y => ?_⟩
  · simpa using m.sub_mem (hqm hrq) hrm
  obtain ⟨z,hz⟩ := hle (Submodule.smul_mem_pointwise_smul (d y) r ⊤ trivial)
  change v z + d (h z) = r • d y at hz
  have hv : d (r • y - h z) = v z := by rw [map_sub,map_smul,← hz,add_sub_cancel_right]
  obtain ⟨a,rfl⟩ := hi z ⟨_,hv⟩
  obtain ⟨b,hb,hu⟩ := hk (r • y - h (δ a) - u a) (by rw [map_sub,hv,w,sub_self])
  exact ⟨b + a,by rw [map_add, map_add,hb,zero_add,hu,sub_add_cancel,sub_add_cancel]⟩

end HodgeAtoms.Stack
