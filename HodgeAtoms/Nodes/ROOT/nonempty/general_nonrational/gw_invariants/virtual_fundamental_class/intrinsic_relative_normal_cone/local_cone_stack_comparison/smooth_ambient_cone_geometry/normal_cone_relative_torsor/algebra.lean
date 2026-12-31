module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.RingTheory.Kaehler.Conormal

public noncomputable section

open TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

/-- If `A → C` and `B → C'` are surjective and `C → C'` is formally étale, then an element
`j` of the kernel of `B → C'` whose class `1 ⊗ D j` vanishes in `C' ⊗[B] Ω[B/A]`
lies in `J² + I B`. -/
theorem mem_sq_sup_map_of_tmul_D_eq_zero
    {A B C C' : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing C']
    [Algebra A B] [Algebra A C] [Algebra B C'] [Algebra C C']
    [Algebra A C'] [IsScalarTower A B C'] [IsScalarTower A C C']
    (hC : Function.Surjective (algebraMap A C))
    (hB : Function.Surjective (algebraMap B C'))
    [Algebra.FormallyEtale C C']
    (j : B) (hj : algebraMap B C' j = 0)
    (h : (1 : C') ⊗ₜ[B] KaehlerDifferential.D A B j = 0) :
    j ∈ RingHom.ker (algebraMap B C') ^ 2 ⊔
      (RingHom.ker (algebraMap A C)).map (algebraMap A B) := by
  classical
  let P0 := C ⊗[A] B
  let fC : C →ₐ[A] C' := IsScalarTower.toAlgHom A C C'
  let gB : B →ₐ[A] C' := IsScalarTower.toAlgHom A B C'
  let π : P0 →ₐ[A] C' :=
    Algebra.TensorProduct.lift fC gB (fun x y => Commute.all (fC x) (gB y))
  letI : Algebra P0 C' := π.toRingHom.toAlgebra
  letI : Algebra B P0 :=
    (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B)).toRingHom.toAlgebra
  have hB_apply (b : B) :
      algebraMap B P0 b =
        Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) b := rfl
  have hC_P0 : IsScalarTower A C P0 := by
    refine IsScalarTower.of_algebraMap_eq (R := A) (S := C) (A := P0) fun a => ?_
    rw [Algebra.TensorProduct.algebraMap_apply']
    change (1 : C) ⊗ₜ[A] algebraMap A B a =
      algebraMap A C a ⊗ₜ[A] (1 : B)
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := A) (A := C) (B := B) a).symm
  have hAB_P0 : IsScalarTower A B P0 := by
    refine IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := P0) fun a => ?_
    rw [Algebra.TensorProduct.algebraMap_apply']
    change (1 : C) ⊗ₜ[A] algebraMap A B a = algebraMap B P0 (algebraMap A B a)
    rw [hB_apply, Algebra.TensorProduct.includeRight_apply]
  have hπ_tmul (c : C) (b : B) : π (c ⊗ₜ[A] b) = fC c * gB b := by
    change (Algebra.TensorProduct.lift fC gB (fun x y => Commute.all (fC x) (gB y)))
      (c ⊗ₜ[A] b) = fC c * gB b
    exact Algebra.TensorProduct.lift_tmul _ _ _ c b
  have hπ_includeRight (b : B) :
      π (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) b) =
        algebraMap B C' b := by
    rw [Algebra.TensorProduct.includeRight_apply]
    have h1 : π (1 ⊗ₜ[A] b) = fC 1 * gB b := hπ_tmul 1 b
    rw [h1]
    simp [gB]
  have hCP0C' : IsScalarTower C P0 C' := by
    refine IsScalarTower.of_algebraMap_eq (R := C) (S := P0) (A := C') fun c => ?_
    change algebraMap C C' c = π (algebraMap C P0 c)
    have hc : algebraMap C P0 c = Algebra.TensorProduct.includeLeft
        (R := A) (S := C) (A := C) (B := B) c := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      rfl
    rw [hc, Algebra.TensorProduct.includeLeft_apply]
    have h1 : π (c ⊗ₜ[A] (1 : B)) = fC c * gB 1 := hπ_tmul c 1
    rw [h1]
    simp [fC, gB]
  have hsurj : Function.Surjective (algebraMap P0 C') := by
    intro y
    obtain ⟨b, rfl⟩ := hB y
    refine ⟨Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) b, ?_⟩
    exact hπ_includeRight b
  let x : P0 := Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) j
  have hxK : x ∈ RingHom.ker (algebraMap P0 C') := by
    change algebraMap P0 C' x = 0
    exact (hπ_includeRight j).trans hj
  have hker_eq :
      KaehlerDifferential.kerCotangentToTensor C P0 C'
        (Ideal.toCotangent (RingHom.ker (algebraMap P0 C')) ⟨x, hxK⟩) = 0 := by
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    let T := C' ⊗[P0] KaehlerDifferential C P0
    let f : C' →+ (KaehlerDifferential A B →+ T) :=
      { toFun := fun c =>
          { toFun := fun ω =>
              c ⊗ₜ[P0] KaehlerDifferential.map A C B P0 ω
            map_zero' := by simp
            map_add' := by
              intro ω₁ ω₂
              rw [map_add, TensorProduct.tmul_add] }
        map_zero' := by
          ext ω
          simp
        map_add' := by
          intro c₁ c₂
          ext ω
          exact TensorProduct.add_tmul c₁ c₂ _ }
    have hπr (r : B) : π (algebraMap B P0 r) = algebraMap B C' r := by
      rw [hB_apply]
      exact hπ_includeRight r
    have hbal : ∀ (r : B) (c : C') (ω : KaehlerDifferential A B),
        f (r • c) ω = f c (r • ω) := by
      intro r c ω
      show (r • c) ⊗ₜ[P0] KaehlerDifferential.map A C B P0 ω =
        c ⊗ₜ[P0] KaehlerDifferential.map A C B P0 (r • ω)
      have hmap : KaehlerDifferential.map A C B P0 (r • ω) =
          (algebraMap B P0 r) • KaehlerDifferential.map A C B P0 ω := by
        rw [map_smul]
        rfl
      rw [hmap]
      have hrc : r • c = algebraMap B P0 r • c := by
        rw [Algebra.smul_def (R := B) (A := C') r c]
        rw [show algebraMap B C' r = π (algebraMap B P0 r) from (hπr r).symm]
        rfl
      rw [hrc]
      exact TensorProduct.smul_tmul (R := P0) (R' := P0) (algebraMap B P0 r) c _
    let Φ : C' ⊗[B] KaehlerDifferential A B →+ T :=
      TensorProduct.liftAddHom f hbal
    have hΦ : Φ ((1 : C') ⊗ₜ[B] KaehlerDifferential.D A B j) =
        (1 : C') ⊗ₜ[P0] KaehlerDifferential.D C P0 x := by
      rw [show Φ ((1 : C') ⊗ₜ[B] KaehlerDifferential.D A B j) =
        f 1 (KaehlerDifferential.D A B j) from
        TensorProduct.liftAddHom_tmul f hbal 1 _]
      show (1 : C') ⊗ₜ[P0] KaehlerDifferential.map A C B P0
          (KaehlerDifferential.D A B j) = _
      rw [KaehlerDifferential.map_D]
      have hx_eq : algebraMap B P0 j = x := by
        rw [hB_apply]
      rw [hx_eq]
    rw [← hΦ, h]
    exact Φ.map_zero
  have hzero : Ideal.toCotangent (RingHom.ker (algebraMap P0 C')) ⟨x, hxK⟩ = 0 := by
    refine (KaehlerDifferential.kerCotangentToTensor_bijective_of_formallyEtale
      (R := C) (P := P0) (S := C') hsurj).1 ?_
    rw [hker_eq, map_zero]
  have hxK2 : x ∈ RingHom.ker (algebraMap P0 C') ^ 2 :=
    (Ideal.toCotangent_eq_zero (RingHom.ker (algebraMap P0 C')) ⟨x, hxK⟩).mp hzero
  let I0 : Ideal A := RingHom.ker (algebraMap A C)
  let IB : Ideal B := I0.map (algebraMap A B)
  let J : Ideal B := RingHom.ker (algebraMap B C')
  let Kb : Ideal B := J ^ 2 ⊔ IB
  let R0 := B ⧸ Kb
  have hC' : Function.Surjective (Algebra.ofId A C : A → C) := hC
  have hkerle : RingHom.ker (Algebra.ofId A C).toRingHom ≤
      RingHom.ker (Algebra.ofId A R0).toRingHom := by
    intro a ha
    have haC : algebraMap A C a = 0 := by simpa using ha
    show algebraMap A R0 a = 0
    change Ideal.Quotient.mk Kb (algebraMap A B a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem (algebraMap A B) haC))
  let fC' : C →ₐ[A] R0 :=
    AlgHom.liftOfSurjective (Algebra.ofId A C) hC' (Algebra.ofId A R0) hkerle
  let gB' : B →ₐ[A] R0 := Ideal.Quotient.mkₐ A Kb
  let σ : P0 →ₐ[A] R0 :=
    Algebra.TensorProduct.lift fC' gB' (fun x y => Commute.all (fC' x) (gB' y))
  have hgB'_apply (b : B) : gB' b = Ideal.Quotient.mk Kb b := rfl
  have hfC'_apply (a : A) :
      fC' (algebraMap A C a) = Ideal.Quotient.mk Kb (algebraMap A B a) := by
    have hcomp := AlgHom.liftOfSurjective_comp (Algebra.ofId A C) hC'
      (Algebra.ofId A R0) hkerle
    have hval : fC' (Algebra.ofId A C a) = Algebra.ofId A R0 a := by
      simpa using congrArg (fun f : A →ₐ[A] R0 => f a) hcomp
    change fC' (algebraMap A C a) = _
    rw [show algebraMap A C a = (Algebra.ofId A C) a from rfl, hval]
    show algebraMap A R0 a = Ideal.Quotient.mk Kb (algebraMap A B a)
    exact (Ideal.Quotient.mk_algebraMap (R₁ := A) (A := B) (I := Kb) a).symm
  have hkey : ∀ y : P0, ∃ β : B,
      algebraMap P0 C' y = algebraMap B C' β ∧ σ y = Ideal.Quotient.mk Kb β := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c b =>
      obtain ⟨a, ha⟩ := hC c
      refine ⟨algebraMap A B a * b, ?_, ?_⟩
      · rw [← ha]
        change π (algebraMap A C a ⊗ₜ[A] b) = algebraMap B C' (algebraMap A B a * b)
        rw [hπ_tmul, map_mul]
        have hfc : fC (algebraMap A C a) = algebraMap A C' a := by
          simp [fC]
        have hgb : gB b = algebraMap B C' b := rfl
        rw [hfc, hgb, IsScalarTower.algebraMap_apply A B C' a]
      · rw [← ha]
        change σ (algebraMap A C a ⊗ₜ[A] b) =
          Ideal.Quotient.mk Kb (algebraMap A B a * b)
        have hσ : σ (algebraMap A C a ⊗ₜ[A] b) =
            fC' (algebraMap A C a) * gB' b := by
          change (Algebra.TensorProduct.lift fC' gB' _) (algebraMap A C a ⊗ₜ[A] b) = _
          exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
        rw [hσ, hfC'_apply, hgB'_apply, ← map_mul]
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨β₁, hπ₁, hσ₁⟩ := ih₁
      obtain ⟨β₂, hπ₂, hσ₂⟩ := ih₂
      refine ⟨β₁ + β₂, ?_, ?_⟩
      · rw [map_add, hπ₁, hπ₂, map_add]
      · rw [map_add, hσ₁, hσ₂, map_add]
  have hσx_zero : σ x = 0 := by
    have hmul : ∀ a ∈ RingHom.ker (algebraMap P0 C'),
        ∀ b ∈ RingHom.ker (algebraMap P0 C'), σ (a * b) = 0 := by
      intro a ha b hb
      obtain ⟨βa, hπa, hσa⟩ := hkey a
      obtain ⟨βb, hπb, hσb⟩ := hkey b
      have ha' : algebraMap P0 C' a = 0 := by simpa using ha
      have hb' : algebraMap P0 C' b = 0 := by simpa using hb
      have hβaJ : βa ∈ J := by
        change algebraMap B C' βa = 0
        rw [← hπa]
        exact ha'
      have hβbJ : βb ∈ J := by
        change algebraMap B C' βb = 0
        rw [← hπb]
        exact hb'
      rw [map_mul, hσa, hσb, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_sup_left ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hβaJ hβbJ
    have hmul_le : RingHom.ker (algebraMap P0 C') * RingHom.ker (algebraMap P0 C') ≤
        RingHom.ker σ.toRingHom := by
      rw [Ideal.mul_le]
      exact hmul
    have hx' : x ∈ RingHom.ker (algebraMap P0 C') * RingHom.ker (algebraMap P0 C') := by
      rw [← pow_two]
      exact hxK2
    have hmem : x ∈ RingHom.ker σ.toRingHom := hmul_le hx'
    simpa using hmem
  have hσx_eq : σ x = Ideal.Quotient.mk Kb j := by
    change σ (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) j) =
      Ideal.Quotient.mk Kb j
    have hσ : σ (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) j) =
        gB' j := by
      change (Algebra.TensorProduct.lift fC' gB' _)
        (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B) j) = _
      rw [Algebra.TensorProduct.includeRight_apply]
      rw [Algebra.TensorProduct.lift_tmul (R := A) (S := A) (A := C) (B := B) (C := R0)
        fC' gB' (fun x y => Commute.all (fC' x) (gB' y)) (1 : C) j]
      simp
    rw [hσ, hgB'_apply]
  have hj_zero : Ideal.Quotient.mk Kb j = 0 := hσx_eq.symm.trans hσx_zero
  exact Ideal.Quotient.eq_zero_iff_mem.mp hj_zero

/-- Generation of `C' ⊗[B] Ω[B/A]` by classes of elements of the kernel of `B → C'`
when `C → C'` is formally étale. -/
theorem exists_ker_tmul_D_eq
    {A B C C' : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing C']
    [Algebra A B] [Algebra A C] [Algebra B C'] [Algebra C C']
    [Algebra A C'] [IsScalarTower A B C'] [IsScalarTower A C C']
    (hC : Function.Surjective (algebraMap A C))
    (hB : Function.Surjective (algebraMap B C'))
    [Algebra.FormallyEtale C C']
    (y : C' ⊗[B] KaehlerDifferential A B) :
    ∃ j : B, algebraMap B C' j = 0 ∧
      (1 : C') ⊗ₜ[B] KaehlerDifferential.D A B j = y := by
  haveI : Algebra.FormallyUnramified A C :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId A C) hC
  haveI : Algebra.FormallyUnramified A C' :=
    Algebra.FormallyUnramified.comp (R := A) (A := C) (B := C')
  have hSub : Subsingleton (KaehlerDifferential A C') :=
    (Algebra.formallyUnramified_iff A C').mp inferInstance
  have hzero : KaehlerDifferential.mapBaseChange A B C' = 0 :=
    LinearMap.ext fun z => Subsingleton.elim _ _
  have hexact := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
    (R := A) (A := B) (B := C') hB
  obtain ⟨z, hz⟩ := (hexact y).1 (by rw [hzero]; rfl)
  obtain ⟨j, hj⟩ := Ideal.toCotangent_surjective (RingHom.ker (algebraMap B C')) z
  refine ⟨j, j.property, ?_⟩
  rw [← hz, ← hj, KaehlerDifferential.kerCotangentToTensor_toCotangent]

end HodgeAtoms
