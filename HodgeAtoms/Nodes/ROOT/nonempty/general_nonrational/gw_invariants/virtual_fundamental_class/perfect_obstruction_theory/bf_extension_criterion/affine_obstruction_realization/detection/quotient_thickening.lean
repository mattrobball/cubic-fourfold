module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import StacksFrontier.AlgebraicGeometry.Thickenings.KernelGlobalSections
import StacksFrontier.Deformation.Artin.Versality.DiagonalFibreEffective
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
  (IsSquareZeroThickening isSquareZeroThickening_iff)

namespace HodgeAtoms.Stack

universe u

/-- Given a square-zero thickening `i : U ⟶ V` of affine schemes and an ideal `J` of
`Γ(V, ⊤)` contained in the kernel of `i.appTop`, the intermediate affine scheme
`Q = Spec (Γ(V, ⊤) ⧸ J)` factors `i` as `j ≫ k` with both `j : U ⟶ Q` and `k : Q ⟶ V`
square-zero thickenings and `ker k.appTop = J`. -/
theorem affineObstruction_quotientThickening {U V : Scheme.{u}}
    [IsAffine U] [IsAffine V]
    (i : U ⟶ V) (hi : IsSquareZeroThickening i)
    (J : Ideal Γ(V, ⊤)) (hJ : J ≤ RingHom.ker i.appTop.hom) :
    ∃ (Q : Scheme.{u}) (_ : IsAffine Q) (j : U ⟶ Q) (k : Q ⟶ V),
      j ≫ k = i ∧ IsSquareZeroThickening j ∧ IsSquareZeroThickening k ∧
        RingHom.ker k.appTop.hom = J := by
  have hi' : IsClosedImmersion i ∧ i.ker ^ 2 = 0 := (isSquareZeroThickening_iff i).mp hi
  have hci : IsClosedImmersion i := hi'.1
  have hsurj_i : Function.Surjective i.appTop :=
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  have hker_i : RingHom.ker i.appTop.hom ^ 2 = ⊥ := by
    refine Stacks.AlgebraicGeometry.Scheme.ker_appTop_pow_eq_bot i inferInstance ?_
    simpa using hi'.2
  have hmul_i : ∀ a b : Γ(V, ⊤),
      a ∈ RingHom.ker i.appTop.hom → b ∈ RingHom.ker i.appTop.hom → a * b = 0 := by
    intro a b ha hb
    have hmul : RingHom.ker i.appTop.hom * RingHom.ker i.appTop.hom = ⊥ := by
      simpa [pow_two] using hker_i
    have hmem : a * b ∈ (⊥ : Ideal Γ(V, ⊤)) := by
      rw [← hmul]
      exact Ideal.mul_mem_mul ha hb
    simpa using hmem
  let Rq : CommRingCat.{u} := CommRingCat.of (Γ(V, ⊤) ⧸ J)
  let qRing : Γ(V, ⊤) ⟶ Rq := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hJ0 : ∀ a ∈ J, i.appTop.hom a = 0 := fun a ha => RingHom.mem_ker.mp (hJ ha)
  let pRing : Rq ⟶ Γ(U, ⊤) := CommRingCat.ofHom (Ideal.Quotient.lift J i.appTop.hom hJ0)
  have hqp : qRing ≫ pRing = i.appTop := by
    apply CommRingCat.hom_ext
    ext a
    exact Ideal.Quotient.lift_mk (I := J) (f := i.appTop.hom) hJ0
  let Q : Scheme.{u} := Spec Rq
  let j : U ⟶ Q := U.isoSpec.hom ≫ Spec.map pRing
  let k : Q ⟶ V := Spec.map qRing ≫ V.isoSpec.inv
  have hjk : j ≫ k = i := by
    calc
      j ≫ k = U.isoSpec.hom ≫ (Spec.map pRing ≫ Spec.map qRing) ≫ V.isoSpec.inv := by
        simp only [j, k, Category.assoc]
      _ = U.isoSpec.hom ≫ Spec.map (qRing ≫ pRing) ≫ V.isoSpec.inv := by
        rw [← Spec.map_comp]
      _ = U.toSpecΓ ≫ Spec.map i.appTop ≫ V.isoSpec.inv := by
        rw [hqp, Scheme.isoSpec_hom]
      _ = i := Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv i
  have hk_app : k.appTop = qRing ≫ (Scheme.ΓSpecIso Rq).inv := by
    calc
      k.appTop = V.isoSpec.inv.appTop ≫ (Spec.map qRing).appTop :=
        Scheme.Hom.comp_appTop (Spec.map qRing) V.isoSpec.inv
      _ = (Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫ (Spec.map qRing).appTop := by
        rw [Scheme.isoSpec_inv_appTop]
      _ = (Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫
            ((Spec.map qRing).appTop ≫ (Scheme.ΓSpecIso Rq).hom) ≫ (Scheme.ΓSpecIso Rq).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫
            ((Scheme.ΓSpecIso Γ(V, ⊤)).hom ≫ qRing) ≫ (Scheme.ΓSpecIso Rq).inv := by
        rw [Scheme.ΓSpecIso_naturality]
      _ = qRing ≫ (Scheme.ΓSpecIso Rq).inv := by
        rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hk_app_apply : ∀ a : Γ(V, ⊤),
      k.appTop.hom a = (Scheme.ΓSpecIso Rq).inv.hom (Ideal.Quotient.mk J a) := by
    intro a
    rw [hk_app, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  have hk_ker : RingHom.ker k.appTop.hom = J := by
    ext a
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, hk_app_apply]
    constructor
    · intro h0
      have h1 := congrArg (fun y => (Scheme.ΓSpecIso Rq).hom.hom y) h0
      have hid : (Scheme.ΓSpecIso Rq).hom.hom ((Scheme.ΓSpecIso Rq).inv.hom
          (Ideal.Quotient.mk J a)) = Ideal.Quotient.mk J a := by
        have hcomp := congrArg (fun f : Rq ⟶ Rq => f.hom (Ideal.Quotient.mk J a))
          (Scheme.ΓSpecIso Rq).inv_hom_id
        simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
          RingHom.id_apply] using hcomp
      rw [hid, map_zero] at h1
      exact h1
    · intro h0
      rw [h0, map_zero]
  have hsurj_k : Function.Surjective k.appTop := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := J) ((Scheme.ΓSpecIso Rq).hom y)
    refine ⟨a, ?_⟩
    change k.appTop.hom a = y
    rw [hk_app_apply, ha]
    change (Scheme.ΓSpecIso Rq).inv ((Scheme.ΓSpecIso Rq).hom y) = y
    simp
  have hker_k : RingHom.ker k.appTop.hom ^ 2 = ⊥ := by
    rw [hk_ker, pow_two]
    apply le_antisymm _ bot_le
    rw [Ideal.mul_le]
    intro a ha b hb
    exact Ideal.mem_bot.mpr (hmul_i a b (hJ ha) (hJ hb))
  have hfirst_k : Stacks.Thickenings.IsFirstOrderThickening k :=
    Stacks.Deformation.Artin.isFirstOrderThickening_of_appTop k hsurj_k hker_k
  have hsq_k : IsSquareZeroThickening k :=
    (isSquareZeroThickening_iff k).mpr ⟨hfirst_k.1, by simpa using hfirst_k.2⟩
  have hkj_app : k.appTop ≫ j.appTop = i.appTop := by
    rw [← Scheme.Hom.comp_appTop, hjk]
  have hsurj_j : Function.Surjective j.appTop := by
    intro u
    obtain ⟨a, ha⟩ := hsurj_i u
    refine ⟨k.appTop a, ?_⟩
    have h := congrArg (fun f : Γ(V, ⊤) ⟶ Γ(U, ⊤) => f a) hkj_app
    simpa [ha] using h
  have hker_j : RingHom.ker j.appTop.hom ^ 2 = ⊥ := by
    rw [pow_two]
    apply le_antisymm _ bot_le
    rw [Ideal.mul_le]
    intro r hr s hs
    obtain ⟨a, rfl⟩ := hsurj_k r
    obtain ⟨b, rfl⟩ := hsurj_k s
    have ha : a ∈ RingHom.ker i.appTop.hom := by
      rw [RingHom.mem_ker]
      have h := congrArg (fun f : Γ(V, ⊤) ⟶ Γ(U, ⊤) => f.hom a) hkj_app
      rw [← h, CommRingCat.hom_comp, RingHom.comp_apply]
      exact RingHom.mem_ker.mp hr
    have hb : b ∈ RingHom.ker i.appTop.hom := by
      rw [RingHom.mem_ker]
      have h := congrArg (fun f : Γ(V, ⊤) ⟶ Γ(U, ⊤) => f.hom b) hkj_app
      rw [← h, CommRingCat.hom_comp, RingHom.comp_apply]
      exact RingHom.mem_ker.mp hs
    have hab : a * b = 0 := hmul_i a b ha hb
    rw [Ideal.mem_bot]
    change k.appTop.hom a * k.appTop.hom b = 0
    rw [← map_mul, hab, map_zero]
  have hfirst_j : Stacks.Thickenings.IsFirstOrderThickening j :=
    Stacks.Deformation.Artin.isFirstOrderThickening_of_appTop j hsurj_j hker_j
  have hsq_j : IsSquareZeroThickening j :=
    (isSquareZeroThickening_iff j).mpr ⟨hfirst_j.1, by simpa using hfirst_j.2⟩
  exact ⟨Q, inferInstance, j, k, hjk, hsq_j, hsq_k, hk_ker⟩

end HodgeAtoms.Stack
