module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.Basic

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Module
import StacksFrontier.RingTheory.Koszul.TorComparison.Determinant

public section

namespace HodgeAtoms

universe u

/-- Localize a `B`-linear functional `φ : P →ₗ[B] B` along a localization `S` of `A` to a
`Bg`-linear functional on `Pg = Shrink (LocalizedModule S P)`, where `B = A ⧸ I` and
`Bg = Ag ⧸ Ig`. -/
@[blueprint "weakly_regular_top_ext_dual_loc"]
theorem weaklyRegularTopExtDualLoc
    {A : Type u} [CommRing A] {c : ℕ} (I : Ideal A) (S : Submonoid A)
    (Ig : Ideal (Localization S)) (hle : I ≤ Ig.comap (algebraMap A (Localization S)))
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    (hP : Module.IsTorsionBySet (Localization S) (Shrink.{u} (LocalizedModule S P)) Ig)
    (bf : Module.Basis (Fin c) (A ⧸ I) I.Cotangent)
    (bg : Module.Basis (Fin c) (Localization S ⧸ Ig) Ig.Cotangent)
    (hbg : ∀ i, bg i = Ideal.mapCotangent I Ig (Algebra.ofId A (Localization S)) hle (bf i))
    (φ : P →ₗ[A ⧸ I] (A ⧸ I))
    (ω : (⋀[A ⧸ I]^c I.Cotangent) →ₗ[A ⧸ I] (A ⧸ I)) :
    let Ag := Localization S
    let B := A ⧸ I
    let Bg := Ag ⧸ Ig
    let Pg := Shrink.{u} (LocalizedModule S P)
    letI : Module Bg Pg := Module.IsTorsionBySet.module hP
    let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
    let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
      Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
    ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
      (∀ p : P, φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
          (LocalizedModule.mk p (1 : S))) = qB (φ p)) ∧
      (∀ m : Fin c → I.Cotangent,
        ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
          qB (ω (exteriorPower.ιMulti B c m))) ∧
      (ωg (exteriorPower.ιMulti Bg c bg) = qB (ω (exteriorPower.ιMulti B c bf))) := by
  let Ag := Localization S
  let B := A ⧸ I
  let Bg := Ag ⧸ Ig
  let Pg := Shrink.{u} (LocalizedModule S P)
  let : Module Bg Pg := Module.IsTorsionBySet.module hP
  let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
  let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
    Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
  -- 1. Build `φg : Pg →ₗ[Bg] Bg` from `qB ∘ φ : P →ₗ[A] Bg`.
  have hqB_alg (a : A) : qB (Ideal.Quotient.mk I a) = Ideal.Quotient.mk Ig (algebraMap A Ag a) :=
    rfl
  let fA : P →ₗ[A] Bg :=
    { toFun := fun p => qB (φ p)
      map_add' := fun p₁ p₂ => by simp [map_add]
      map_smul' := fun a p => by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul B a p, map_smul, smul_eq_mul,
          map_mul, Ideal.Quotient.algebraMap_eq, hqB_alg,
          ← IsScalarTower.algebraMap_smul Ag a (qB (φ p)),
          ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def] }
  have hBg_unit : ∀ s : S, IsUnit (algebraMap A (Module.End A Bg) s) := by
    have : IsLocalizedModule S (LinearMap.id : Bg →ₗ[A] Bg) := isLocalizedModule_id S Bg Ag
    exact IsLocalizedModule.map_units (f := (LinearMap.id : Bg →ₗ[A] Bg))
  let φloc : LocalizedModule S P →ₗ[Ag] Bg :=
    (IsLocalizedModule.lift S (LocalizedModule.mkLinearMap S P) fA
      hBg_unit).extendScalarsOfIsLocalization S Ag
  let φgA : Pg →ₗ[Ag] Bg := φloc.comp (Shrink.linearEquiv Ag (LocalizedModule S P)).toLinearMap
  have hφg_mk (p : P) :
      φgA ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm (LocalizedModule.mk p (1 : S))) =
        qB (φ p) := by
    simp only [φgA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change IsLocalizedModule.lift S (LocalizedModule.mkLinearMap S P) fA hBg_unit
      (LocalizedModule.mkLinearMap S P p) = qB (φ p)
    exact IsLocalizedModule.lift_apply S (LocalizedModule.mkLinearMap S P) fA hBg_unit p
  let φg : Pg →ₗ[Bg] Bg :=
    { toFun := φgA
      map_add' := φgA.map_add
      map_smul' := fun b x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact φgA.map_smul r x }
  -- 2. Build `ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg`.
  let topS : Set.powersetCard (Fin c) c :=
    ⟨Finset.univ, by
      rw [Set.powersetCard.mem_iff]
      simp [Finset.card_univ, Fintype.card_fin]⟩
  let ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg :=
    qB (ω (exteriorPower.ιMulti B c bf)) • exteriorPower.ιMultiDual Bg c bg topS
  have hcot_smul (b : B) (x : I.Cotangent) : cot (b • x) = qB b • cot x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hqB_alg, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul, map_smul,
      ← Ideal.Quotient.algebraMap_eq,
      IsScalarTower.algebraMap_smul Bg (algebraMap A Ag a) (cot x),
      IsScalarTower.algebraMap_smul Ag a (cot x)]
  have hfinsupp_sum (s : Finset (Fin c)) (g : Fin c → Fin c →₀ Bg) (j : Fin c) :
      (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha]
  have hbg_coord (x : I.Cotangent) (j : Fin c) : bg.repr (cot x) j = qB (bf.repr x j) := by
    have hx : x = ∑ i : Fin c, bf.repr x i • bf i := (bf.sum_repr x).symm
    have hcot_bf (i : Fin c) : cot (bf i) = bg i := (hbg i).symm
    conv_lhs => rw [hx]
    rw [map_sum, map_sum, hfinsupp_sum]
    simp [hcot_smul, hcot_bf, Finsupp.single_apply]
  have hωg_bg : ωg (exteriorPower.ιMulti Bg c bg) = qB (ω (exteriorPower.ιMulti B c bf)) := by
    rw [LinearMap.smul_apply, Stacks.exteriorPower.ιMultiDual_top_ιMulti, bg.det_self, smul_eq_mul, mul_one]
  have hωg_m (m : Fin c → I.Cotangent) :
      ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
        qB (ω (exteriorPower.ιMulti B c m)) := by
    have hdet_g : bg.det (fun i => cot (m i)) = qB (bf.det m) := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
      congr 1; ext i j
      exact hbg_coord (m j) i
    have hω_m : ω (exteriorPower.ιMulti B c m) = bf.det m * ω (exteriorPower.ιMulti B c bf) := by
      have hm : exteriorPower.ιMulti B c m = bf.det m • exteriorPower.ιMulti B c bf := by
        apply Stacks.exteriorPower.ιMultiDual_top_injective bf topS
        rw [map_smul, Stacks.exteriorPower.ιMultiDual_top_ιMulti, Stacks.exteriorPower.ιMultiDual_top_ιMulti,
          bf.det_self, smul_eq_mul, mul_one]
      rw [hm, map_smul, smul_eq_mul]
    rw [LinearMap.smul_apply, Stacks.exteriorPower.ιMultiDual_top_ιMulti, hdet_g, hω_m,
      map_mul, smul_eq_mul, mul_comm]
  exact ⟨φg, ωg, hφg_mk, hωg_m, hωg_bg⟩

end HodgeAtoms
