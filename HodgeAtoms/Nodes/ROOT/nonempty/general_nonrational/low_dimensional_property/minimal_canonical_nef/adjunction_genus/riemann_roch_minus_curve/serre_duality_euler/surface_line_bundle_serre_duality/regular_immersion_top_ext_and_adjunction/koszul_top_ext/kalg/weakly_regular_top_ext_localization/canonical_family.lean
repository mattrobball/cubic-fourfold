module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

private lemma cfPre_id {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) :
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ((LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c) x = x :=
  Abelian.Ext.mk₀_id_comp x

private lemma cfPre_comp {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P P' P'' : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P'] [IsScalarTower A (A ⧸ I) P']
    [AddCommGroup P''] [Module (A ⧸ I) P''] [Module A P''] [IsScalarTower A (A ⧸ I) P'']
    (u : P →ₗ[A ⧸ I] P') (v : P' →ₗ[A ⧸ I] P'')
    (x : Abelian.Ext (ModuleCat.of A P'') (ModuleCat.of A L) c) :
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ((v.comp u).restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c) x =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c)
        (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (v.restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) x) :=
  (Abelian.Ext.mk₀_comp_mk₀_assoc
    (ModuleCat.ofHom (u.restrictScalars A))
    (ModuleCat.ofHom (v.restrictScalars A)) x).symm

private lemma cfPre_add {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P P' : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P'] [IsScalarTower A (A ⧸ I) P']
    (u v : P →ₗ[A ⧸ I] P')
    (x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c) :
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ((u + v).restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c) x =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) x +
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (v.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) x := by
  change (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A) +
    ModuleCat.ofHom (v.restrictScalars A))).comp x (zero_add c) = _
  rw [Abelian.Ext.mk₀_add]
  exact Abelian.Ext.add_comp _ _ x (zero_add c)

private lemma cfPre_zero {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P P' : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P'] [IsScalarTower A (A ⧸ I) P']
    (x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c) :
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ((0 : P →ₗ[A ⧸ I] P').restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c) x = 0 := by
  have h1 := cfPre_add (0 : P →ₗ[A ⧸ I] P') (0 : P →ₗ[A ⧸ I] P') x
  rw [add_zero] at h1
  exact left_eq_add.mp h1

private lemma cfPre_smulA {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P P' : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P'] [IsScalarTower A (A ⧸ I) P']
    (a : A) (u : P →ₗ[A ⧸ I] P')
    (x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c) :
    Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom ((Ideal.Quotient.mk I a • u).restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c) x =
      a • Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) x := by
  have hu : ModuleCat.ofHom ((Ideal.Quotient.mk I a • u).restrictScalars A) =
      a • ModuleCat.ofHom (u.restrictScalars A) := by
    apply ModuleCat.hom_ext
    ext p
    change Ideal.Quotient.mk I a • u p = a • u p
    rw [← IsScalarTower.algebraMap_smul (A ⧸ I) a (u p)]
    rfl
  change (Abelian.Ext.mk₀ _).comp x (zero_add c) = _
  rw [hu, Abelian.Ext.mk₀_smul (R := A) a (ModuleCat.ofHom (u.restrictScalars A))]
  exact Abelian.Ext.smul_comp (R := A) _ x (zero_add c) a

private lemma cfTor {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    {L P : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P] :
    Module.IsTorsionBySet A (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) I := by
  intro x ⟨a, ha⟩
  have h1 := cfPre_smulA (I := I) (c := c) a (LinearMap.id : P →ₗ[A ⧸ I] P) x
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul, cfPre_zero, cfPre_id] at h1
  exact h1.symm

private noncomputable def cfInv {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (F : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module A P] [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P] :
    let I := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    (HB ⊗[A] L) →ₗ[A] Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c :=
  let I := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let D := (⋀[B]^c I.Cotangent) →ₗ[B] B
  let HB := (P →ₗ[B] B) ⊗[B] D
  letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
  let HBB := (B →ₗ[B] B) ⊗[B] D
  letI : Module A HBB := Module.compHom HBB (Ideal.Quotient.mk I)
  letI : Module B (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) :=
    Module.IsTorsionBySet.module (cfTor (I := I) (c := c))
  let θB := F.toFun L B
  let pre (φ : P →ₗ[B] B) :=
    Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A)))
      A (ModuleCat.of A L) (zero_add c)
  let bilin (l : L) : (P →ₗ[B] B) →ₗ[B] D →ₗ[B]
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c :=
    { toFun := fun φ =>
        { toFun := fun ω => pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l))
          map_add' := fun ω₁ ω₂ => by
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
          map_smul' := fun b ω => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
            change pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] (Ideal.Quotient.mk I a • ω)) ⊗ₜ[A] l)) =
              a • pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l))
            have h1 : (LinearMap.id ⊗ₜ[B] (Ideal.Quotient.mk I a • ω) : HBB) =
                a • (LinearMap.id ⊗ₜ[B] ω : HBB) := by
              change LinearMap.id ⊗ₜ[B] (Ideal.Quotient.mk I a • ω) =
                Ideal.Quotient.mk I a • (LinearMap.id ⊗ₜ[B] ω)
              exact TensorProduct.tmul_smul (Ideal.Quotient.mk I a) LinearMap.id ω
            have h2 : ((LinearMap.id ⊗ₜ[B] (Ideal.Quotient.mk I a • ω)) ⊗ₜ[A] l : HBB ⊗[A] L) =
                a • ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l : HBB ⊗[A] L) := by
              rw [h1]; rfl
            rw [h2, map_smul, map_smul] }
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun ω => cfPre_add φ₁ φ₂ _
      map_smul' := fun b φ => LinearMap.ext fun ω => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact cfPre_smulA a φ _ }
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun l => TensorProduct.lift (bilin l) t
          map_add' := fun l₁ l₂ => by
            induction t using TensorProduct.inductionOn with
            | tmul φ ω =>
              change pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] (l₁ + l₂))) =
                pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l₁)) +
                pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l₂))
              rw [TensorProduct.tmul_add, map_add, map_add]
            | add x y hx hy => simp only [map_add, hx, hy]; abel
          map_smul' := fun a l => by
            induction t using TensorProduct.inductionOn with
            | tmul φ ω =>
              change pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω : HBB) ⊗ₜ[A] (a • l))) =
                a • pre φ (θB.symm ((LinearMap.id ⊗ₜ[B] ω : HBB) ⊗ₜ[A] l))
              rw [show ((LinearMap.id ⊗ₜ[B] ω : HBB) ⊗ₜ[A] (a • l) : HBB ⊗[A] L) =
                  a • ((LinearMap.id ⊗ₜ[B] ω : HBB) ⊗ₜ[A] l : HBB ⊗[A] L) from
                (TensorProduct.mk A HBB L (LinearMap.id ⊗ₜ[B] ω : HBB)).map_smul a l,
                map_smul, map_smul]
            | add x y hx hy => simp only [map_add, hx, hy, smul_add] }
      map_add' := fun t₁ t₂ => LinearMap.ext fun l => map_add (TensorProduct.lift (bilin l)) t₁ t₂
      map_smul' := fun a t => LinearMap.ext fun l =>
        (TensorProduct.lift (bilin l)).map_smul (Ideal.Quotient.mk I a) t }

private lemma cfInv_tmul {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (F : KoszulTopExtFamily f)
    {L : Type u} [AddCommGroup L] [Module A L] [Module.Invertible A L]
    {P : Type u} [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module A P] [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (φ : P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f)))
    (ω : (⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c (Ideal.ofList (List.ofFn f)).Cotangent) →ₗ[
      A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f)))
    (l : L) :
    let I := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    cfInv f F L P ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c)
        ((F.toFun L B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l)) := by
  rfl

private lemma cfInv_bijective {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (F : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module A P] [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
    [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P] :
    Function.Bijective (cfInv f F L P) := by
  classical
  let I := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let D := (⋀[B]^c I.Cotangent) →ₗ[B] B
  let HB := (P →ₗ[B] B) ⊗[B] D
  letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
  let HBB := (B →ₗ[B] B) ⊗[B] D
  letI : Module A HBB := Module.compHom HBB (Ideal.Quotient.mk I)
  let mkMap (φ : P →ₗ[B] B) : (HBB ⊗[A] L) →ₗ[A] (HB ⊗[A] L) :=
    let mid : HBB →ₗ[B] HB := TensorProduct.map (LinearMap.lcomp B B φ) LinearMap.id
    TensorProduct.map
      (@LinearMap.restrictScalars A B _ _ _ _ _ _ _ _ _ _
        ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩ mid)
      LinearMap.id
  have hinv_mk (φ : P →ₗ[B] B) (z : HBB ⊗[A] L) :
      cfInv f F L P (mkMap φ z) =
        Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ.restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) ((F.toFun L B).symm z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t l =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul g ω =>
        have hg : g = g 1 • (LinearMap.id : B →ₗ[B] B) := LinearMap.ext fun b => by
          rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm,
            ← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g 1)
        have hmt : mkMap φ ((g ⊗ₜ[B] ω) ⊗ₜ[A] l) = ((g.comp φ) ⊗ₜ[B] ω) ⊗ₜ[A] l := rfl
        rw [hmt, hg, ← ha, LinearMap.smul_comp, LinearMap.id_comp, cfInv_tmul, cfPre_smulA]
        have h1 : (((Ideal.Quotient.mk I a • LinearMap.id) ⊗ₜ[B] ω) ⊗ₜ[A] l : HBB ⊗[A] L) =
            a • ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l : HBB ⊗[A] L) := rfl
        rw [h1, map_smul, map_smul]
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin (R := B) (M := P)
  let π : (Fin n → B) →ₗ[B] P := Fintype.linearCombination B p
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hp]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let φ : Fin n → P →ₗ[B] B := fun i => (LinearMap.proj i).comp s
  let ev : Fin n → B →ₗ[B] P := fun i => LinearMap.smulRight LinearMap.id (p i)
  have hsum_id : ∑ i : Fin n, (ev i).comp (φ i) = LinearMap.id := LinearMap.ext fun x => by
    have hx := LinearMap.congr_fun hs x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.proj_apply, ev, φ]
    exact hx
  let fwd : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c →ₗ[A] (HB ⊗[A] L) :=
    ∑ i : Fin n, (mkMap (φ i)).comp ((F.toFun L B).toLinearMap.comp
      (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((ev i).restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c)))
  have hleft : Function.LeftInverse fwd (cfInv f F L P) := fun z => by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t l =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul ψ ω =>
        change fwd (cfInv f F L P ((ψ ⊗ₜ[B] ω : HB) ⊗ₜ[A] l)) = (ψ ⊗ₜ[B] ω : HB) ⊗ₜ[A] l
        rw [cfInv_tmul]
        simp only [fwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hterm (i : Fin n) :
            mkMap (φ i) ((F.toFun L B) (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom ((ev i).restrictScalars A)))
              A (ModuleCat.of A L) (zero_add c)
              (Abelian.Ext.precompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom (ψ.restrictScalars A)))
                A (ModuleCat.of A L) (zero_add c)
                ((F.toFun L B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l))))) =
            ((ψ (p i) • φ i) ⊗ₜ[B] ω) ⊗ₜ[A] l := by
          rw [← cfPre_comp]
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ (p i))
          have hcomp : ψ.comp (ev i) = Ideal.Quotient.mk I a • (LinearMap.id : B →ₗ[B] B) :=
            LinearMap.ext fun b => by
              simp only [LinearMap.comp_apply, ev, LinearMap.smulRight_apply, LinearMap.id_apply,
                LinearMap.smul_apply, map_smul, ← ha, smul_eq_mul, mul_comm]
          rw [hcomp, cfPre_smulA, cfPre_id, map_smul, LinearEquiv.apply_symm_apply, map_smul]
          have hmt : mkMap (φ i) ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l) = ((φ i) ⊗ₜ[B] ω) ⊗ₜ[A] l := by
            change ((LinearMap.id : B →ₗ[B] B).comp (φ i) ⊗ₜ[B] ω) ⊗ₜ[A] l = _
            rw [LinearMap.id_comp]
          rw [hmt]
          change ((Ideal.Quotient.mk I a • (φ i)) ⊗ₜ[B] ω) ⊗ₜ[A] l = _
          rw [ha]
        have hsum_eq : ∑ i : Fin n, mkMap (φ i) ((F.toFun L B) (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom ((ev i).restrictScalars A)))
              A (ModuleCat.of A L) (zero_add c)
              (Abelian.Ext.precompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom (ψ.restrictScalars A)))
                A (ModuleCat.of A L) (zero_add c)
                ((F.toFun L B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l))))) =
            ∑ i : Fin n, (((ψ (p i) • φ i) ⊗ₜ[B] ω : HB) ⊗ₜ[A] l) :=
          Finset.sum_congr rfl fun i _ => hterm i
        rw [hsum_eq, ← TensorProduct.sum_tmul, ← TensorProduct.sum_tmul]
        congr 2
        exact LinearMap.ext fun x => by
          have hpx := LinearMap.congr_fun hsum_id x
          simp only [LinearMap.sum_apply, LinearMap.comp_apply,
            LinearMap.smulRight_apply, LinearMap.id_apply, ev] at hpx
          conv_rhs => rw [← hpx]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul, smul_eq_mul, mul_comm]
  have hright : Function.RightInverse fwd (cfInv f F L P) := fun x => by
    have hpre_sum : ∀ (t : Finset (Fin n)) (u : Fin n → P →ₗ[B] P),
        Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((∑ i ∈ t, u i).restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) x =
        ∑ i ∈ t, Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((u i).restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) x := fun t u => by
      induction t using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact cfPre_zero x
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cfPre_add, ih]
    change cfInv f F L P (fwd x) = x
    simp only [fwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sum]
    have hsum_eq : ∑ i : Fin n, cfInv f F L P (mkMap (φ i) ((F.toFun L B)
          (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((ev i).restrictScalars A)))
            A (ModuleCat.of A L) (zero_add c) x))) =
        ∑ i : Fin n, Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (((ev i).comp (φ i)).restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) x :=
      Finset.sum_congr rfl fun i _ => by
        rw [hinv_mk, LinearEquiv.symm_apply_apply, ← cfPre_comp]
    rw [hsum_eq, ← hpre_sum Finset.univ (fun i => (ev i).comp (φ i)), hsum_id, cfPre_id]
  exact ⟨hleft.injective, hright.surjective⟩

/-- Given any Koszul top-Ext family `F` for `f : Fin c → A`, there is a Koszul top-Ext family
`F'` agreeing with `F` on `P = A ⧸ I` that is natural under every `(A ⧸ I)`-linear map
`P →ₗ[B] P'` between invertible `B`-modules (not only isomorphisms). -/
@[blueprint "weakly_regular_top_ext_canonical_family"]
theorem weaklyRegularTopExtCanonicalFamily
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A) (F : KoszulTopExtFamily f) :
    let I : Ideal A := Ideal.ofList (List.ofFn f)
    let B := A ⧸ I
    ∃ F' : KoszulTopExtFamily f,
      (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L],
        F'.toFun L B = F.toFun L B) ∧
      (∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
          (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
          [Module.Invertible B P]
          (P' : Type u) [AddCommGroup P'] [Module B P'] [Module A P'] [IsScalarTower A B P']
          [Module.Invertible B P']
          (u : P →ₗ[B] P'),
          let HBp := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
          let HBp' := (P' →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
          letI : Module A HBp := Module.compHom HBp (Ideal.Quotient.mk I)
          letI : Module A HBp' := Module.compHom HBp' (Ideal.Quotient.mk I)
          let homMap : (P' →ₗ[B] B) →ₗ[B] (P →ₗ[B] B) :=
            LinearMap.lcomp B B u
          let mid : HBp' →ₗ[B] HBp :=
            TensorProduct.map homMap (LinearMap.id : ((⋀[B]^c I.Cotangent) →ₗ[B] B) →ₗ[B]
              ((⋀[B]^c I.Cotangent) →ₗ[B] B))
          let midA : HBp' →ₗ[A] HBp :=
            @LinearMap.restrictScalars A B _ _ _ _ _ _ _ _ _ _
              ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩ mid
          ∀ x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c,
            TensorProduct.map midA (LinearMap.id : L →ₗ[A] L) ((F'.toFun L P') x) =
              (F'.toFun L P)
                (Abelian.Ext.precompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
                  A (ModuleCat.of A L) (zero_add c) x)) := by
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let D := (⋀[B]^c I.Cotangent) →ₗ[B] B
  let eqv (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
      [Module.Invertible B P] :
      let HB := (P →ₗ[B] B) ⊗[B] D
      letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c ≃ₗ[A] (HB ⊗[A] L) :=
    (LinearEquiv.ofBijective (cfInv f F L P) (cfInv_bijective f F L P)).symm
  have heqv_B (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] :
      eqv L B = F.toFun L B := by
    apply LinearEquiv.symm_bijective.injective
    apply LinearEquiv.ext
    intro z
    change cfInv f F L B z = (F.toFun L B).symm z
    let HBB := (B →ₗ[B] B) ⊗[B] D
    let : Module A HBB := Module.compHom HBB (Ideal.Quotient.mk I)
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t l =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul g ω =>
        have hg : g = g 1 • (LinearMap.id : B →ₗ[B] B) := LinearMap.ext fun b => by
          rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm,
            ← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g 1)
        rw [cfInv_tmul, hg, ← ha, cfPre_smulA, cfPre_id]
        have h1 : (((Ideal.Quotient.mk I a • LinearMap.id) ⊗ₜ[B] ω) ⊗ₜ[A] l : HBB ⊗[A] L) =
            a • ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l : HBB ⊗[A] L) := rfl
        rw [h1, map_smul]
  have heqv_nat (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
      [Module.Invertible B P]
      (P' : Type u) [AddCommGroup P'] [Module B P'] [Module A P'] [IsScalarTower A B P']
      [Module.Invertible B P']
      (u : P →ₗ[B] P')
      (x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c) :
      let HBp := (P →ₗ[B] B) ⊗[B] D
      let HBp' := (P' →ₗ[B] B) ⊗[B] D
      letI : Module A HBp := Module.compHom HBp (Ideal.Quotient.mk I)
      letI : Module A HBp' := Module.compHom HBp' (Ideal.Quotient.mk I)
      let mid : HBp' →ₗ[B] HBp := TensorProduct.map (LinearMap.lcomp B B u) LinearMap.id
      let midA : HBp' →ₗ[A] HBp :=
        @LinearMap.restrictScalars A B _ _ _ _ _ _ _ _ _ _
          ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩ mid
      TensorProduct.map midA (LinearMap.id : L →ₗ[A] L) ((eqv L P') x) =
        (eqv L P) (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
          A (ModuleCat.of A L) (zero_add c) x) := by
    let HBp := (P →ₗ[B] B) ⊗[B] D
    let HBp' := (P' →ₗ[B] B) ⊗[B] D
    let : Module A HBp := Module.compHom HBp (Ideal.Quotient.mk I)
    let : Module A HBp' := Module.compHom HBp' (Ideal.Quotient.mk I)
    let mid : HBp' →ₗ[B] HBp := TensorProduct.map (LinearMap.lcomp B B u) LinearMap.id
    let midA : HBp' →ₗ[A] HBp :=
      @LinearMap.restrictScalars A B _ _ _ _ _ _ _ _ _ _
        ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩ mid
    apply (eqv L P).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have hzx : x = cfInv f F L P' (eqv L P' x) := ((eqv L P').symm_apply_apply x).symm
    conv_rhs => rw [hzx]
    generalize eqv L P' x = z
    change cfInv f F L P (TensorProduct.map midA LinearMap.id z) =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (u.restrictScalars A)))
        A (ModuleCat.of A L) (zero_add c) (cfInv f F L P' z)
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t l =>
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul φ ω =>
        have hmt : TensorProduct.map midA LinearMap.id ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
            ((φ.comp u) ⊗ₜ[B] ω) ⊗ₜ[A] l := rfl
        rw [hmt, cfInv_tmul, cfInv_tmul, cfPre_comp]
  have heqv_line (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
      (P : Type u) [AddCommGroup P] [Module B P] [Module A P] [IsScalarTower A B P]
      [Module.Invertible B P]
      (ψ : L ≃ₗ[A] L')
      (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) :
      let HB := (P →ₗ[B] B) ⊗[B] D
      letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
      TensorProduct.map (LinearMap.id : HB →ₗ[A] HB) ψ.toLinearMap (eqv L P x) =
        eqv L' P (Abelian.Ext.postcompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap))
          A (ModuleCat.of A P) (add_zero c) x) := by
    let HB := (P →ₗ[B] B) ⊗[B] D
    let : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    apply (eqv L' P).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have hzx : x = cfInv f F L P (eqv L P x) := ((eqv L P).symm_apply_apply x).symm
    conv_rhs => rw [hzx]
    generalize eqv L P x = z
    change cfInv f F L' P (TensorProduct.map LinearMap.id ψ.toLinearMap z) =
      Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap))
        A (ModuleCat.of A P) (add_zero c) (cfInv f F L P z)
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t l =>
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul φ ω =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change cfInv f F L' P ((φ ⊗ₜ[B] ω) ⊗ₜ[A] ψ l) = _
        rw [cfInv_tmul, cfInv_tmul]
        have hFB := F.natural_line L L' B ψ ((F.toFun L B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l))
        rw [LinearEquiv.apply_symm_apply] at hFB
        have hFB' : (F.toFun L' B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] ψ l) =
            Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap))
              A (ModuleCat.of A B) (add_zero c)
              ((F.toFun L B).symm ((LinearMap.id ⊗ₜ[B] ω) ⊗ₜ[A] l)) := by
          apply (F.toFun L' B).injective
          rw [LinearEquiv.apply_symm_apply, ← hFB]
          rfl
        rw [hFB']
        exact (Abelian.Ext.comp_assoc _ _ _ (zero_add c) (add_zero c) (zero_add c)).symm
  refine ⟨⟨eqv, ?_, F.koszul_comparison, ?_, heqv_line⟩, heqv_B, heqv_nat⟩
  · intro E topS L _ _ _ h hw hI
    obtain ⟨bh, hbh, eIJ, res, isoK, heIJ, hres, hcocyc, hkf⟩ := F.koszul_formula L h hw hI
    refine ⟨bh, hbh, eIJ, res, isoK, heIJ, hres, hcocyc, fun l hf0 => ?_⟩
    rw [heqv_B L]
    exact hkf l hf0
  · intro L _ _ _ P _ _ _ _ _ P' _ _ _ _ _ e
    exact heqv_nat L P P' e.toLinearMap

end HodgeAtoms
