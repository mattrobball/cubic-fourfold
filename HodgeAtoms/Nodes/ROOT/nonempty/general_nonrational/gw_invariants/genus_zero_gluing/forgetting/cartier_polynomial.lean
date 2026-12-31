module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.affine_line_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_chart_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_dX_basis
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_test_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "chart(" T ")" => (⟨⟨AlgSpace.ofScheme.obj T,
    Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj T)).hom,
    (isEtaleSpaceHom_iff (CategoryStruct.id (AlgSpace.ofScheme.obj T))).mp
      (iso_isEtaleSpaceHom (Iso.refl (AlgSpace.ofScheme.obj T)))⟩, T,
  Iso.refl _⟩ : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Compute a rescaling differential on an affine scheme chart using a
single relative coordinate for both copies of the same scheme. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_same_basis"]
theorem forgettingCartier_same_basis {A : Type} [CommRing A]
    {X : Scheme.{0}} [IsAffine X] [X.Over (Spec (.of A))]
    (g : X ⟶ X) (u : Γ(X, ⊤)) (c : Γ(Spec (.of A), ⊤))
    (hu₀ : Function.Bijective (fun r : Γ(X, ⊤) =>
      r • (X.universalDerivation A).d (X := op ⊤) u))
    (eq : g.appTop u = (X ↘ Spec (.of A)).appTop c * u)
    {T : Scheme.{0}} (i : T ⟶ X)
    (V : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor) [IsAffine V.U]
    (z : V.U ⟶ T)
    (s : ((sectionPairFunctor (schemeStackMap i) (schemeStack_isDeligneMumford X)
      (schemeStack_isDeligneMumford T)).obj chart(X).object).obj.obj (op V.object))
    (hs : relativeChartMap (schemeStackMap i) (schemeStack_isDeligneMumford T)
      (schemeStack_isDeligneMumford X) V chart(X) s = z ≫ i) :
    let B := Spec (CommRingCat.of A)
    let b := schemeStack_isDeligneMumford B
    let x := schemeStack_isDeligneMumford X
    let p := X ↘ Spec (.of A)
    ∀ d, DmRelativeDifferentialOnSections b x b x (schemeStackMap p)
      (schemeStackMap p) (schemeStackMap g) d →
    let k := (z ≫ i ≫ p).appTop c
    let φ := ((dmModulePullback (schemeStackMap i) x
      (schemeStack_isDeligneMumford T)).map d).val.app (op V.object)
    (Function.Injective φ ↔ Function.Injective (fun y => y * k)) ∧
      (φ = 0 ↔ k = 0) := by
  intro B b x p d hd
  obtain ⟨hp, t, ht⟩ := forgettingCartier_identity p
  obtain ⟨_, m, hm⟩ := forgettingCartier_identity g
  have hu := forgettingCartier_chart_basis (schemeStackMap p) x chart(X) (R := A)
    (𝟙 B) (by rw [Category.comp_id, hp]) u hu₀
  have hcoord : (relativeChartMap (schemeStackMap g) x x chart(X) chart(X) m).appTop u =
      (relativeChartMap (schemeStackMap p) x b chart(X) chart(B) t).appTop c * u :=
    (congrArg (fun w : X ⟶ X => w.appTop u) hm).trans
      (eq.trans (congrArg (fun w : X ⟶ B => w.appTop c * u) ht.symm))
  have : IsAffine chart(X).U := ‹IsAffine X›
  have H := forgettingCartier_chart_bridge b x b x (schemeStackMap p) (schemeStackMap p)
    (schemeStackMap g) d hd chart(X) chart(X) m u u chart(B) t c
    hcoord hu hu (schemeStack_isDeligneMumford T) (schemeStackMap i) V s
  dsimp only at H
  rw [hs, ht] at H
  exact H

/-- On any affine test mapping to the line, the scaling differential has
the same injectivity and vanishing tests as the pulled scalar. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_polynomial_tests"]
theorem forgettingCartier_polynomial_tests {A : Type} [CommRing A]
    (a : A) (h : Polynomial A →ₐ[A] Polynomial A)
    (hx : h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X)
    {T : Scheme.{0}} [IsAffine T] (i : T ⟶ Spec (.of (Polynomial A))) :
    let B := Spec (CommRingCat.of A)
    let X := Spec (CommRingCat.of (Polynomial A))
    let b := schemeStack_isDeligneMumford B
    let x := schemeStack_isDeligneMumford X
    let p := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    let g := Spec.map (CommRingCat.ofHom h.toRingHom)
    ∀ d, DmRelativeDifferentialOnSections b x b x (schemeStackMap p)
      (schemeStackMap p) (schemeStackMap g) d →
    let k := (i ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv.hom a)
    let φ := ((dmModulePullback (schemeStackMap i) x
      (schemeStack_isDeligneMumford T)).map d).val.app (op chart(T).object)
    (Function.Injective φ ↔ Function.Injective (fun y => y * k)) ∧
      (φ = 0 ↔ k = 0) := by
  intro B X b x p g d hd
  let u := (Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom Polynomial.X
  let c := (Scheme.ΓSpecIso (.of A)).inv.hom a
  have nat {R S : CommRingCat} (f : R ⟶ S) (y : R) :
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv.hom y) =
        (Scheme.ΓSpecIso S).inv.hom (f.hom y) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) y).symm
  have eq : g.appTop u = p.appTop c * u := by
    dsimp only [g, p, u, c]
    rw [nat, nat]
    change (Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom (h Polynomial.X) = _
    rw [hx, map_mul]
    rfl
  obtain ⟨_, s, hs⟩ := forgettingCartier_identity i
  have : IsAffine chart(T).U := ‹IsAffine T›
  have H := forgettingCartier_same_basis (A := A) g u c (forgettingCartier_dX_basis A) eq i
    chart(T) (𝟙 T) s (hs.trans (Category.id_comp i).symm) d hd
  dsimp only at H
  rw [Category.id_comp] at H
  exact H

/-- Vanishing of the scalar implies vanishing of the pulled differential on
any test scheme. Regularity on an affine test implies monicity there. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_scaling_sheaf"]
theorem forgettingCartier_scaling_sheaf {A : Type} [CommRing A]
    (a : A) (h : Polynomial A →ₐ[A] Polynomial A)
    (hx : h Polynomial.X = algebraMap A (Polynomial A) a * Polynomial.X)
    {T : Scheme.{0}} (i : T ⟶ Spec (.of (Polynomial A))) :
    let B := Spec (CommRingCat.of A)
    let X := Spec (CommRingCat.of (Polynomial A))
    let b := schemeStack_isDeligneMumford B
    let x := schemeStack_isDeligneMumford X
    let p := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    let g := Spec.map (CommRingCat.ofHom h.toRingHom)
    ∀ d, DmRelativeDifferentialOnSections b x b x (schemeStackMap p)
      (schemeStackMap p) (schemeStackMap g) d →
    let k := (i ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv.hom a)
    let φ := (dmModulePullback (schemeStackMap i) x (schemeStack_isDeligneMumford T)).map d
    (k = 0 → φ = 0) ∧
      (IsAffine T → Function.Injective (fun y => y * k) → Mono φ) := by
  intro B X b x p g d hd
  let u := (Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom Polynomial.X
  let c := (Scheme.ΓSpecIso (.of A)).inv.hom a
  have nat {R S : CommRingCat} (f : R ⟶ S) (y : R) :
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv.hom y) =
        (Scheme.ΓSpecIso S).inv.hom (f.hom y) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) y).symm
  have eq : g.appTop u = p.appTop c * u := by
    dsimp only [g, p, u, c]
    rw [nat, nat]
    change (Scheme.ΓSpecIso (.of (Polynomial A))).inv.hom (h Polynomial.X) = _
    rw [hx, map_mul]
    rfl
  intro k φ
  have aux (V : AffineEtaleChart (schemeStack T)) :
      (k = 0 → φ.val.app (op V.object) = 0) ∧
      (IsAffine T → Function.Injective (fun y => y * k) →
        Function.Injective (φ.val.app (op V.object))) := by
    have : IsAffine V.U := IsAffine.of_isIso V.specIso.hom
    obtain ⟨z, hz, s, hs⟩ := forgettingCartier_test_chart i V.toSchemeChartEtaleObjectData
    have H := forgettingCartier_same_basis (A := A) g u c (forgettingCartier_dX_basis A) eq i
      V.toSchemeChartEtaleObjectData z s hs d hd
    dsimp only at H
    constructor
    · intro hk
      apply H.2.mpr
      change z.appTop.hom k = 0
      rw [hk, map_zero]
    · intro hT hreg
      apply H.1.mpr
      have hn : k ∈ nonZeroDivisors Γ(T, ⊤) :=
        mem_nonZeroDivisors_iff_right.mpr fun y hy => hreg (hy.trans (zero_mul k).symm)
      have hz' := z.flat_appTop.map_mem_nonZeroDivisors hn
      exact (isRegular_iff_mem_nonZeroDivisors.mpr hz').2
  constructor
  · intro hk
    refine affineEtale_moduleHom_ext (schemeStack_isDeligneMumford T) φ 0 fun V r => ?_
    rw [(aux V).1 hk]
    rfl
  · intro ht hk
    exact mono_of_forall_affineEtaleChart (schemeStack_isDeligneMumford T) φ
      fun V => (aux V).2 ht hk

end HodgeAtoms.Stack
