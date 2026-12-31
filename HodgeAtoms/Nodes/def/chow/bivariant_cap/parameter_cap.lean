module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.PrincipalReductionExistence
import StacksFrontier.AlgebraicGeometry.Chow.Gysin42.ZeroSchemeCartesianSquare
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.first_chern_rational
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X

/-- On a test scheme the cap of the rational Gysin image of a function agrees,
under the canonical isomorphism of the zero schemes, with the rational Gysin
image of the cap for the pulled-back function. -/
theorem bivariantParameterCap {W P : Over S₀} [LocallyOfFiniteType W.hom]
    [LocallyOfFiniteType P.hom] {g : W ⟶ P} [LocallyOfFiniteType g.left] {p : ℤ}
    (c : Stacks.Chow.BivariantClass C₀ (fieldGysinSystem ℂ) W.hom P.hom g.left (Over.w g) p)
    {X : Scheme.{0}} (u : X ⟶ P.left) [LocallyOfFiniteType u] (t : Γ(X, ⊤)) (k : ℤ) :
    let Y := pullback g.left u
    let r := pullback.snd g.left u
    let v := pullback.fst g.left u
    let I := Stacks.Divisors.zeroScheme X L₀(X) t
    let J := Stacks.Divisors.zeroScheme Y L₀(Y) (r.appTop t)
    ∃ (e : pullback g.left (I.subschemeι ≫ u) ≅ J.subscheme),
      e.hom ≫ J.subschemeι = Stacks.Chow.bivariantBaseChangeMap g.left u I.subschemeι ∧
      ∃ h : e.hom ≫ J.subschemeι ≫ v ≫ W.hom = pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom,
      ∀ z : (fun d : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (u ≫ P.hom) d) (k+1),
      (Stacks.Chow.properChowPushforward C₀ (pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom)
        (J.subschemeι ≫ v ≫ W.hom) e.hom h (k-p) (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
        ((c.cap (I.subschemeι ≫ u) k).toIntLinearMap.baseChange ℚ
          ((Stacks.Chow.gysinChowOfInvertible C₀ (u ≫ P.hom) k L₀(X) t).toIntLinearMap.baseChange ℚ z)) =
      (Stacks.Chow.gysinChowOfInvertible C₀ (v ≫ W.hom) (k-p) L₀(Y) (r.appTop t)).toIntLinearMap.baseChange ℚ
        (cast (congrArg (fun d => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (v ≫ W.hom) d)
          (by omega : k+1-p = k-p+1))
          ((fun d : ℤ => (c.cap u d).toIntLinearMap.baseChange ℚ) (k+1) z)) := by
  intro Y r v I J
  let M := (Scheme.Modules.pullback r).obj L₀(X)
  let s := Stacks.AlgebraicGeometry.pullbackGlobalSections r L₀(X) t
  let E := Stacks.Chow.pullbackZeroScheme r L₀(X) t
  have hz : J = E := (Stacks.AlgebraicGeometry.zeroScheme_eq_of_iso
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso r)
    (Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackUnitIso_unit r t)).symm
  have heq := Stacks.Chow.heq_gysinChowOfInvertible_of_moduleIso C₀ (v ≫ W.hom) (k-p)
    (M := L₀(Y)) (N := M) (r.appTop t) s
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso r).symm hz
  generalize hg : Stacks.Chow.gysinChowOfInvertible C₀ (v ≫ W.hom) (k-p) L₀(Y) (r.appTop t) = G at heq ⊢
  change Stacks.Chow.chowGroup C₀ (v ≫ W.hom) (k-p+1) →+
    Stacks.Chow.chowGroup C₀ (J.subschemeι ≫ v ≫ W.hom) (k-p) at G
  clear hg
  have hgen (K : Y.IdealSheafData) (hK : K = E)
      (A : Stacks.Chow.chowGroup C₀ (v ≫ W.hom) (k-p+1) →+
        Stacks.Chow.chowGroup C₀ (K.subschemeι ≫ v ≫ W.hom) (k-p))
      (hA : HEq A (Stacks.Chow.gysinChowOfInvertible C₀ (v ≫ W.hom) (k-p) M s)) :
      ∃ (e : pullback g.left (I.subschemeι ≫ u) ≅ K.subscheme),
        e.hom ≫ K.subschemeι = Stacks.Chow.bivariantBaseChangeMap g.left u I.subschemeι ∧
        ∃ h : e.hom ≫ K.subschemeι ≫ v ≫ W.hom = pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom,
        ∀ z : (fun d : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (u ≫ P.hom) d) (k+1),
        (Stacks.Chow.properChowPushforward C₀ (pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom)
          (K.subschemeι ≫ v ≫ W.hom) e.hom h (k-p) (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)).toIntLinearMap.baseChange ℚ
          ((c.cap (I.subschemeι ≫ u) k).toIntLinearMap.baseChange ℚ
            ((Stacks.Chow.gysinChowOfInvertible C₀ (u ≫ P.hom) k L₀(X) t).toIntLinearMap.baseChange ℚ z)) =
        A.toIntLinearMap.baseChange ℚ
          (cast (congrArg (fun d => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ (v ≫ W.hom) d)
            (by omega : k+1-p = k-p+1))
            ((fun d : ℤ => (c.cap u d).toIntLinearMap.baseChange ℚ) (k+1) z)) := by
    subst K
    have ha := eq_of_heq hA
    subst A
    have h1 := (Stacks.Chow.isPullback_bivariantBaseChangeMap g.left u I.subschemeι).flip
    have h2 := Stacks.Chow.isPullback_zeroSchemePullbackHom r L₀(X) t
    let e := h1.isoIsPullback _ _ h2
    have he : e.hom ≫ E.subschemeι = Stacks.Chow.bivariantBaseChangeMap g.left u I.subschemeι :=
      h1.isoIsPullback_hom_fst _ _ h2
    have hh : e.hom ≫ E.subschemeι ≫ v ≫ W.hom = pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom := by
      rw [← Category.assoc, he, ← Category.assoc, Stacks.Chow.bivariantBaseChangeMap_fst]
    refine ⟨e, he, hh, ?_⟩
    intro z
    let push := Stacks.Chow.properChowPushforward C₀ (pullback.fst g.left (I.subschemeι ≫ u) ≫ W.hom)
      (E.subschemeι ≫ v ≫ W.hom) e.hom hh (k-p) (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    refine baseChange_commutes_cast (fun d => Stacks.Chow.chowGroup C₀ (v ≫ W.hom) d)
      (by omega : k+1-p = k-p+1) (Stacks.Chow.gysinChowOfInvertible C₀ (u ≫ P.hom) k L₀(X) t)
      (push.comp (c.cap (I.subschemeι ≫ u) k)) (c.cap u (k+1))
      (Stacks.Chow.gysinChowOfInvertible C₀ (v ≫ W.hom) (k-p) M s) ?_ z
    intro a b hb
    have hc := c.cap_gysin u L₀(X) t k e he hh a
    exact hc.trans (congrArg _ (eq_of_heq ((cast_heq _ _).trans hb.symm)))
  exact hgen J hz G heq

end HodgeAtoms.Stack
