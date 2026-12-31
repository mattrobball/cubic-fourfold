module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_shared
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_scaled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_mul
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.mul_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_value_base

public noncomputable section
open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget ι)
namespace HodgeAtoms.Stack
/-- Read a multiplication pasting under a functor, replacing the two
paths and the last cell by their identified images. -/
theorem chartNativeMulDiagram {D E : Type*} [Category* D] [Category* E] (T : D ⥤ E)
    {p q a b c d : D} (m : p ⟶ q) (g : q ⟶ a) (u : a ⟶ b)
    (k : p ⟶ c) (v : c ⟶ d) (n : d ⟶ b)
    (h : m ≫ g ≫ u = k ≫ v ≫ n)
    {r t : E} (e : T.obj d = r) (f : T.obj b = t)
    (l : T.obj p ⟶ r) (w : r ⟶ t) (j : T.obj q ⟶ t)
    (hl : HEq l (T.map k ≫ T.map v)) (hw : HEq (T.map n) w)
    (hj : HEq j (T.map g ≫ T.map u)) :
    l ≫ w = T.map m ≫ j := by
  subst r t
  rw [eq_of_heq hl, ← eq_of_heq hw, eq_of_heq hj, Category.assoc,
    ← T.map_comp, ← T.map_comp, ← T.map_comp, ← T.map_comp, h]

variable {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    {i j : (totalStack P).CoGrothendieck}

set_option quotPrecheck false
set_option hygiene false in
local notation "NQ" => map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd R X) (totalStackProj P))
set_option hygiene false in
local notation "NA" => map (nativeScalarAction L)
set_option hygiene false in
local notation "NT" => totalStackComparison P

variable (a : ScalarActionComparisonAt NQ NA i j)

set_option hygiene false in
local notation "val(" a ")" => R.map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

variable {p q : (totalStack P).CoGrothendieck}
    (b : ScalarActionComparisonAt NQ NA i p) (c : ScalarActionComparisonAt NQ NA j q)
    (m : p ⟶ q) (s : R.obj (op a.point.base)) (n : ScalarMultiplicationAt L a.point s)

set_option backward.isDefEq.respectTransparency false in
/-- Flatten a multiplication comparison to a diagram ending at the
native inner point, retaining both pullback equations. -/
theorem chartNativeMulFlatten (h : scalarMultiplicationComparisonPasting a b c m n) :
    let t := a.point.fiber.fst.1.as
    let y := (NT).obj ((NQ).obj a.point)
    let e := (NT).map a.projection.hom
    let g := (NT).map a.action.hom
    ∃ (hd : val(b) = R.map e.base.base.op (s * t))
      (hv : val(c) = R.map g.base.base.op s),
      (cmp(b).hom ≫ normalPicardScaledArrowFrom L e (s * t) val(b) hd) ≫
        (ι P y.base).map ((L.scalarMul y.base s t).hom.app y.fiber) =
      (NT).map m ≫ cmp(c).hom ≫ normalPicardScaledArrowFrom L g s val(c) hv := by
  intro t y e g
  obtain ⟨v, u, hp, hi, he⟩ := h
  obtain ⟨hp', hi', ep, ei, hn⟩ :=
    normalMulCoordinates L a.point s n y s t rfl HEq.rfl HEq.rfl
  obtain ⟨hd, hb⟩ := chartNativeScaleTarget L b v.hom a.projection.hom
    n.productProjection hp (s * t) hp'
  obtain ⟨hv, hc⟩ := chartNativeScaleTarget L c u.hom a.action.hom
    n.iteratedProjection hi s hi'
  exact ⟨hd, hv, chartNativeMulDiagram (NT) m c.action.hom ((NA).map u.hom)
    b.action.hom ((NA).map v.hom) n.cell he ep ei _ _ _ hb hn hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- The native multiplication comparison gives the Picard multiplication
equation after pulling the outer scalar back along the inner projection. -/
theorem chartNativeMulPoint (h : scalarMultiplicationComparisonPasting a b c m n) :
    let x := (NT).obj i
    let r := R.map ((NT).map a.projection.hom).base.base.op s
    let scaled (t : R.obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base t).obj x.fiber⟩
    ∃ (hm : val(b) = r * val(a)) (ha : val(c) = R.map cmp(a).hom.base.base.op r),
      cmp(b).hom ≫ eqToHom (congrArg scaled hm) ≫
        (ι P x.base).map ((L.scalarMul x.base r val(a)).hom.app x.fiber) =
      (NT).map m ≫ cmp(c).hom ≫ normalPicardScaledArrowFrom L cmp(a).hom r val(c) ha := by
  intro x r scaled
  obtain ⟨hd, hv, he⟩ := chartNativeMulFlatten L a b c m s n h
  have eg := (chartNativeScaleData L a).choose_spec
  revert he hv
  rw (occs := .pos [1, 2]) [← eg]
  intro hv he
  rw [Category.assoc] at he
  exact chartNativeMulCancel L (w := (NT).obj j) (p := (NT).obj p) (q := (NT).obj q) ((NT).mapIso a.projection) s a.point.fiber.fst.1.as
    val(a) val(b) val(c) rfl hd cmp(a).hom cmp(b).hom cmp(c).hom ((NT).map m) hv he

end HodgeAtoms.Stack
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)
set_option quotPrecheck false
set_option hygiene false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj
set_option hygiene false in
local notation "NT" => totalStackComparison P
set_option hygiene false in
local notation "val(" a ")" => (RR).map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

/-- Pulling a lifted function back along maps over the same scheme arrow gives the same value. -/
theorem chartNativePullValue {U V W : Over S} (f : U ⟶ V) (g : U ⟶ W)
    (x : (RR).obj (op V)) (y : (RR).obj (op W)) (e : V.left = W.left)
    (hf : HEq f.left g.left) (hx : HEq x.down y.down) :
    (RR).map f.op x = (RR).map g.op y := by
  have aux {D E : Scheme.{0}} (p : U.left ⟶ D) (q : U.left ⟶ E)
      (s : Γ(D, ⊤)) (t : Γ(E, ⊤)) (h : D = E) (hp : HEq p q) (hs : HEq s t) :
      p.appTop s = q.appTop t := by
    subst E
    rw [eq_of_heq hp, eq_of_heq hs]
  exact ULift.ext (aux f.left g.left x.down y.down e hf hx)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the outer-coordinate witness along the inner comparison gives
the same scalar as evaluating the original comparison at the outer scalar. -/
theorem chartNativeMulValue (z : Z.toSchPseudofunctor.CoGrothendieck)
    (s t : Γ(z.base, ⊤)) :
    let a := intrinsicConeActionCompareAt ca z.base t z.fiber
    let b := intrinsicConeActionCompareAt ca z.base s z.fiber
    ∃ e : a.point.base.left = z.base, ∀ r : (RR).obj (op a.point.base),
      (e ▸ r.down) = s → (RR).map ((NT).map a.projection.hom).base.base.op r = val(b) := by
  intro a b
  have hh (l : Γ(z.base, ⊤)) :
      (intrinsicConeActionCompareAt ca z.base l z.fiber).point.base.left = z.base := by
    rw [intrinsicConeActionCompareAt_point]
    exact congrArg (fun H => H.obj ((ι (actionDomain X Z π pX) z.base).obj
      ((scalarSectionOnTest π pX z.base l).obj z.fiber))) ca.domainOverTests
  refine ⟨hh t, ?_⟩
  intro r hr
  have aux {D E : Scheme.{0}} (e : D = E) (x : Γ(D, ⊤)) (y : Γ(E, ⊤))
      (h : (e ▸ x) = y) : HEq x y := by subst E; exact heq_of_eq h
  exact chartNativePullValue ((NT).map a.projection.hom).base.base
    ((NT).map b.projection.hom).base.base r b.point.fiber.fst.1.as
    ((hh t).trans (hh s).symm) (chartNativeValueBase ca z t s)
    ((aux (hh t) r.down s hr).trans (chartNativePointValue ca z s).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Substitute the transported outer scalar before specializing to geometric test objects. -/
theorem chartNativeMulTransport {i j p q : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd RR F) (totalStackProj P))) (map (nativeScalarAction L)) i j)
    (b : ScalarActionComparisonAt (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd RR F) (totalStackProj P))) (map (nativeScalarAction L)) i p)
    (c : ScalarActionComparisonAt (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd RR F) (totalStackProj P))) (map (nativeScalarAction L)) j q)
    (m : p ⟶ q) (T : Scheme.{0}) (s : Γ(T, ⊤)) (r : (RR).obj (op ((NT).obj i).base.base))
    (hm : MulClauseAt L a b c m T s)
    (hv : ∃ e : a.point.base.left = T, ∀ l : (RR).obj (op a.point.base),
      (e ▸ l.down) = s → (RR).map ((NT).map a.projection.hom).base.base.op l = r) :
    normalMulEquation RR L (NT) (i := i) (j := j) (p := p) (t := q)
      m r val(a) val(b) val(c) cmp(a).hom cmp(b).hom cmp(c).hom := by
  constructor
  obtain ⟨e, he⟩ := hv
  obtain ⟨l, hl, h⟩ := hm.out e
  have er := he l hl
  subst r
  exact chartNativeMulPoint L a b c m l (nativeScalarMultiplicationAt L a.point l) h

end HodgeAtoms.Stack
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise unit triangles and the multiplication diagrams of a flattened model give global coherence. -/
theorem chartNativeUnitMulOfPoint {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {B : Type*} [Category* B] (Rng : Bᵒᵖ ⥤ CommRingCat.{1})
    {Fbig : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙ Rng)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    {W : Type*} [Category* W]
    (m : N.toSchPseudofunctor.CoGrothendieck ⥤ W) (T : W ⥤ P.CoGrothendieck) :
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          Rng.obj (op (T.obj (m.obj z)).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := T.obj (m.obj z)
          T.obj (m.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩) ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),
        (∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := T.obj (m.obj z)
          let scaled (a : Rng.obj (op y.base.base)) : P.CoGrothendieck :=
            ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
          ∃ h1 : s z 1 = 1,
            T.map (m.map ((ι N.toSchPseudofunctor z.base).map ((act.unitIso z.base).hom.app z.fiber))) ≫
              (c z 1).hom ≫ eqToHom (congrArg scaled h1) ≫
              (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber) = 𝟙 y) →
        (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r t : Γ(z.base, ⊤)),
          let zt : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (act.m z.base t).obj z.fiber⟩
          normalMulEquation Rng L T (i := m.obj z) (j := m.obj zt)
            (p := m.obj ⟨z.base, (act.m z.base (r*t)).obj z.fiber⟩)
            (t := m.obj ⟨zt.base, (act.m zt.base r).obj zt.fiber⟩)
            (m.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map
                ((act.assocIso z.base r t).hom.app z.fiber)))
            (s z r) (s z t) (s z (r*t)) (s zt r) (c z t).hom (c z (r*t)).hom (c zt r).hom) →
        normalGlobalScalarUnitMulCoherence act L (m ⋙ T) s c := by
  intro s c hu hm
  exact (normalGlobalScalarUnitMulCoherence_iff act L (m ⋙ T) s c).mpr
    ⟨hu, fun z r t => (hm z r t).formula⟩

end HodgeAtoms.Stack
