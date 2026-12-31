module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar_pull

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

local notation "act(" A ", " x ", " s ")" =>
  (⟨(x).base, ((A).m (x).base s).obj (x).fiber⟩)

/-- Compatibility at the origin after applying a model functor on each fibre. -/
abbrev chartTotalZeroLaw {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U Y p d)
    (B : PointedContractingA1Action X Z π b)
    (u : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (o : q ≫ π ≅ p ≫ u)
    {D : Type*} [Category* D] (I : ∀ T : Scheme.{0}, Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ D)
    (e : ∀ (T : Scheme.{0}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩) (s : Γ(T, ⊤)),
      (I T).obj (atTest(q, T).obj ((A.m T s).obj x)) ≅
        (I T).obj ((B.m T s).obj (atTest(q, T).obj x)))
    (z : ∀ (T : Scheme.{0}) (y : U.toSchPseudofunctor.obj ⟨op T⟩),
      (I T).obj (atTest(q, T).obj (atTest(A.zeroSection, T).obj y)) ≅
        (I T).obj (atTest(B.zeroSection, T).obj (atTest(u, T).obj y))) : Prop :=
  ∀ (T : Scheme.{0}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
    (I T).map (atTest(q, T).map ((A.zeroIso T).hom.app x)) ≫ (z T (atTest(p, T).obj x)).hom =
      (e T x 0).hom ≫ (I T).map ((B.zeroIso T).hom.app (atTest(q, T).obj x)) ≫
        (I T).map (atTest(B.zeroSection, T).map (onTest(o, T) x))

/-- Multiplication compatibility in a model, tested on a representative
of the inner comparison in the fibre. -/
abbrev chartTotalMulLaw {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U Y p d)
    (B : PointedContractingA1Action X Z π b)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] (I : ∀ T : Scheme.{0}, Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ D)
    (e : ∀ (T : Scheme.{0}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩) (s : Γ(T, ⊤)),
      (I T).obj (atTest(q, T).obj ((A.m T s).obj x)) ≅
        (I T).obj ((B.m T s).obj (atTest(q, T).obj x))) : Prop :=
  ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
    ∀ a : atTest(q, T).obj ((A.m T t).obj x) ⟶ (B.m T t).obj (atTest(q, T).obj x),
    (I T).map a = (e T x t).hom →
    (e T x (s * t)).hom ≫ (I T).map ((B.assocIso T s t).hom.app (atTest(q, T).obj x)) =
      (I T).map (atTest(q, T).map ((A.assocIso T s t).hom.app x)) ≫
        (e T ((A.m T t).obj x) s).hom ≫ (I T).map ((B.m T s).map a)

/-- Scalar and origin comparisons in a model of the total category.
The multiplication square is tested on any fibre arrow representing
the inner scalar comparison. -/
abbrev ChartActionTotal {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : Y.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U Y p d)
    (B : PointedContractingA1Action X Z π b)
    (u : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (o : q ≫ π ≅ p ≫ u)
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D) : Prop :=
  ∃ (z : map (A.zeroSection ≫ q) ⋙ L ≅ map (u ≫ B.zeroSection) ⋙ L)
    (e : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
    L.obj ((map q).obj act(A, x, s)) ≅ L.obj act(B, (map q).obj x, s)),
  (∀ {x y : Y.toSchPseudofunctor.CoGrothendieck}
      (k : x ⟶ y) (s : Γ(y.base, ⊤)),
      (e x (k.base.appTop s)).hom ≫ L.map (normalActionScaledArrow B ((map q).map k) s) =
        L.map ((map q).map (normalActionScaledArrow A k s)) ≫ (e y s).hom) ∧
  chartTotalZeroLaw A B u q o (fun T => ι Z.toSchPseudofunctor T ⋙ L)
    (fun T x s => e ⟨T, x⟩ s) (fun T y => z.app ⟨T, y⟩) ∧
  chartTotalMulLaw A B q (fun T => ι Z.toSchPseudofunctor T ⋙ L)
    (fun T x s => e ⟨T, x⟩ s)

end HodgeAtoms.Stack
