module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.action_total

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

set_option backward.isDefEq.respectTransparency false in
/-- The origin diagram in a faithful fibre model implies its original diagram. -/
theorem chartTotalZeroReflect {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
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
        (I T).obj (atTest(B.zeroSection, T).obj (atTest(u, T).obj y)))
    [∀ T, (I T).Faithful]
    (α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ B.m T s)
    (ha : ∀ T x s, (I T).map ((α T s).hom.app x) = (e T x s).hom)
    (β : A.zeroSection ≫ q ≅ u ≫ B.zeroSection)
    (hb : ∀ T y, (I T).map (onTest(β, T) y) = (z T y).hom)
    (h : chartTotalZeroLaw A B u q o I e z) :
    ∀ (T : Scheme.{0}) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((A.zeroIso T).hom.app w) ≫ onTest(β, T) (atTest(p, T).obj w) =
            (α T 0).hom.app w ≫ (B.zeroIso T).hom.app (atTest(q, T).obj w) ≫
              atTest(B.zeroSection, T).map (onTest(o, T) w) := by
  intro T x
  apply (I T).map_injective
  erw [(I T).map_comp, (I T).map_comp, (I T).map_comp, ha, hb]
  exact h T x

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication diagram in a faithful fibre model implies its original diagram. -/
theorem chartTotalMulReflect {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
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
        (I T).obj ((B.m T s).obj (atTest(q, T).obj x)))
    [∀ T, (I T).Faithful]
    (α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ B.m T s)
    (ha : ∀ T x s, (I T).map ((α T s).hom.app x) = (e T x s).hom)
    (h : chartTotalMulLaw A B q I e) :
    ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
          (α T (s * t)).hom.app w ≫ (B.assocIso T s t).hom.app (atTest(q, T).obj w) =
            atTest(q, T).map ((A.assocIso T s t).hom.app w) ≫
              (α T s).hom.app ((A.m T t).obj w) ≫ (B.m T s).map ((α T t).hom.app w) := by
  intro T s t x
  apply (I T).map_injective
  erw [(I T).map_comp, (I T).map_comp, (I T).map_comp, ha, ha]
  exact h T s t x ((α T t).hom.app x) (ha T x t)

end HodgeAtoms.Stack
