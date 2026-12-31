module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.action_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reflect_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.action_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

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

/-- A total origin identification lifts to a modification whose fibre
components have the prescribed images. -/
theorem chartLiftOrigin {U Z : StackInGroupoids.{0}}
    {F G : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [L.Full] [L.Faithful] (z : map F ⋙ L ≅ map G ⋙ L) :
    ∃ β : F ≅ G, ∀ (T : Scheme.{0}) (y : U.toSchPseudofunctor.obj ⟨op T⟩),
      (ι Z.toSchPseudofunctor T ⋙ L).map (onTest(β, T) y) = z.hom.app ⟨T, y⟩ := by
  obtain ⟨β, hb⟩ := exists_strongTransIso_of_total_comp L z
  refine ⟨β, ?_⟩
  intro T y
  have h := hb ⟨T, y⟩
  rw [totalModificationComponent_hom] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The two diagrams in a faithful fibre model imply all three action
laws for the chosen lifts, by the inner unit triangles. -/
theorem chartComparisonsForArrows {S : Scheme.{0}} {Y X U Z : StackInGroupoids.{0}}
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
    (hz : chartTotalZeroLaw A B u q o I e z)
    (hm : chartTotalMulLaw A B q I e) :
        (∀ (T : Scheme.{0}) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((A.unitIso T).hom.app w) ≫ (α T 1).hom.app w =
            (B.unitIso T).hom.app (atTest(q, T).obj w)) ∧
        (∀ (T : Scheme.{0}) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((A.zeroIso T).hom.app w) ≫ onTest(β, T) (atTest(p, T).obj w) =
            (α T 0).hom.app w ≫ (B.zeroIso T).hom.app (atTest(q, T).obj w) ≫
              atTest(B.zeroSection, T).map (onTest(o, T) w)) ∧
        (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
          (α T (s * t)).hom.app w ≫ (B.assocIso T s t).hom.app (atTest(q, T).obj w) =
            atTest(q, T).map ((A.assocIso T s t).hom.app w) ≫
              (α T s).hom.app ((A.m T t).obj w) ≫ (B.m T s).map ((α T t).hom.app w)) := by
  have hmul := chartTotalMulReflect A B q I e α ha hm
  refine ⟨?_, chartTotalZeroReflect A B u q o I e z α ha β hb hz, hmul⟩
  · intro T w
    exact scalarUnitOfMultiplication (R := Γ(T, ⊤)) (A.m T) (B.m T) atTest(q, T)
      (A.unitIso T) (B.unitIso T) (A.assocIso T) (B.assocIso T) (α T)
      (A.coherence.2.2.2.2.1 T 1) (B.coherence.2.2.2.2.1 T 1) (hmul T) w

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful total model detects the complete action comparison
on a represented chart, including the unit law. -/
theorem chartComparisonsOfTotal {S C : Scheme.{0}} {X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : (schemeStack C).toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U (schemeStack C) p d)
    (B : PointedContractingA1Action X Z π b)
    (u : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (o : q ≫ π ≅ p ≫ u)
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D) [L.Full] [L.Faithful]
    (h : ChartActionTotal A B u q o L) :
      ∃ (zeroMod : A.zeroSection ≫ q ≅ u ≫ B.zeroSection)
        (actMod : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ B.m T s),
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((A.unitIso T).hom.app w) ≫ (actMod T 1).hom.app w =
            (B.unitIso T).hom.app (atTest(q, T).obj w)) ∧
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((A.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(p, T).obj w) =
            (actMod T 0).hom.app w ≫ (B.zeroIso T).hom.app (atTest(q, T).obj w) ≫
              atTest(B.zeroSection, T).map (onTest(o, T) w)) ∧
        (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          (actMod T (s * t)).hom.app w ≫ (B.assocIso T s t).hom.app (atTest(q, T).obj w) =
            atTest(q, T).map ((A.assocIso T s t).hom.app w) ≫
              (actMod T s).hom.app ((A.m T t).obj w) ≫ (B.m T s).map ((actMod T t).hom.app w)) ∧
        (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
            (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T').map (scalarActionPullbackAt p d A.action f s (A.restrictSection f s) w) ≫
              resNat(q, f) ((A.m T s).obj w) ≫ res(Z, f).map ((actMod T s).hom.app w) =
            (actMod T' (f.appTop s)).hom.app (res((schemeStack C), f).obj w) ≫
              (B.m T' (f.appTop s)).map (resNat(q, f) w) ≫
                scalarActionPullbackAt π b B.action f s (B.restrictSection f s) (atTest(q, T).obj w)) := by
  obtain ⟨z, e, hn, hz, hm⟩ := h
  obtain ⟨α, ha, hr⟩ := chartLiftScalarComparisons A B q L e hn
  obtain ⟨β, hb⟩ := chartLiftOrigin (U := U) (Z := Z) L z
  let I (T : Scheme.{0}) := ι Z.toSchPseudofunctor T ⋙ L
  have (T : Scheme.{0}) : (I T).Faithful := by
    have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := Z.toSchPseudofunctor) T
    unfold I
    infer_instance
  have laws := chartComparisonsForArrows A B u q o I (fun T x s => e ⟨T, x⟩ s)
    (fun T y => z.app ⟨T, y⟩) α (fun T x s => ha ⟨T, x⟩ s) β hb hz hm
  exact ⟨β, α, laws.1, laws.2.1, laws.2.2, fun f s w => (hr f s w).symm⟩

end HodgeAtoms.Stack
