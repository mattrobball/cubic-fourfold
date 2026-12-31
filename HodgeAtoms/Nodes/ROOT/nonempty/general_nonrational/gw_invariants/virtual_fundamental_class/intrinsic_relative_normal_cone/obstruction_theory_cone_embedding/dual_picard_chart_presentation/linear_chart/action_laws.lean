module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.action_over

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

set_option backward.isDefEq.respectTransparency false in
/-- A fixed stack map with zero and scalar comparisons satisfying the unit,
zero, multiplication and restriction laws defines a morphism over the base map. -/
theorem actionMorphismOverOfComparisons {S : Scheme.{u}} {X Y Z W : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πW : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π p)
    (h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (B : PointedContractingA1Action Y W πW pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (over : q ≫ π ≅ πW ≫ h)
    (zeroMod : B.zeroSection ≫ q ≅ h ≫ A.zeroSection)
    (actMod : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)), B.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ A.m T s)
    (respectUnit : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T).map ((B.unitIso T).hom.app w) ≫ (actMod T 1).hom.app w =
      (A.unitIso T).hom.app (atTest(q, T).obj w))
    (respectZero : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T).map ((B.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(πW, T).obj w) =
      (actMod T 0).hom.app w ≫ (A.zeroIso T).hom.app (atTest(q, T).obj w) ≫
        atTest(A.zeroSection, T).map (onTest(over, T) w))
    (respectAssoc : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    (actMod T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app (atTest(q, T).obj w) =
      atTest(q, T).map ((B.assocIso T s t).hom.app w) ≫
        (actMod T s).hom.app ((B.m T t).obj w) ≫ (A.m T s).map ((actMod T t).hom.app w))
    (actMod_natural : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
      (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T').map (scalarActionPullbackAt πW pY B.action f s (B.restrictSection f s) w) ≫
        resNat(q, f) ((B.m T s).obj w) ≫ res(Z, f).map ((actMod T s).hom.app w) =
      (actMod T' (f.appTop s)).hom.app (res(W, f).obj w) ≫
        (A.m T' (f.appTop s)).map (resNat(q, f) w) ≫
          scalarActionPullbackAt π p A.action f s (A.restrictSection f s) (atTest(q, T).obj w))
    : ∃ R : ActionMorphismOver A h B, R.q = q ∧ HEq R.over over := by
  have both (T : Scheme.{u}) :
      (∀ y : Y.toSchPseudofunctor.obj ⟨op T⟩,
        atTest(π, T).map (onTest(zeroMod, T) y) ≫ onTest(A.zeroSection_over, T) (atTest(h, T).obj y) =
          onTest(over, T) (atTest(B.zeroSection, T).obj y) ≫
            atTest(h, T).map (onTest(B.zeroSection_over, T) y)) ∧
      (∀ (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
        atTest(π, T).map ((actMod T s).hom.app w) ≫
            scalarOverAt π p A.action A.action_over T s (atTest(q, T).obj w) ≫ onTest(over, T) w =
          onTest(over, T) ((B.m T s).obj w) ≫
            atTest(h, T).map (scalarOverAt πW pY B.action B.action_over T s w)) := by
    let ev {F G : SchPseudofunctor.{u}} {a b : F ⟶ G} (e : a ≅ b) :
        atTest(a, T) ≅ atTest(b, T) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)
    have ev_hom {F G : SchPseudofunctor.{u}} {a b : F ⟶ G} (e : a ≅ b) (x : F.obj ⟨op T⟩) :
        (ev e).hom.app x = (e.hom.as.app ⟨op T⟩).toNatTrans.app x := by simp [ev]
    have main := actionComparisonsOverBase (R := Γ(T, ⊤)) (u := atTest(h, T))
      (π₁ := atTest(πW, T)) (π₂ := atTest(π, T)) (φ := atTest(q, T)) (ev over)
      (m₁ := B.m T) (m₂ := A.m T)
      (e₁ := atTest(B.zeroSection, T)) (e₂ := atTest(A.zeroSection, T))
      (fun s => Functor.isoWhiskerLeft (scalarSectionOnTest πW pY T s) (ev B.action_over))
      (fun s => Functor.isoWhiskerLeft (scalarSectionOnTest π p T s) (ev A.action_over))
      (ev B.zeroSection_over) (ev A.zeroSection_over)
      (B.assocIso T) (A.assocIso T) (B.zeroIso T) (A.zeroIso T)
      (fun s t z => by simpa [ev_hom, scalarOverAt, PointedContractingA1Action.m] using B.coherence.2.2.1 T s t z)
      (fun s t z => by simpa [ev_hom, scalarOverAt, PointedContractingA1Action.m] using A.coherence.2.2.1 T s t z)
      (fun z => by simpa [ev_hom, scalarOverAt, PointedContractingA1Action.m] using B.coherence.2.1 T z)
      (fun z => by simpa [ev_hom, scalarOverAt, PointedContractingA1Action.m] using A.coherence.2.1 T z)
      (actMod T) (ev zeroMod) (respectAssoc T) (fun z => by simpa [ev_hom] using respectZero T z)
    simpa [ev_hom, scalarOverAt, PointedContractingA1Action.m] using main
  exact ⟨⟨q, over, zeroMod, actMod, fun T => (both T).1, fun T => (both T).2,
    respectUnit, respectZero, respectAssoc, actMod_natural⟩, rfl, HEq.rfl⟩

end HodgeAtoms.Cones
