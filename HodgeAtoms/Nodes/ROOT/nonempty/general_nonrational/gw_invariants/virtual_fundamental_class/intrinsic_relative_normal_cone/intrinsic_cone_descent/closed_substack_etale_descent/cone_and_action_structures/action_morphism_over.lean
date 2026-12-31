module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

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

/-- A morphism of pointed contracting affine-line actions lying over a map `h` of the bases:
a map of the acted-on stacks over `h` which commutes with the zero sections and with every
scalar action, compatibly with all the comparisons of the two actions. -/
@[blueprint "action_morphism_over"]
structure ActionMorphismOver {S : Scheme.{u}} {X Y Z W : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πW : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π p)
    (h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (B : PointedContractingA1Action Y W πW pY) where
  /-- The map of acted-on stacks. -/
  q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor
  /-- The map lies over `h`. -/
  over : q ≫ π ≅ πW ≫ h
  /-- Compatibility with the zero sections. -/
  zeroMod : B.zeroSection ≫ q ≅ h ≫ A.zeroSection
  /-- Compatibility with every scalar action. -/
  actMod : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)), B.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ A.m T s
  /-- The zero comparison lies over `h`. -/
  zeroMod_over : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(π, T).map (onTest(zeroMod, T) y) ≫ onTest(A.zeroSection_over, T) (atTest(h, T).obj y) =
      onTest(over, T) (atTest(B.zeroSection, T).obj y) ≫
        atTest(h, T).map (onTest(B.zeroSection_over, T) y)
  /-- The action comparisons lie over `h`. -/
  actMod_over : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(π, T).map ((actMod T s).hom.app w) ≫
        scalarOverAt π p A.action A.action_over T s (atTest(q, T).obj w) ≫ onTest(over, T) w =
      onTest(over, T) ((B.m T s).obj w) ≫
        atTest(h, T).map (scalarOverAt πW pY B.action B.action_over T s w)
  /-- Compatibility with the unit comparisons. -/
  respectUnit : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T).map ((B.unitIso T).hom.app w) ≫ (actMod T 1).hom.app w =
      (A.unitIso T).hom.app (atTest(q, T).obj w)
  /-- Compatibility with the zero comparisons. -/
  respectZero : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T).map ((B.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(πW, T).obj w) =
      (actMod T 0).hom.app w ≫ (A.zeroIso T).hom.app (atTest(q, T).obj w) ≫
        atTest(A.zeroSection, T).map (onTest(over, T) w)
  /-- Compatibility with the associativity comparisons. -/
  respectAssoc : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    (actMod T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app (atTest(q, T).obj w) =
      atTest(q, T).map ((B.assocIso T s t).hom.app w) ≫
        (actMod T s).hom.app ((B.m T t).obj w) ≫ (A.m T s).map ((actMod T t).hom.app w)
  /-- The action comparisons commute with restriction of the test scheme. -/
  actMod_natural : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
      (w : W.toSchPseudofunctor.obj ⟨op T⟩),
    atTest(q, T').map (scalarActionPullbackAt πW pY B.action f s (B.restrictSection f s) w) ≫
        resNat(q, f) ((B.m T s).obj w) ≫ res(Z, f).map ((actMod T s).hom.app w) =
      (actMod T' (f.appTop s)).hom.app (res(W, f).obj w) ≫
        (A.m T' (f.appTop s)).map (resNat(q, f) w) ≫
          scalarActionPullbackAt π p A.action f s (A.restrictSection f s) (atTest(q, T).obj w)

end HodgeAtoms.Cones
