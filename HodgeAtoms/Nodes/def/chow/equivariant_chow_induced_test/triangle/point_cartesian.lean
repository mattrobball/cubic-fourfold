module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.quotient_square
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.op_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.label_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.precomp_descent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.point_square
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Q(" G "," X "," A ")" => stackActionQuotientSliceStack G X A

local notation "P" => Pseudofunctor.Grothendieck.forget
local notation "N" => Pseudofunctor.Grothendieck.map

/-- Perform the conversion from restricted actions to precomposition for
an abstract group presheaf, before applying descent to the quotient. -/
theorem labelledPrecomp_action_descent {S : Scheme.{u}} {H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    {U V : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}} (ρ : H ⟶ H)
    (A : CoherentGroupPresheafAction H U) (B : CoherentGroupPresheafAction H V)
    (t : A.action ⟶ B.action) (l : (A.restrictGroup ρ).action ⟶ (B.restrictGroup ρ).action)
    (hU : ∀ x, IsGroupoid (U.obj ⟨x⟩))
    (fb : (P B.action).Full) (gb : (P B.action).Faithful)
    (ft : (P ((B.restrictGroup ρ).action)).Full) (gt : (P ((B.restrictGroup ρ).action)).Faithful)
    (X Y Z W : FppfSliceStack S)
    (a : X.val ⟶ Y.val) (b : X.val ⟶ Z.val) (c : Y.val ⟶ W.val) (d : Z.val ⟶ W.val)
    (I : ((A.restrictGroup ρ).action).Grothendieckᵒᵖ ⥤ X.val.CoGrothendieck) (J : A.action.Grothendieckᵒᵖ ⥤ Y.val.CoGrothendieck)
    (L : ((B.restrictGroup ρ).action).Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck) (M : B.action.Grothendieckᵒᵖ ⥤ W.val.CoGrothendieck)
    (fi : I.Full) (gi : I.Faithful) (fj : J.Full) (gj : J.Faithful) (fl : L.Full) (gl : L.Faithful) (fm : M.Full) (gm : M.Faithful)
    (hf : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ Pseudofunctor.CoGrothendieck.forget X.val))
    (hI : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget X.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : I.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget X.val).IsHomLift l m)
    (hJ : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget Y.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : J.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget Y.val).IsHomLift l m)
    (hL : ∀ U (t : (Pseudofunctor.CoGrothendieck.forget Z.val).Fiber U), ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃l : V ⟶ U⦄, R l →
      ∃ x, ∃ m : L.obj x ⟶ t.val, (Pseudofunctor.CoGrothendieck.forget Z.val).IsHomLift l m)
    (u : (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action).op ⋙ J ≅ I ⋙ Pseudofunctor.CoGrothendieck.map a) (v : (N l).op ⋙ L ≅ I ⋙ Pseudofunctor.CoGrothendieck.map b)
    (r : (N t).op ⋙ M ≅ J ⋙ Pseudofunctor.CoGrothendieck.map c) (s : (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) B.action).op ⋙ M ≅ L ⋙ Pseudofunctor.CoGrothendieck.map d)
    (hu : ∀ x, ∃ h, (u.hom.app x).base = eqToHom h)
    (hv : ∀ x, ∃ h, (v.hom.app x).base = eqToHom h)
    (hr : ∀ y, ∃ h, (r.hom.app y).base = eqToHom h)
    (hs : ∀ z, ∃ h, (s.hom.app z).base = eqToHom h)
    (pm : M ⋙ Pseudofunctor.CoGrothendieck.forget W.val =
      (P B.action ⋙ Grothendieck.forget (deloopedPresheaf H)).op ⋙ unopUnop (Over S)) :
    Nonempty (TwoCartesianSquareAt c d a b) := by
  let K := Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  exact @labelledPrecomp_descent S _ _ _ _ A.action B.action K t l
    (action_fiber_isGroupoid A hU) fb gb ft gt X Y Z W a b c d
    I J L M fi gi fj gj fl gl fm gm hf hI hJ hL u v r s hu hv hr hs
    ((Grothendieck.forget (deloopedPresheaf H)).op ⋙ unopUnop (Over S)) pm

/-- Change of group is Cartesian over change of group at the point.
The comparisons on the labelled charts determine the cell of the square. -/
theorem changeGroupMap_point_slice_cartesian {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [ModObj G.X (Over.mk (𝟙 S))] (ρ : G ⟶ G)
    (X Y : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (hB : B.action = (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u,u+1}).toPseudofunctor')
    (t : A.action ⟶ B.action)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,A).val).action)
    (d : B.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,Y,B).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X Q(G,X,A) A c (𝟙 _))
    (hd : IsTorsorQuotientCoconeEvaluationId G Y Q(G,Y,B) B d (𝟙 _)) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let T := B.restrictGroup (yonedaGrp.map ρ)
    let s := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) t
    ∀ (c' : R.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,X,R).val).action)
      (d' : T.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Q(G,Y,T).val).action),
    IsTorsorQuotientCoconeEvaluationId G X Q(G,X,R) R c' (𝟙 _) →
    IsTorsorQuotientCoconeEvaluationId G Y Q(G,Y,T) T d' (𝟙 _) →
    Nonempty (TwoCartesianSquareAt (stackActionQuotientSliceMap G X Y A B t)
      (torsorQuotientCoconeDescentMap ρ Y Q(G,Y,B) B d)
      (torsorQuotientCoconeDescentMap ρ X Q(G,X,A) A c)
      (stackActionQuotientSliceMap G X Y R T s)) := by
  intro R T s
  intro c' d' hc' hd'
  obtain ⟨I, hi⟩ := markedChart_full_cover G X R c' hc'
  obtain ⟨J, hj⟩ := markedChart_full_cover G X A c hc
  obtain ⟨L, hl⟩ := markedChart_full_cover G Y T d' hd'
  obtain ⟨M, hm⟩ := markedChart_identity G Y B d hd
  obtain ⟨u, hu⟩ := markedChart_change G ρ X A c c' hc' I J hi.1 hj.1
  obtain ⟨v, hv⟩ := markedChart_quotient_map G X Y R T s c' d' hc' hd' I L hi.1 hl.1
  obtain ⟨r, hr⟩ := markedChart_quotient_map G X Y A B t c d hc hd J M hj.1 hm.1
  obtain ⟨w, hw⟩ := markedChart_change G ρ Y B d d' hd' L M hl.1 hm.1
  have hb := point_label_projection G B.action hB
  have ht := point_label_projection G T.action ((point_action_restrictGroup ρ B hB).trans hB)
  exact @labelledPrecomp_action_descent S _ _ _ (yonedaGrp.map ρ) A B t s
    X.property.1 hb.1 hb.2 ht.1 ht.2
    Q(G,X,R) Q(G,X,A) Q(G,Y,T) Q(G,Y,B)
    (torsorQuotientCoconeDescentMap ρ X Q(G,X,A) A c) (stackActionQuotientSliceMap G X Y R T s)
    (stackActionQuotientSliceMap G X Y A B t) (torsorQuotientCoconeDescentMap ρ Y Q(G,Y,B) B d)
    I J L M hi.2.2.1 hi.2.2.2.1 hj.2.2.1 hj.2.2.2.1 hl.2.2.1 hl.2.2.2.1 hm.2.2.1 hm.2.2.2.1
    hi.2.2.2.2.1 hi.2.2.2.2.2 hj.2.2.2.2.2 hl.2.2.2.2.2 u v r w hu hv hr hw hm.2.1
end HodgeAtoms.Stack
