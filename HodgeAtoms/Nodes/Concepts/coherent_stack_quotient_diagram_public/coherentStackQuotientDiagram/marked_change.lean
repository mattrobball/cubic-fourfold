module
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.quotientEvaluation_coconeIso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.rules.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.vertical.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chartmap.api
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_arrows.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_identity.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_vertical
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api

import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.evaluation_restrict
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option cleanup.letToHave false

/-- A family of arrows from a chart, over the projected labels and compatible with
both morphisms of labels and morphisms of the presenting category. -/
structure HasMarkedChartArrows {S : Scheme.{u}} (H : Grp (Over S))
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {X : FppfSliceStack S} (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    {E : Type*} [Category E] (p : E ⥤ Over S)
    (Φ : R.action.Grothendieckᵒᵖ ⥤ E) (W : P.CoGrothendieck ⥤ E) : Prop where
  arrows :
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)
    ∃ b : ∀ (t : P.CoGrothendieck) (l : L t),
        Φ.obj (op ((F.obj t).fiber.val.obj l)) ⟶ W.obj t,
      (∀ t l, HEq (p.map (b t l)) (l.fiber.down.as ≫ (F.obj t).base.fiber.π)) ∧
      (∀ t {l l' : L t} (a : l ⟶ l'),
        Φ.map ((F.obj t).fiber.val.map a).op ≫ b t l = b t l') ∧
      ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
        Φ.map (totalFiberApp H (F.map m) l).op ≫ b t l ≫ W.map m =
          b t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (F.map m).base)).obj l)

/-- Transport a family of evaluation arrows through a vertical identification of charts. -/
theorem markedChart_transport_arrows {S : Scheme.{u}} (H : Grp (Over S))
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {X : FppfSliceStack S} (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (P Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (hF : ∀ t, (F.obj t).base.base = t.base)
    (d : P ⟶ Z)
    (J : R.action.Grothendieckᵒᵖ ⥤ Z.CoGrothendieck)
    {E : Type*} [Category E] (p : E ⥤ Over S)
    (W : Z.CoGrothendieck ⥤ E) (hW : W ⋙ p = Pseudofunctor.CoGrothendieck.forget Z)
    (Φ : R.action.Grothendieckᵒᵖ ⥤ E) (i : J ⋙ W ≅ Φ)
    (hi : ∀ x, ∃ h, p.map (i.hom.app x) = eqToHom h) :
    let D := Pseudofunctor.CoGrothendieck.map d
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (F.obj t).base)
    (∃ b : ∀ (t : P.CoGrothendieck) (l : L t),
        J.obj (op ((F.obj t).fiber.val.obj l)) ⟶ D.obj t,
      (∀ t l, HEq (b t l).base (l.fiber.down.as ≫ (F.obj t).base.fiber.π ≫ eqToHom (hF t))) ∧
      (∀ t {l l' : L t} (a : l ⟶ l'),
        J.map ((F.obj t).fiber.val.map a).op ≫ b t l = b t l') ∧
      ∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L t),
        J.map (totalFiberApp H (F.map m) l).op ≫ b t l ≫ D.map m =
          b t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (F.map m).base)).obj l)) →
    HasMarkedChartArrows H (X := X) R P F p Φ (D ⋙ W) := by
  rintro D L ⟨b, hb, hl, hm⟩
  refine ⟨⟨fun t l => i.inv.app _ ≫ W.map (b t l), ?_, ?_, ?_⟩⟩
  · intro t l
    have inv (x) : ∃ h, p.map (i.inv.app x) = eqToHom h := by
      obtain ⟨e, he⟩ := hi x
      refine ⟨e.symm, ?_⟩
      rw [← cancel_epi (p.map (i.hom.app x)), ← p.map_comp, Iso.hom_inv_id_app, p.map_id,
        he, eqToHom_trans, eqToHom_refl]
    obtain ⟨e, he⟩ := inv (op ((F.obj t).fiber.val.obj l))
    have hw := Functor.congr_hom hW (b t l)
    rw [p.map_comp, he]
    refine (eqToHom_comp_heq _ _).trans ?_
    refine ((conj_eqToHom_iff_heq _ _ _ (Functor.congr_obj hW _)).mp hw).trans ?_
    exact (hb t l).trans ((heq_of_eq (Category.assoc _ _ _).symm).trans (comp_eqToHom_heq _ _))
  · intro t l l' a
    rw [← Category.assoc, i.inv.naturality, Functor.comp_map, Category.assoc, ← W.map_comp, hl]
  · intro t t' m l
    rw [Functor.comp_map, Category.assoc (i.inv.app _) _ _, ← Category.assoc, i.inv.naturality,
      Functor.comp_map, Category.assoc, ← W.map_comp, ← W.map_comp, hm]

/-- Vertical isomorphisms of charts compose across a functor over the base. -/
theorem markedChart_vertical_comp {C D U V : Type*} [Category C] [Category D] [Category U] [Category V]
    (E : C ⥤ D) (p : D ⥤ V) (q : C ⥤ V) (he : E ⋙ p = q)
    {J K : U ⥤ C} {Φ : U ⥤ D} (i : J ⋙ E ≅ Φ) (j : K ≅ J)
    (hi : ∀ x, ∃ h, p.map (i.hom.app x) = eqToHom h)
    (hj : ∀ x, ∃ h, q.map (j.hom.app x) = eqToHom h) :
    ∃ k : K ⋙ E ≅ Φ, ∀ x, ∃ h, p.map (k.hom.app x) = eqToHom h := by
  refine ⟨Functor.isoWhiskerRight j E ≪≫ i, fun x => ?_⟩
  obtain ⟨r, hr⟩ := hj x
  obtain ⟨s, hs⟩ := hi x
  have he' := Functor.congr_hom he (j.hom.app x)
  change p.map (E.map (j.hom.app x)) = eqToHom _ ≫ q.map (j.hom.app x) ≫ eqToHom _ at he'
  change ∃ h, p.map (E.map (j.hom.app x) ≫ i.hom.app x) = eqToHom h
  rw [p.map_comp, he', hr, hs, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  exact ⟨_, rfl⟩

/-- Realize the given marked chart for a prescribed identity evaluation cocone. -/
theorem markedChart_realize {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y)
    (hproj : Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (hb_base : ∀ y k, HEq (b y k).base.base (k.fiber.down.as ≫ y.base.fiber.π))
    (hnat_label : ∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k')
    (hnat_morph : ∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) :
    let Z := stackActionQuotientSliceStack G X A
    let Q := stackActionQuotientSlicePresentation G X A
    ∃ (K : A.action.Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck) (k : K ⋙ Q.2.val.functor ≅ Φ),
      K.rightOp ⋙ coGrothendieckReverseFunctor _ Z.property.1 =
        Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp
          (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val ∧
      ∀ x, ∃ h, (stackActionQuotientProjection G A).map (k.hom.app x) = eqToHom h := by
  intro Z Q
  obtain ⟨q, hq, J, i, hJ, hi⟩ := exists_identityEvaluation_markedChart G A X.property.1
    Q.1 Z.property.1 Q.2.val Q.2.property Φ b hproj hb_base hnat_label hnat_morph
  obtain ⟨K, hK, j, hj⟩ := markedChart_identity_vertical G X A q c
    (isTorsorQuotientCoconeEvaluationId_of_arrData G X A q hq) hc J hJ
  obtain ⟨k, hk⟩ := markedChart_vertical_comp Q.2.val.functor (stackActionQuotientProjection G A)
    (Pseudofunctor.CoGrothendieck.forget Q.1) Q.2.property i j hi hj
  exact ⟨K, k, hK, hk⟩

/-- Evaluation gives marked arrows in every vertically identified chart. -/
theorem evalPostPred_transport_chart {S : Scheme.{u}} (H : Grp (Over S))
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {X Z : FppfSliceStack S} (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (F : P.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (hF : ∀ t, (F.obj t).base.base = t.base)
    (c : R.action ⟶ (trivialCoherentAction (yonedaGrp.obj H) Z.val).action)
    (d : P ⟶ Z.val)
    (h : evalPostPred H P F hF c d)
    {C : Type*} [Category C] (B : R.action.Grothendieck ⥤ C)
    (K : Cᵒᵖ ⥤ Z.val.CoGrothendieck)
    (hK : B ⋙ K.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1 =
      Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp
        (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))) Z.val)
    {E : Type*} [Category E] (p : E ⥤ Over S)
    (W : Z.val.CoGrothendieck ⥤ E) (hW : W ⋙ p = Pseudofunctor.CoGrothendieck.forget Z.val)
    (Φ : Cᵒᵖ ⥤ E) (i : K ⋙ W ≅ Φ)
    (hi : ∀ x, ∃ h, p.map (i.hom.app x) = eqToHom h) :
    HasMarkedChartArrows H (X := X) R P F p (B.op ⋙ Φ) (Pseudofunctor.CoGrothendieck.map d ⋙ W) := by
  exact markedChart_transport_arrows H (X := X) R P Z.val F hF d (B.op ⋙ K) p W hW
    (B.op ⋙ Φ) (Functor.isoWhiskerLeft B.op i) (fun x => hi (B.op.obj x))
    (evalPostPred_chart H (X := X) (Z := Z) R P F hF c d h (B.op ⋙ K) hK)

end HodgeAtoms.Stack
