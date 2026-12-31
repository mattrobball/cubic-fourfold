module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.commonChart
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedRecovery
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred.api
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.reverse.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]
  {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}

/-- The actual chart defined by an identity evaluation cocone is fully faithful,
and its image contains every split torsor of the chosen presentation. -/
theorem markedChart_cocone_iso
    (L : Z.val.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (h : ∀ t, (L.functor.obj t).base.base = t.base)
    (a : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (ha : evalPostPred G Z.val L.functor h a (𝟙 _)) :
    ∃ J : A.action.Grothendieckᵒᵖ ⥤ Z.val.CoGrothendieck,
      J.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1 =
        Pseudofunctor.Grothendieck.map a ⋙ grothendieckPrecomp
          (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val ∧
      J.Full ∧ J.Faithful ∧
      ∀ t : Z.val.CoGrothendieck, (∃ s : (L.functor.obj t).base.base ⟶
        ((torsorTotalSpace G).obj (L.functor.obj t).base).X,
        s ≫ (L.functor.obj t).base.fiber.π = 𝟙 _) → J.essImage t := by
  let P := Z.val
  let d : P ⟶ Z.val := 𝟙 _
  obtain ⟨Φ, l, i, base, b, proj, ⟨init⟩, split, sec, vert, lift, hb, _⟩ :=
    exists_stackActionQuotient_markedChart_eval G A X.property.1
  let T := Φ ⋙ L.inverse
  let e : Φ ≅ T ⋙ L.functor := Φ.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft Φ L.counitIso.symm ≪≫ (Functor.associator _ _ _).symm
  let K := Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))
  let F (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :=
    Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp K Z.val
  let D := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (D.obj t).base, (D.obj t).fiber⟩
  let r {t t' : P.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(D.map m).base.op, groupoidInv (Z.property.1 _) (D.map m).fiber⟩
  have lifted : ∀ {x y : A.action.Grothendieck} (f : x ⟶ y),
      ∃ a : l x ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f.op).base)).obj (l y),
        ((i x).hom ≫ f ≫ (i y).inv) ≫ totalFiberApp G (Φ.map f.op) (l y) =
          (Φ.obj (op x)).fiber.val.map a := by
    intro x y f
    obtain ⟨v, _, hv⟩ := lift f
    exact ⟨v, by rw [totalFiberApp_def]; exact hv⟩
  have invert (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
      {x y : StackActionQuotientTotal G A} (u : x ⟶ y) k :
      IsIso ((F c).map (totalFiberApp G u k)) := by
    apply grothendieckIsoOfBaseIso Z.property.1
    change IsIso (K.map (totalFiberApp G u k).base)
    obtain ⟨_, hv⟩ := totalFiberApp_base_eq G u k
    rw [hv]
    infer_instance
  obtain ⟨α, hα, ha₁, ha₂⟩ := ha
  have na {x y : A.action.Grothendieck} (f : x ⟶ y) := markedEvaluation_naturality G L.functor T Φ e l i lifted (F a) (invert a) z
    r α ha₁ (fun m k => by rw [totalFiberApp_def]; exact ha₂ m k) f
  let u (x : A.action.Grothendieck) := e.hom.app (op x)
  let k (x : A.action.Grothendieck) :=
    (schemeActionLabelsMap G ((torsorTotalSpace G).map (u x).base)).obj (l x)
  have iu (x : A.action.Grothendieck) : IsIso (u x) := by unfold u; infer_instance
  have ig (x : A.action.Grothendieck) := totalFiberApp_isIso G (u x) (l x)
  let σ (x : A.action.Grothendieck) := (α (T.obj (op x)) (k x) ≫
    (F a).map (inv (totalFiberApp G (u x) (l x)))) ≫ (F a).map (i x).hom
  have hi (x : A.action.Grothendieck) : IsIso (σ x).base := by
    have hχ : IsIso (α (T.obj (op x)) (k x)).base :=
      markedSection_baseIso G (u x) (l x) x.base.base.unop (Functor.congr_obj proj (op x))
        (congrArg (fun p => (K.obj p).unop) (base x)) (sec x) (h (T.obj (op x))) _
        (congrArg K.obj (Functor.congr_obj (L.functor.obj (T.obj (op x))).fiber.property (k x)))
        (hα _ _)
    let B := F a ⋙ Pseudofunctor.Grothendieck.forget Z.val
    change IsIso (((α (T.obj (op x)) (k x)).base ≫
      B.map (inv (totalFiberApp G (u x) (l x)))) ≫ B.map (i x).hom)
    infer_instance
  obtain ⟨J, hJ, uniq⟩ := coGrothendieckReverse_chart Z.val Z.property.1 (F a)
  have rev : T.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1 ≅ F a := by
    haveI hσ (x) : IsIso (σ x) := grothendieckIsoOfBaseIso Z.property.1 _ (hi x)
    refine NatIso.ofComponents (fun x => asIso (σ x)) ?_
    intro x y f
    have hn : σ x ≫ (F a).map f = r (T.map f.op) ≫ σ y := na f
    have hrev : r (T.map f.op) =
        (T.rightOp ⋙ coGrothendieckReverseFunctor Z.val Z.property.1).map f := by
      exact coGrothRev_map_id Z.property.1 (T.map f.op)
    rw [hrev] at hn
    exact hn.symm
  obtain ⟨eJ⟩ := uniq T rev
  obtain ⟨ff, fa⟩ := markedChart_fullyFaithful G X.property.1 Φ l i base init split vert lift
  have : T.Full := inferInstanceAs (Φ ⋙ L.inverse).Full
  have : T.Faithful := inferInstanceAs (Φ ⋙ L.inverse).Faithful
  refine ⟨J, hJ, Functor.Full.of_iso eJ.symm, Functor.Faithful.of_iso eJ.symm, ?_⟩
  rintro t ⟨s, hs⟩
  obtain ⟨x, ⟨ex⟩⟩ := markedChart_split_image G X.property.1 Φ b proj hb (L.functor.obj t) s hs
  exact ⟨x, ⟨eJ.app x ≪≫ L.inverse.mapIso ex ≪≫ L.unitIso.symm.app t⟩⟩

end HodgeAtoms.Stack
