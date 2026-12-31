module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_lift.api
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a chart over the base with natural evaluation arrows, the lifted evaluation cocone admits a realization by a functor whose reversal equals the cocone and whose image under the presentation equivalence is vertically isomorphic to the chart. -/
theorem exists_coconeEvalArrow_markedChart {C D E : Type*} [Category C] [Category D] [Category E]
    (proj : E ⥤ D)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : Dᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (equiv : P.CoGrothendieck ≌ E)
    (hequiv : equiv.functor ⋙ proj = Pseudofunctor.CoGrothendieck.forget P)
    (pF : C ⥤ Dᵒᵖ)
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (hproj : Φ ⋙ proj = (Pseudofunctor.Grothendieck.forget Q ⋙ pF).op ⋙ unopUnop D)
    (L : E → Type*) [∀ y : E, Category (L y)]
    (u : ∀ y : E, L y → Q.Grothendieck)
    (uMap : ∀ (y : E) {l l' : L y}, (l ⟶ l') → (u y l ⟶ u y l'))
    (pushL : ∀ {y y' : E}, (y ⟶ y') → L y → L y')
    (vMap : ∀ {y y' : E} (m : y ⟶ y') (l : L y), u y l ⟶ u y' (pushL m l))
    (b : ∀ (y : E) (l : L y), Φ.obj (op (u y l)) ⟶ y)
    (X₀ : ∀ y : E, L y → D)
    (hX : ∀ (y : E) (l : L y), (pF.obj (u y l).base).unop = X₀ y l)
    (g : ∀ (y : E) (l : L y), X₀ y l ⟶ proj.obj y)
    (hb_base : ∀ (y : E) (l : L y), HEq (proj.map (b y l)) (g y l))
    (hnat_label : ∀ (y : E) {l l' : L y} (a : l ⟶ l'),
      catComp (Φ.map (uMap y a).op) (b y l) = b y l')
    (hnat_morph : ∀ {y y' : E} (m : y ⟶ y') (l : L y),
      catComp (Φ.map (vMap m l).op) (catComp (b y l) m) = b y' (pushL m l)) :
    ∃ (c : Q ⟶ pF.toPseudofunctor.comp P)
      (arr : ∀ (t : P.CoGrothendieck) (l : L (equiv.functor.obj t)),
        (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck) ⟶
        grothMapForgetObj pF Q P c (u (equiv.functor.obj t) l)),
      (∀ t l, HEq (arr t l).base
        (g (equiv.functor.obj t) l ≫ eqToHom (Functor.congr_obj hequiv t)).op) ∧
      (∀ t {l l' : L (equiv.functor.obj t)} (a : l ⟶ l'),
        arr t l ≫ grothMapForget pF Q P c (uMap (equiv.functor.obj t) a) = arr t l') ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : L (equiv.functor.obj t)),
        ({ base := ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).base.op,
           fiber := @inv _ _ _ _ ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).map m).fiber
             ((hP (op t.base)).all_isIso _) } :
          (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t').fiber⟩ : P.Grothendieck) ⟶
          (⟨op ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).base,
            ((Pseudofunctor.CoGrothendieck.map (𝟙 P)).obj t).fiber⟩ : P.Grothendieck)) ≫
          arr t l ≫ grothMapForget pF Q P c (vMap (equiv.functor.map m) l) =
          arr t' (pushL (equiv.functor.map m) l)) ∧
      ∃ (J : Q.Grothendieckᵒᵖ ⥤ P.CoGrothendieck) (i : J ⋙ equiv.functor ≅ Φ),
        J.rightOp ⋙ coGrothendieckReverseFunctor P hP =
          Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp pF P ∧
        ∀ x, ∃ h, proj.map (i.hom.app x) = eqToHom h := by
  obtain ⟨q', θ, hθ_base⟩ :=
    exists_cocone_lift_abstract proj P hP equiv hequiv pF Q hQ Φ hproj
  refine ⟨transportOpOpStrongTrans pF Q P q',
    fun t l => coconeEvalArrow pF Q P hQ hP equiv Φ q' θ t
      (u (equiv.functor.obj t) l) (b (equiv.functor.obj t) l),
    fun t l => coconeEvalArrow_base_heq proj pF Q P hQ hP equiv hequiv Φ q' θ hθ_base t
      (u (equiv.functor.obj t) l) (b (equiv.functor.obj t) l)
      (hX (equiv.functor.obj t) l) (g (equiv.functor.obj t) l) (hb_base (equiv.functor.obj t) l),
    fun t _ _ a => coconeEvalArrow_label_compat pF Q P hQ hP equiv Φ q' θ t
      (uMap (equiv.functor.obj t) a)
      (b (equiv.functor.obj t) _) (b (equiv.functor.obj t) _)
      (hnat_label (equiv.functor.obj t) a),
    fun {t t'} m l => coconeEvalArrow_morph_compat pF Q P hQ hP equiv Φ q' θ m
      (vMap (equiv.functor.map m) l)
      (b (equiv.functor.obj t) l) (b (equiv.functor.obj t') (pushL (equiv.functor.map m) l))
      (hnat_morph (equiv.functor.map m) l),
    coconeLift_markedChart proj P hP equiv.functor pF Q hQ Φ q' θ hθ_base⟩

/-- A marked chart with evaluation arrows natural in both labels and objects gives identity evaluation data for the action quotient and a vertical isomorphism identifying its reversed cocone chart with the given one. -/
theorem exists_identityEvaluation_markedChart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (equiv : P.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hequiv : equiv.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget P)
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
    ∃ qA : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action,
      IdentityEvaluationArrData G A P hP equiv.functor hequiv qA ∧
      ∃ (J : A.action.Grothendieckᵒᵖ ⥤ P.CoGrothendieck) (i : J ⋙ equiv.functor ≅ Φ),
        J.rightOp ⋙ coGrothendieckReverseFunctor P hP =
          Pseudofunctor.Grothendieck.map qA ⋙ grothendieckPrecomp
            (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) P ∧
        ∀ x, ∃ h, (i.hom.app x).base.base = eqToHom h := by
  have hnat_label_cc :
      ∀ (y : StackActionQuotientTotal G A)
        {l l' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : l ⟶ l'),
        catComp (Φ.map (y.fiber.val.map a).op) (b y l) = b y l' :=
    fun y {_ _} a => eq_catComp_of_cs_eq
      (Pseudofunctor.CoGrothendieck.categoryStruct : CategoryStruct (StackActionQuotientTotal G A))
      (saq_cs_eq G A) _ _ _ _ _ _ HEq.rfl HEq.rfl HEq.rfl (hnat_label y a)
  have hnat_morph_cc :
      ∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        catComp (Φ.map (totalFiberApp G m l).op) (catComp (b y l) m) =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l) :=
    fun {y y'} m l => eq_catComp_of_cs_eq
      (Pseudofunctor.CoGrothendieck.categoryStruct : CategoryStruct (StackActionQuotientTotal G A))
      (saq_cs_eq G A)
      (Φ.map (totalFiberApp G m l).op)
      (@CategoryStruct.comp (StackActionQuotientTotal G A)
        Pseudofunctor.CoGrothendieck.categoryStruct _ _ _ (b y l) m)
      (b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l))
      (Φ.map (totalFiberApp G m l).op)
      (catComp (b y l) m)
      (b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l))
      HEq.rfl
      (heq_comp_catComp_of_cs_eq
        (Pseudofunctor.CoGrothendieck.categoryStruct :
          CategoryStruct (StackActionQuotientTotal G A))
        (saq_cs_eq G A) (b y l) m (b y l) m HEq.rfl HEq.rfl)
      HEq.rfl
      (hnat_morph m l)
  obtain ⟨qA, arr, hbase, hlabel, hmorph, chart⟩ := exists_coconeEvalArrow_markedChart
    (stackActionQuotientProjection G A) P hP equiv hequiv
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    A.action (action_fiber_isGroupoid A hF) Φ hproj
    (fun y => SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (fun y l => y.fiber.val.obj l)
    (fun y {_ _} a => y.fiber.val.map a)
    (fun {_ _} m l => (schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj l)
    (fun {_ _} m l => totalFiberApp G m l)
    b
    (fun _ l => l.base.base.unop)
    (fun y l => congrArg (fun u => u.base.unop) (Functor.congr_obj y.fiber.property l))
    (fun y l => l.fiber.down.as ≫ y.base.fiber.π)
    hb_base hnat_label_cc hnat_morph_cc
  exact ⟨qA, IdentityEvaluationArrData.intro G A P hP equiv.functor hequiv qA arr
    (fun t l => (hbase t l).trans (heq_of_eq (congrArg Quiver.Hom.op (Category.assoc _ _ _))))
    hlabel hmorph, chart⟩

end HodgeAtoms.Stack
