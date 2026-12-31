module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.identity.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Non-projection wrapper around `CategoryStruct.comp` so kernel `is_def_eq` compares
arguments before reducing composition on heavy `CoGrothendieck` categories. -/
def catComp {E : Type*} [Category E] {x y z : E} (f : x ⟶ y) (g : y ⟶ z) : x ⟶ z :=
  f ≫ g

/-- Definitional equality between `CoGrothendieck.categoryStruct` and `category.toCategoryStruct`
proved on a free pseudofunctor `Efun`. -/
theorem coGroth_cs_eq {B : Type*} [Category B]
    (Efun : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, w}) :
    (Pseudofunctor.CoGrothendieck.categoryStruct (F := Efun)) =
      (Pseudofunctor.CoGrothendieck.category (F := Efun)).toCategoryStruct := by
  rfl

/-- Specialization of `coGroth_cs_eq` to `StackActionQuotientTotal G A`. -/
theorem saq_cs_eq {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) :
    (Pseudofunctor.CoGrothendieck.categoryStruct :
      CategoryStruct (StackActionQuotientTotal G A)) =
      (inferInstance : Category (StackActionQuotientTotal G A)).toCategoryStruct :=
  coGroth_cs_eq (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')

/-- Heterogeneous equality between composition in `cs` and `catComp`, proved by substituting
`cs = inst.toCategoryStruct` on a free category `E`. -/
theorem heq_comp_catComp_of_cs_eq {E : Type*} [inst : Category E]
    (cs : CategoryStruct E) (hcs : cs = inst.toCategoryStruct)
    {x y z : E}
    (f : @Quiver.Hom E cs.toQuiver x y) (g : @Quiver.Hom E cs.toQuiver y z)
    (f' : @Quiver.Hom E inst.toCategoryStruct.toQuiver x y)
    (g' : @Quiver.Hom E inst.toCategoryStruct.toQuiver y z)
    (hf : HEq f f') (hg : HEq g g') :
    HEq (@CategoryStruct.comp E cs _ _ _ f g) (catComp f' g') := by
  subst hcs
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact HEq.rfl

/-- Transport a binary composition equality from a `CategoryStruct` to `catComp`. -/
theorem eq_catComp_of_cs_eq {E : Type*} [inst : Category E]
    (cs : CategoryStruct E) (hcs : cs = inst.toCategoryStruct)
    {x y z : E}
    (f : @Quiver.Hom E cs.toQuiver x y) (g : @Quiver.Hom E cs.toQuiver y z)
    (h : @Quiver.Hom E cs.toQuiver x z)
    (f' : @Quiver.Hom E inst.toCategoryStruct.toQuiver x y)
    (g' : @Quiver.Hom E inst.toCategoryStruct.toQuiver y z)
    (h' : @Quiver.Hom E inst.toCategoryStruct.toQuiver x z)
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    (heq : @CategoryStruct.comp E cs _ _ _ f g = h) :
    catComp f' g' = h' := by
  subst hcs
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  exact heq

/-- Variant of `exists_coconeEvalArrow_all` phrased with `catComp` so callers over concrete
`CoGrothendieck` categories never trigger kernel projection reduction of `CategoryStruct.comp`. -/
theorem exists_coconeEvalArrow_catComp {C D E : Type*} [Category C] [Category D] [Category E]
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
          arr t' (pushL (equiv.functor.map m) l)) :=
  exists_coconeEvalArrow_all proj P hP equiv hequiv pF Q hQ Φ hproj L u uMap pushL vMap b X₀ hX g
    hb_base hnat_label hnat_morph

/-- Construct an equivariant cocone and its `IdentityEvaluationArrData` over any groupoid-valued
stack `P` equipped with an equivalence `equiv : P.CoGrothendieck ≌ StackActionQuotientTotal G A`
compatible with projections to `Over S`. -/
theorem exists_identityEvaluationArrData {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (equiv : P.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (hequiv : equiv.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget P) :
    ∃ qA : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) P).action,
      IdentityEvaluationArrData G A P hP equiv.functor hequiv qA := by
  obtain ⟨Φ, _, _, _, b, hproj, _, _, _, _, _, hb_base, _, hnat_label, hnat_morph⟩ :=
    exists_stackActionQuotient_markedChart_eval G A hF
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
  obtain ⟨qA, arr, hbase, hlabel, hmorph⟩ := exists_coconeEvalArrow_catComp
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
    hlabel hmorph⟩

/-- For a coherent action of a flat affine group scheme locally of finite presentation on an fppf
slice stack, there exists a concrete equivariant cocone into its quotient slice presentation whose
evaluation is the identity morphism. -/
theorem exists_identityEvaluationCocone_concrete {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1,
    IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _) := by
  obtain ⟨qA, h⟩ := exists_identityEvaluationArrData G A X.property.1
    (stackActionQuotientSlicePresentation G X A).1
    (stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property).1
    (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G X A).2.property
  exact ⟨qA, isTorsorQuotientCoconeEvaluationId_of_arrData G X A qA h⟩

end HodgeAtoms.Stack
