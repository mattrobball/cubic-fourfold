module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection.api
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_is_stack

import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms.Stack
universe u v w

/-- The projection reflects invertibility of the base map of an evaluation arrow. -/
theorem markedSectionEval_isIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {X Y : StackActionQuotientTotal G A} (b : X ⟶ Y) {U : Over S} (g : U ⟶ Y.base.base)
    (h : X.base.base = U) (he : HEq b.base.base g) (hi : IsIso g) : IsIso b := by
  have : (stackActionQuotientProjection G A).IsFiberedInGroupoids :=
    (Functor.isFiberedInGroupoids_iff _).mpr
      ⟨inferInstance, stackActionQuotientProjection_fibres_groupoid G A hF⟩
  subst U
  have : IsIso ((stackActionQuotientProjection G A).map b) := by
    change IsIso b.base.base
    rwa [eq_of_heq he]
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso
    (stackActionQuotientProjection G A) ((stackActionQuotientProjection G A).map b) b

/-- Cancellation of an invertible restriction combines the two evaluation triangles. -/
theorem markedSection_triangle {C E : Type*} [Category* C] [Category* E] (Φ : Cᵒᵖ ⥤ E)
    {a b c d z : C} {X Y : E} (i : a ≅ c) (j : b ≅ d) (f : d ⟶ c)
    (t : a ⟶ z) [IsIso t] (m : b ⟶ z)
    (p : Φ.obj (op a) ⟶ X) (q : Φ.obj (op b) ⟶ Y) (r : X ⟶ Y)
    (h : (j.hom ≫ f ≫ i.inv) ≫ t = m)
    (step : Φ.map m.op ≫ q = Φ.map t.op ≫ p ≫ r) :
    Φ.map f.op ≫ Φ.map j.hom.op ≫ q = (Φ.map i.hom.op ≫ p) ≫ r := by
  rw [← h, op_comp, Functor.map_comp, Category.assoc] at step
  have eq := (cancel_epi (Φ.map t.op)).mp step
  rw [Category.assoc, ← eq, ← Category.assoc (Φ.map i.hom.op), ← Functor.map_comp, ← op_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, op_comp,
    Functor.map_comp, Category.assoc]

/-- Restriction at a label is invertible for an arbitrary arrow of equivariant maps. -/
theorem totalFiberApp_isIso_of_groupoid {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {X Y : StackActionQuotientTotal G A} (f : X ⟶ Y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj X.base)) :
    IsIso (totalFiberApp G f l) := by
  rw [totalFiberApp_def]
  have : IsIso (C := CoherentEquivariantMaps G A ((torsorTotalSpace G).obj X.base))
      f.fiber := (coherentEquivariantMapFibreGroupoid G A hF _).all_isIso _
  have := Functor.map_isIso Functor.Fiber.fiberInclusion f.fiber
  exact NatIso.isIso_app_of_isIso (Functor.Fiber.fiberInclusion.map f.fiber) l

/-- Evaluation of a marked chart at a section label lies over an isomorphism. -/
theorem markedSectionEval_labelIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A)
    (proj : Φ ⋙ stackActionQuotientProjection G A =
        (Pseudofunctor.Grothendieck.forget A.action ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (Y : StackActionQuotientTotal G A)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj Y.base))
    (b : Φ.obj (op (Y.fiber.val.obj l)) ⟶ Y)
    (hb : HEq b.base.base (l.fiber.down.as ≫ Y.base.fiber.π))
    (hs : IsIso (l.fiber.down.as ≫ Y.base.fiber.π)) : IsIso b := by
  have h₁ : (Φ.obj (op (Y.fiber.val.obj l))).base.base =
      (Y.fiber.val.obj l).base.base.unop :=
    Functor.congr_obj proj _
  have h₂ : (Y.fiber.val.obj l).base = l.base :=
    Functor.congr_obj Y.fiber.property _
  exact markedSectionEval_isIso G A hF b _
    (h₁.trans (congrArg (fun z => z.base.unop) h₂)) hb hs

/-- Factorization through invertible restrictions gives a natural diagram comparison. -/
theorem markedSection_isoOfTriangles {C E D : Type*} [Category* C] [Category* E] [Category* D]
    (Φ : Cᵒᵖ ⥤ E) (Y : D ⥤ E) (e : Dᵒᵖ ⥤ C) (a : D → C)
    (i : ∀ x, a x ≅ e.obj (op x)) (b : ∀ x, Φ.obj (op (a x)) ⟶ Y.obj x)
    (bi : ∀ x, IsIso (b x))
    (ht : ∀ {x y : D} (f : x ⟶ y), ∃ (z : C) (t : a x ⟶ z) (m : a y ⟶ z),
      IsIso t ∧ ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ t = m ∧
      Φ.map m.op ≫ b y = Φ.map t.op ≫ b x ≫ Y.map f) :
    Nonempty (e.rightOp ⋙ Φ ≅ Y) := by
  refine ⟨NatIso.ofComponents (fun x => Φ.mapIso (i x).op ≪≫ asIso (b x)) ?_⟩
  intro x y f
  obtain ⟨z, t, m, ht', h, step⟩ := ht f
  exact markedSection_triangle Φ (i x) (i y) (e.map f.op) t m (b x) (b y) (Y.map f) h step

/-- The evaluation arrows of a common chart are invertible at sections and natural in both variables. -/
theorem markedSectionEval_arrows {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∃ b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y,
      (∀ y k, IsIso (k.fiber.down.as ≫ y.base.fiber.π) → IsIso (b y k)) ∧
      (∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        Φ.map (y.fiber.val.map a).op ≫ b y k = b y k') ∧
      (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) := by
  rcases exists_stackActionQuotient_markedChart_eval G A hF with
    ⟨Φ, l₀, i₀, base, b, spec⟩
  refine ⟨Φ, b, ?_, spec.2.2.2.2.2.2.2.2⟩
  intro y k hs
  exact markedSectionEval_labelIso G A hF Φ spec.1 y k (b y k) (spec.2.2.2.2.2.2.1 y k) hs

/-- One compatible arrow supplies the factorization through an invertible restriction. -/
theorem markedSectionEval_step {C E : Type*} [Category* C] [Category* E] (Φ : Cᵒᵖ ⥤ E)
    {a b z : C} {X Y : E} (g : b ⟶ a) (t : a ⟶ z) (m : b ⟶ z)
    (p : Φ.obj (op a) ⟶ X) (q : Φ.obj (op b) ⟶ Y) (r : X ⟶ Y)
    (w : Φ.obj (op z) ⟶ Y) (hi : IsIso t) (h : g ≫ t = m)
    (hl : Φ.map m.op ≫ q = w) (hm : Φ.map t.op ≫ p ≫ r = w) :
    ∃ (z : C) (t : a ⟶ z) (m : b ⟶ z),
      IsIso t ∧ g ≫ t = m ∧ Φ.map m.op ≫ q = Φ.map t.op ≫ p ≫ r :=
  ⟨z, t, m, hi, h, hl.trans hm.symm⟩

/-- Reconstruction for a family of label categories with natural evaluation arrows. -/
theorem markedDiagramFromLabels {C E : Type*} [Category* C] [Category* E]
    (Φ : Cᵒᵖ ⥤ E) (L : E → Type*) [∀ y, Category* (L y)] (V : ∀ y, L y ⥤ C)
    (push : ∀ {x y : E}, (x ⟶ y) → L x → L y)
    (t : ∀ {x y : E} (f : x ⟶ y) (k : L x), (V x).obj k ⟶ (V y).obj (push f k))
    (ti : ∀ {x y : E} (f : x ⟶ y) (k : L x), IsIso (t f k))
    (b : ∀ y k, Φ.obj (op ((V y).obj k)) ⟶ y)
    (hl : ∀ y {k k' : L y} (m : k ⟶ k'), Φ.map ((V y).map m).op ≫ b y k = b y k')
    (hm : ∀ {x y : E} (f : x ⟶ y) (k : L x), Φ.map (t f k).op ≫ b x k ≫ f = b y (push f k))
    {D : Type*} [Category* D] (Y : D ⥤ E) (e : Dᵒᵖ ⥤ C)
    (l : ∀ x, L (Y.obj x)) (i : ∀ x, (V (Y.obj x)).obj (l x) ≅ e.obj (op x))
    (bi : ∀ x, IsIso (b (Y.obj x) (l x)))
    (ht : ∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶ push (Y.map f) (l x),
      ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ t (Y.map f) (l x) = (V (Y.obj y)).map m) :
    Nonempty (e.rightOp ⋙ Φ ≅ Y) := by
  refine markedSection_isoOfTriangles Φ Y e (fun x => (V (Y.obj x)).obj (l x))
    i (fun x => b (Y.obj x) (l x)) bi ?_
  intro x y f
  obtain ⟨m, h⟩ := ht f
  exact markedSectionEval_step Φ ((i y).hom ≫ e.map f.op ≫ (i x).inv)
    (t (Y.map f) (l x)) ((V (Y.obj y)).map m)
    (b (Y.obj x) (l x)) (b (Y.obj y) (l y)) (Y.map f)
    (b (Y.obj y) (push (Y.map f) (l x)))
    (ti (Y.map f) (l x)) h (hl (Y.obj y) m) (hm (Y.map f) (l x))

end HodgeAtoms.Stack
