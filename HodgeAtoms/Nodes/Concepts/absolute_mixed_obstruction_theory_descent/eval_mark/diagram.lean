module

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.eval_mark.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms.Stack
universe u v w

/-- Reconstruct diagrams from marked evaluations. Keep composition as an argument until
the label categories have been specialized, so matching the two naturality laws does
not unfold composition in the total category. -/
theorem markedDiagramOfBaseChange {C E : Type*} [Category* C] [Category* E]
    (L : E → Type*) [∀ y, Category* (L y)] (V : ∀ y, L y ⥤ C)
    (push : ∀ {x y : E}, (x ⟶ y) → L x → L y)
    (t : ∀ {x y : E} (f : x ⟶ y) (k : L x), (V x).obj k ⟶ (V y).obj (push f k))
    (ti : ∀ {x y : E} (f : x ⟶ y) (k : L x), IsIso (t f k))
    (mark : ∀ y, L y → Prop)
    (c : ∀ {X Y Z : E}, (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z))
    (hc : @c = @CategoryStruct.comp E _)
    (ev : ∃ Φ : Cᵒᵖ ⥤ E, ∃ b : ∀ y k, Φ.obj (op ((V y).obj k)) ⟶ y,
      (∀ y k, mark y k → IsIso (b y k)) ∧
      (∀ y {k k' : L y} (m : k ⟶ k'), c (Φ.map ((V y).map m).op) (b y k) = b y k') ∧
      (∀ {x y : E} (f : x ⟶ y) (k : L x), c (Φ.map (t f k).op) (c (b x k) f) = b y (push f k))) :
    ∃ Φ : Cᵒᵖ ⥤ E, ∀ {D : Type v} [Category.{w} D] (Y : D ⥤ E) (e : Dᵒᵖ ⥤ C)
      (l : ∀ x, L (Y.obj x)) (i : ∀ x, (V (Y.obj x)).obj (l x) ≅ e.obj (op x)),
      (∀ x, mark (Y.obj x) (l x)) →
      (∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶ push (Y.map f) (l x),
        ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ t (Y.map f) (l x) = (V (Y.obj y)).map m) →
      Nonempty (e.rightOp ⋙ Φ ≅ Y) := by
  subst c
  obtain ⟨Φ, b, hb, hl, hm⟩ := ev
  refine ⟨Φ, ?_⟩
  intro D inst Y e l i hs ht
  exact markedDiagramFromLabels Φ L V push t ti b hl hm Y e l i
    (fun x => hb (Y.obj x) (l x) (hs x)) ht

/-- Specialize the labels and restrictions while composition is still a variable. -/
theorem markedDiagramWithComposition {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (c : ∀ {X Y Z : StackActionQuotientTotal G A}, (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z))
    (hc : @c = @CategoryStruct.comp (StackActionQuotientTotal G A) _)
    (ev : ∃ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∃ b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y,
      (∀ y k, IsIso (k.fiber.down.as ≫ y.base.fiber.π) → IsIso (b y k)) ∧
      (∀ y {k k' : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)} (a : k ⟶ k'),
        c (Φ.map (y.fiber.val.map a).op) (b y k) = b y k') ∧
      (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        c (Φ.map (totalFiberApp G m k).op) (c (b y k) m) =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k))) :
    ∃ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∀ {D : Type v} [Category.{w} D] (Y : D ⥤ StackActionQuotientTotal G A)
      (e : Dᵒᵖ ⥤ A.action.Grothendieck)
      (l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base))
      (i : ∀ x, (Y.obj x).fiber.val.obj (l x) ≅ e.obj (op x)),
    (∀ x, IsIso ((l x).fiber.down.as ≫ (Y.obj x).base.fiber.π)) →
    (∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (Y.map f).base)).obj (l x),
      ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ totalFiberApp G (Y.map f) (l x) =
        (Y.obj y).fiber.val.map m) → Nonempty (e.rightOp ⋙ Φ ≅ Y) := by
  exact markedDiagramOfBaseChange (C := A.action.Grothendieck) (E := StackActionQuotientTotal G A)
    (fun y => SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (fun (y : StackActionQuotientTotal G A) => y.fiber.val)
    (fun {x y : StackActionQuotientTotal G A} (f : x ⟶ y) =>
      (schemeActionLabelsMap G ((torsorTotalSpace G).map f.base)).obj)
    (@totalFiberApp S G F A) (@totalFiberApp_isIso_of_groupoid S G F A hF)
    (fun y k => IsIso (k.fiber.down.as ≫ y.base.fiber.π))
    (@c) hc ev

/-- A single chart reconstructs any quotient diagram equipped with compatible section labels. -/
theorem markedSectionDiagramIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∀ {D : Type v} [Category.{w} D] (Y : D ⥤ StackActionQuotientTotal G A)
      (e : Dᵒᵖ ⥤ A.action.Grothendieck)
      (l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base))
      (i : ∀ x, (Y.obj x).fiber.val.obj (l x) ≅ e.obj (op x)),
    (∀ x, IsIso ((l x).fiber.down.as ≫ (Y.obj x).base.fiber.π)) →
    (∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (Y.map f).base)).obj (l x),
      ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ totalFiberApp G (Y.map f) (l x) =
        (Y.obj y).fiber.val.map m) → Nonempty (e.rightOp ⋙ Φ ≅ Y) := by
  exact markedDiagramWithComposition G A hF
    (@CategoryStruct.comp (StackActionQuotientTotal G A) _) rfl
    (markedSectionEval_arrows G A hF)

end HodgeAtoms.Stack
