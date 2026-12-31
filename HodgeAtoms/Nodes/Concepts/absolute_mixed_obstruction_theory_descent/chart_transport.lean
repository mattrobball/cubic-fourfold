module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.eval_mark.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedTriangle

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{u}} {G : Grp (Over S)}
set_option quotPrecheck false in
local notation "Labels" x:max => SchemeActionLabels G ((torsorTotalSpace G).obj (x).base)
set_option quotPrecheck false in
local notation "push" m:max => schemeActionLabelsMap G ((torsorTotalSpace G).map (m).base)

/-- Postcomposing a label arrow in a commutative square of the quotient
transports its endpoints and keeps its group label. -/
theorem markedSectionComparisonLabel
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
    {X Y X' Y' : StackActionQuotientTotal G A}
    (f : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y) (g : X ⟶ Y)
    (sq : f ≫ v = u ≫ g)
    {l : Labels Y'} {l' : Labels X'} {k : Labels Y} {k' : Labels X}
    (h : l ⟶ (push f).obj l') (e : (push v).obj l = k) (e' : (push u).obj l' = k') :
    ∃ m : k ⟶ (push g).obj k', ∃ (p : k.base = l.base) (q : k'.base = l'.base),
      m.base = eqToHom p ≫ h.base ≫ eqToHom q.symm := by
  subst k k'
  have E : (push v).obj ((push f).obj l') = (push g).obj ((push u).obj l') := by
    rw [quotientTotal_push_comp, quotientTotal_push_comp, sq]
  refine ⟨(push v).map h ≫ eqToHom E, rfl, rfl, ?_⟩
  have hb : (eqToHom E).base = eqToHom (congrArg Grothendieck.base E) := by
    exact eqToHom_map (Grothendieck.forget _) E
  change h.base ≫ (eqToHom E).base = 𝟙 _ ≫ h.base ≫ 𝟙 _
  rw [Category.id_comp]
  exact congrArg (h.base ≫ ·) hb

/-- The evaluation arrows of a common chart are invertible at sections and transport the group labels. -/
theorem markedSectionChartTransport (G : Grp (Over S))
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
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k)) ∧
      ∀ {x y : StackActionQuotientTotal G A}
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
        (k' : SchemeActionLabels G ((torsorTotalSpace G).obj x.base))
        (h : y.fiber.val.obj k ⟶ x.fiber.val.obj k') (g : x ⟶ y),
        Φ.map h.op ≫ b y k = b x k' ≫ g →
        ∃ m : k ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map g.base)).obj k',
          ∃ (p : k.base = (y.fiber.val.obj k).base) (q : k'.base = (x.fiber.val.obj k').base),
            m.base = eqToHom p ≫ h.base ≫ eqToHom q.symm := by
  obtain ⟨Φ, l, i, base, b, proj, _, _, _, _, lift, hb, spec, hl, hn⟩ :=
    exists_stackActionQuotient_markedChart_eval G A hF
  refine ⟨Φ, b, fun y k hs => markedSectionEval_labelIso G A hF Φ proj y k
    (b y k) (hb y k) hs, hl, hn, ?_⟩
  intro x y k k' h g sq
  obtain ⟨a, ha, _⟩ := lift h
  obtain ⟨e, _⟩ := spec y k
  obtain ⟨e', _⟩ := spec x k'
  obtain ⟨m, p, q, hm⟩ := markedSectionComparisonLabel (Φ.map h.op) (b x k') (b y k) g sq a e e'
  refine ⟨m, p.trans (base _),
    q.trans (base _), ?_⟩
  rw [hm, ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end HodgeAtoms.Stack
