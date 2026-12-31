module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_transport
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_whisker
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{u}} {G : Grp (Over S)}
/-- The evaluation chart transports labels across a commuting square of total arrows. -/
theorem markedSectionChartTransportSquares (G : Grp (Over S))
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
        CommSq (Φ.map h.op) (b x k') (b y k) g →
        ∃ m : k ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map g.base)).obj k',
          ∃ (p : k.base = (y.fiber.val.obj k).base) (q : k'.base = (x.fiber.val.obj k').base),
            m.base = eqToHom p ≫ h.base ≫ eqToHom q.symm := by
  refine (markedSectionChartTransport G A hF).elim fun Φ h => h.elim fun b hb =>
    ⟨Φ,b,hb.1,hb.2.1,hb.2.2.1,?_⟩
  intro x y k k' h g sq
  exact hb.2.2.2 k k' h g (coGrotMarkedSquare (Φ.map h.op) (b x k') (b y k) g sq)
end HodgeAtoms.Stack
