module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_trans
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_core
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_cast_free

/-! # Canonical cocone evaluation for `markedQuotientTrans`

Combines the cast-free cocone core witness `markedQuotientTrans_cocone_core` with the
cast-free criterion `isTorsorQuotientCoconeEvaluation_id_of_core` to prove that
`markedQuotientTrans` satisfies `IsTorsorQuotientCoconeEvaluation (𝟙 G)` at the transported
identity morphism of the slice presentation of `[F/G]`. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option quotPrecheck false in
local notation "unit" U:max =>
  (unitLabel (G := G) (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U))

/-- `markedQuotientTrans` satisfies the canonical torsor quotient cocone evaluation predicate
at the transported identity morphism of the slice presentation of `[F/G]`. -/
theorem markedQuotientTrans_canonical
    (F : FppfSliceStack S)
    (j : F.val ⟶
      (stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1)
    (N : StrictLiftData
      (trivialMapsDiagram G F.val (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F.val ⋙ trivialTorsorFunctor G))
    (mk : ∀ z : F.val.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj (markedPt G N z.base z.fiber)).obj (unit z.base) ≅
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F.val)
          F.property.1).obj (op z))
    (hvert : ∀ z, ∃ h, (mk z).hom.base = eqToHom h)
    (hrel : ∀ {z z' : F.val.CoGrothendieck} (f : z ⟶ z')
        (m : unit z'.base ⟶ imageLabel ((trivialTorsorFunctor G).map f.base) (unit z.base)),
      (mk z').hom ≫
        (actionSectionFunctor (trivialCoherentAction (yonedaGrp.obj G) F.val)
          F.property.1).map f.op ≫
        (mk z).inv ≫ (Functor.Fiber.fiberInclusion.map (N.hom f)).app (unit z.base) =
        (Functor.Fiber.fiberInclusion.obj (markedPt G N z'.base z'.fiber)).map m)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙
        (stackActionQuotientSlicePresentation G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).2.val.functor ≅
      N.functor)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).map (θ.hom.app z) = eqToHom h) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let Zs : FppfSliceStack S :=
      ⟨P.1, stackActionQuotient_isStack G F A P.1 P.2.val P.2.property⟩
    IsTorsorQuotientCoconeEvaluation (𝟙 G) F Zs A
      (markedQuotientTrans G F.property.1 P.2.val j N θ P.2.property hθ)
      ((trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) F.val).symm ▸ 𝟙 P.1) := by
  intro A P Zs
  let _ : ∀ U, IsGroupoid (P.1.obj U) := fun U => Zs.property.1 U.as
  refine isTorsorQuotientCoconeEvaluation_id_of_core G F
    (markedQuotientTrans G F.property.1 P.2.val j N θ P.2.property hθ) ?_
  exact markedQuotientTrans_cocone_core G F.property.1 P.2.val j N mk hvert hrel θ P.2.property hθ

end HodgeAtoms.Stack
