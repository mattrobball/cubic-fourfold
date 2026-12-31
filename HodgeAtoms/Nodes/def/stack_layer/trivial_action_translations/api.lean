module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations
import all HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translations

/-! # Unfolding API for `SendsUnit` -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- Unfolding characterization of `SendsUnit`. -/
theorem sendsUnit_iff {U : Over S}
    {ψ : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))}
    {y : Pseudofunctor.CoGrothendieck
      (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G)))}
    (α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : Pseudofunctor.CoGrothendieck
      (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G)))) ⟶ y)
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base))
    (f : ((trivialTorsorFunctor G).obj U).base ⟶ l.base.base.unop)
    (τ : (trivialPointValues G F (torsorTotalSpace G)
        (d := (trivialTorsorFunctor G).obj U) ψ).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec U)) ⟶
      (trivialPointValues G F (torsorTotalSpace G) y.fiber).obj l) :
    SendsUnit α l f τ ↔
      ∃ ε : l ⟶ imageLabel α.base (unitLabel ((trivialTorsorPointedFamily G).sec U)),
        ε.base.base = f.op ∧
        trivialPointMap G F (torsorTotalSpace G) α
          (unitLabel ((trivialTorsorPointedFamily G).sec U)) =
          τ ≫ (trivialPointValues G F (torsorTotalSpace G) y.fiber).map ε := by
  rfl

end HodgeAtoms.Stack
