module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Evaluate an equivariant map from a represented action at a specified section. -/
def coherentEquivariantMap_at {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) (U : Over S) (s : U ⟶ Q.X)
    (f : CoherentEquivariantMaps G A Q) : F.obj ⟨op U⟩ := by
  let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  let p : SchemeActionLabels G Q := ⟨b, ⟨⟨s⟩⟩⟩
  let x := f.val.obj p
  have e : x.base = b := CategoryTheory.Functor.congr_obj f.property p
  have h₁ := congrArg (fun a => A.action.obj ⟨a⟩) e
  have h₂ : A.action.obj ⟨b⟩ = F.obj ⟨op U⟩ :=
    congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
      A.restrict
  exact (eqToHom (h₁.trans h₂)).toFunctor.obj x.fiber


end HodgeAtoms.Stack
