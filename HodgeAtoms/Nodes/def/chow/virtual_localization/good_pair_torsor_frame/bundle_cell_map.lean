module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
variable {X Y : StackInGroupoids.{u}} {f g : StackInGroupoids.Hom Y X}
  (e : @Iso _ Pseudofunctor.StrongTrans.homCategory f g) (E : StackFiniteLocallyFreeModule X)

/-- Restriction along the components of an invertible modification. -/
def dmBundleCellMap : (stackFiniteLocallyFree_pullback g E).carrier ⟶
    (stackFiniteLocallyFree_pullback f E).carrier := by
  refine ⟨{ app := fun y => ?_, naturality := fun {y' y} k => ?_ }⟩
  · exact E.carrier.val.map (totalModificationComponent e y.unop).hom.op
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h := congrArg (fun a => E.carrier.val.presheaf.map a.op x)
      (totalModificationComponent_naturality e k.unop)
    simp only [op_comp, Functor.map_comp] at h
    exact h.symm

end HodgeAtoms
