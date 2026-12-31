module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor_coherence
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The tensor product `M ⊗ N` of two Cartesian finite locally free modules on a stack `Z`. -/
@[blueprint "stack_finite_locally_free_tensor"]
def stackFiniteLocallyFree_tensor {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z) :
    StackFiniteLocallyFreeModule Z :=
  stackFiniteLocallyFree_ofTrans
    (fun y => M.pullback y ⊗ N.pullback y)
    (fun {y' y} f =>
      letI : (M.pullback y).obj.IsQuasicoherent :=
        letI : (M.pullback y).obj.IsLocallyFree := (M.pullback y).property.1
        inferInstance
      let pbTensor :
          (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y ⊗ N.pullback y) ≅
            (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y) ⊗
              (FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y) :=
        ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree y'.base)
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y ⊗ N.pullback y)) ≪≫
            (Scheme.Modules.pullback f.base).mapIso
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y.base).ι
                (M.pullback y) (N.pullback y)).symm ≪≫
            asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f.base) (M.pullback y).obj (N.pullback y).obj) ≪≫
            MonoidalCategory.tensorIso
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback y)).symm) ≪≫
            Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree y'.base).ι
              ((FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y))
              ((FiniteLocallyFreeSheaf.pullback f.base).obj (N.pullback y)))
      pbTensor ≪≫
        MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f))
    (stackFiniteLocallyFree_tensor_coherence M N).1
    (fun f g => (stackFiniteLocallyFree_tensor_coherence M N).2 f g)

end HodgeAtoms.Stack
