module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor_identity_coherence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor_composition_coherence
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Identity and composition cocycle laws for the scheme-level transition isomorphisms of the
tensor product of two Cartesian finite locally free modules on a stack `Z`. -/
@[blueprint "stack_finite_locally_free_tensor_coherence"]
theorem stackFiniteLocallyFree_tensor_coherence {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z) :
    let pbTensor : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
        (FiniteLocallyFreeSheaf.pullback f).obj (A ⊗ B) ≅
          (FiniteLocallyFreeSheaf.pullback f).obj A ⊗ (FiniteLocallyFreeSheaf.pullback f).obj B :=
      fun {T' T} f A B =>
        letI : A.obj.IsQuasicoherent :=
          letI : A.obj.IsLocallyFree := A.property.1
          inferInstance
        ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree T')
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (A ⊗ B)) ≪≫
            (Scheme.Modules.pullback f).mapIso
              (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι A B).symm ≪≫
            asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) A.obj B.obj) ≪≫
            MonoidalCategory.tensorIso
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f A).symm)
              (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f B).symm) ≪≫
            Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι
              ((FiniteLocallyFreeSheaf.pullback f).obj A)
              ((FiniteLocallyFreeSheaf.pullback f).obj B))
    let trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).obj (M.pullback y ⊗ N.pullback y) ≅
          M.pullback y' ⊗ N.pullback y' :=
      fun f => pbTensor f.base (M.pullback _) (N.pullback _) ≪≫
        MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M f)
          (stackFiniteLocallyFree_trans N f)
    (∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (M.pullback y ⊗ N.pullback y)) ∧
    (∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app
            (M.pullback y ⊗ N.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) := by
  constructor
  · exact stackFiniteLocallyFree_tensor_identity_coherence M N
  · exact stackFiniteLocallyFree_tensor_composition_coherence M N

end HodgeAtoms.Stack
