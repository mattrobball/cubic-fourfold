module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_descent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of the fibre of one chart `W` over a scheme, whose images under the chart
map to `X` and under the coarse map to the stack of `U` are two given morphisms. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full"]
theorem glueWellNighAffine_localComparison_full (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (f : StackInGroupoids.Hom W X)
    (hf_et : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hf_sep : IsRepresentableWith IsSeparatedHom f)
    (hf_stab : IsStabilizerPreserving f)
    (U : Scheme.{u})
    (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (b : Scheme.{u}ᵒᵖ)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩)
    (α : (f.app ⟨b⟩).toFunctor.obj z ⟶ (f.app ⟨b⟩).toFunctor.obj z')
    (β : (w.app ⟨b⟩).toFunctor.obj z ⟶ (w.app ⟨b⟩).toFunctor.obj z') :
    ∃ γ : z ⟶ z',
      (f.app ⟨b⟩).toFunctor.map γ = α ∧
      (w.app ⟨b⟩).toFunctor.map γ = β := by
  exact glueWellNighAffine_localComparison_full_affine_descent X W hW f hf_stab U w
    (by
      intro L hL z z' α β
      exact glueWellNighAffine_localComparison_full_affine X hX W hW V hV v hv f hf_et
        hf_sep hf_stab U hU w hw_init (op L) hL z z' α β)
    b z z' α β

end HodgeAtoms.Stack
