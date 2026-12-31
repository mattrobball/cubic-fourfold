module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A lift of a morphism under a stabilizer-preserving map of stacks is unique:
two morphisms between the same objects with the same image differ by an
automorphism mapping to the identity, and stabilizer-preservation kills it.
This is the uniqueness half of the fibre fullness in Stacks Project,
Lemma 106.13.5 (Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_unique"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_unique
    {W X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom W X)
    (hf_stab : IsStabilizerPreserving f)
    (b : Scheme.{u}ᵒᵖ)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩)
    (γ γ' : z ⟶ z')
    (h : (f.app ⟨b⟩).toFunctor.map γ = (f.app ⟨b⟩).toFunctor.map γ') :
    γ = γ' := by
  haveI : IsGroupoid (W.toSchPseudofunctor.obj ⟨b⟩) := W.isGroupoid _
  have hbij := (isStabilizerPreserving_iff f).mp hf_stab b.unop z
  have hauto : (f.app ⟨b⟩).toFunctor.map (γ ≫ inv γ') = 𝟙 _ := by
    simp [h]
  have hid : γ ≫ inv γ' = 𝟙 z :=
    hbij.1 (hauto.trans (((f.app ⟨b⟩).toFunctor.map_id z).symm))
  have hcancel := congrArg (fun δ : z ⟶ z => δ ≫ γ') hid
  simpa using hcancel

end HodgeAtoms.Stack
