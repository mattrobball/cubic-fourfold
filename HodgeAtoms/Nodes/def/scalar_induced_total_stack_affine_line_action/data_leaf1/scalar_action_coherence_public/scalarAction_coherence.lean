module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow_map_inclusion
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarAction_leftUnit
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarAction_leftZero

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P




/- The arrow induced by scalar action has identity scalar component, base
component `k.base`, and total-stack component `k`. -/



-- The native modification components at points with identity base comparisons.





local notation "μ" => (nativeScalarMul L).hom.as





local notation "ε" => (nativeScalarOne L).hom.as
local notation "ζ" => (nativeScalarZero L).hom.as

set_option backward.isDefEq.respectTransparency false in
/-- The unit, associativity, and zero diagrams for the native action modifications.
The diagrams are evaluated at the representatives with identity base comparisons.
The components are those of natural isomorphisms in each total fibre, and each
modification has its test-restriction square by `Modification.naturality`. -/
@[blueprint "scalar_action_coherence"]
theorem scalarAction_coherence :
    (type_of% (scalarAction_leftUnit L)) ∧
    (type_of% (scalarAction_rightUnit L)) ∧
    (type_of% (scalarAction_associativity L)) ∧
    (type_of% (scalarAction_leftZero L)) ∧
    (type_of% (scalarAction_rightZero L)) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T} (k : e ⟶ e'),
      (type_of% (((ε).app T).toNatTrans.naturality k)) ∧
      (type_of% (((ζ).app T).toNatTrans.naturality k))) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) {a b : (D₂).obj T} (k : a ⟶ b),
      type_of% (((μ).app T).toNatTrans.naturality k)) ∧
    (∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (type_of% ((ε).naturality f)) ∧
      (type_of% ((ζ).naturality f)) ∧
      (type_of% ((μ).naturality f))) := by
  refine ⟨scalarAction_leftUnit L, scalarAction_rightUnit L, scalarAction_associativity L,
    scalarAction_leftZero L, scalarAction_rightZero L, ?_, ?_, ?_⟩
  · intro T e e' k
    exact ⟨((ε).app T).toNatTrans.naturality k, ((ζ).app T).toNatTrans.naturality k⟩
  · intro T a b k
    exact ((μ).app T).toNatTrans.naturality k
  · intro a b f
    exact ⟨(ε).naturality f, (ζ).naturality f, (μ).naturality f⟩

end HodgeAtoms.Stack
