module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

/-- The comparison of lifts induces a comparison of their images in the base,
with explicit components along the two chart squares. -/
theorem bigJFixed_ambient_baseCell {B C S D₁ D₂ X₁ X₂ : StackInGroupoids.{0}}
    {p : St[B] ⟶ St[C]} {w₁ : St[X₁] ⟶ St[C]} {w₂ : St[X₂] ⟶ St[C]}
    {v₁ : St[D₁] ⟶ St[B]} {v₂ : St[D₂] ⟶ St[B]}
    {s₁ : St[D₁] ⟶ St[X₁]} {s₂ : St[D₂] ⟶ St[X₂]}
    {Y₁ : St[S] ⟶ St[D₁]} {Y₂ : St[S] ⟶ St[D₂]}
    {q₁ : St[S] ⟶ St[X₁]} {q₂ : St[S] ⟶ St[X₂]}
    (χ₁ : v₁ ≫ p ≅ s₁ ≫ w₁) (χ₂ : v₂ ≫ p ≅ s₂ ≫ w₂)
    (a₁ : Y₁ ≫ s₁ ≅ q₁) (a₂ : Y₂ ≫ s₂ ≅ q₂)
    (η : Y₁ ≫ v₁ ≅ Y₂ ≫ v₂) :
    ∃ b : q₁ ≫ w₁ ≅ q₂ ≫ w₂, ∀ V (z : St[S].obj V),
      (cellAt χ₁.hom V (fib[Y₁,V].obj z) ≫ fib[w₁,V].map (cellAt a₁.hom V z)) ≫ cellAt b.hom V z =
      fib[p,V].map (cellAt η.hom V z) ≫ cellAt χ₂.hom V (fib[Y₂,V].obj z) ≫
        fib[w₂,V].map (cellAt a₂.hom V z) := by
  let c₁ := (α_ Y₁ v₁ p) ≪≫ (Y₁ ◁ᵢ χ₁) ≪≫ (α_ Y₁ _ _).symm ≪≫ (a₁ ▷ᵢ w₁)
  let c₂ := (α_ Y₂ v₂ p) ≪≫ (Y₂ ◁ᵢ χ₂) ≪≫ (α_ Y₂ _ _).symm ≪≫ (a₂ ▷ᵢ w₂)
  let b := c₁.symm ≪≫ (η ▷ᵢ p) ≪≫ c₂
  refine ⟨b,?_⟩
  intro V z
  have hb : cellAt c₁.hom V z ≫ cellAt b.hom V z = fib[p,V].map (cellAt η.hom V z) ≫ cellAt c₂.hom V z := by
    have h' : cellAt c₁.hom V z ≫ cellAt c₁.inv V z = 𝟙 _ :=
      congrArg (fun q => cellAt q V z) c₁.hom_inv_id
    simp only [b,cellAt_trans_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
    erw [← Category.assoc,h',Category.id_comp]
    rfl
  simp only [c₁,c₂,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom] at hb
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.id_comp] at hb
  exact hb
end HodgeAtoms.Stack
