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

/-- Pull a comparison of lifts back along a test and identify its components
after replacing the two composite maps by isomorphic maps. -/
theorem bigJFixed_ambient_whisker {B S T D₁ D₂ : StackInGroupoids.{0}}
    {v₁ : St[D₁] ⟶ St[B]} {v₂ : St[D₂] ⟶ St[B]}
    {Y₁ : St[S] ⟶ St[D₁]} {Y₂ : St[S] ⟶ St[D₂]}
    {y₁ : St[T] ⟶ St[D₁]} {y₂ : St[T] ⟶ St[D₂]}
    {E : St[T] ⟶ St[S]} (i₁ : y₁ ≅ E ≫ Y₁) (i₂ : y₂ ≅ E ≫ Y₂)
    (η : Y₁ ≫ v₁ ≅ Y₂ ≫ v₂) :
    ∃ θ : y₁ ≫ v₁ ≅ y₂ ≫ v₂, ∀ V (t : St[T].obj V),
      cellAt θ.hom V t ≫ fib[v₂,V].map (cellAt i₂.hom V t) =
        fib[v₁,V].map (cellAt i₁.hom V t) ≫ cellAt η.hom V (fib[E,V].obj t) := by
  refine ⟨(i₁ ▷ᵢ v₁) ≪≫ (α_ E Y₁ v₁) ≪≫ (E ◁ᵢ η) ≪≫ (α_ E Y₂ v₂).symm ≪≫ (i₂.symm ▷ᵢ v₂), ?_⟩
  intro V t
  have hi : cellAt i₂.inv V t ≫ cellAt i₂.hom V t = 𝟙 _ :=
    congrArg (fun z => cellAt z V t) i₂.inv_hom_id
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
  erw [Category.id_comp (fib[v₂,V].map _), Category.id_comp (cellAt η.hom V _ ≫ _),
    Category.assoc, Category.assoc,← Functor.map_comp,hi,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl
end HodgeAtoms.Stack
