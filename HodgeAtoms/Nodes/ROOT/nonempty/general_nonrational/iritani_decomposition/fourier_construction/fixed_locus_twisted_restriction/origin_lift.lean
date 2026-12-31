module
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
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

/-- Restrict an origin comparison and rewrite its ambient projection. -/
theorem bigJFixed_origin_whisker {W Z N C Y D : StackInGroupoids.{0}}
    {i : St[N] ⟶ St[C]} {n : St[Z] ⟶ St[N]} {y : St[Z] ⟶ St[Y]}
    {v : St[Y] ⟶ St[C]} {θ : St[W] ⟶ St[Z]} {o : St[W] ⟶ St[D]} {k : St[D] ⟶ St[Y]}
    (e : n ≫ i ≅ y ≫ v) (r : θ ≫ y ≅ o ≫ k) :
    ∃ b : (θ ≫ n) ≫ i ≅ o ≫ (k ≫ v), ∀ V x,
      cellAt b.hom V x = cellAt e.hom V (fib[θ,V].obj x) ≫ fib[v,V].map (cellAt r.hom V x) := by
  refine ⟨(α_ _ _ _) ≪≫ (θ ◁ᵢ e) ≪≫ (α_ _ _ _).symm ≪≫ (r ▷ᵢ v) ≪≫ (α_ _ _ _),?_⟩
  intro V x
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
  erw [Category.id_comp,Category.id_comp,Category.comp_id]
  rfl

/-- Lift the ambient comparison uniquely through a closed immersion on the common origin. -/
theorem bigJFixed_origin_lift {W Z₁ Z₂ N C Y D : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom N C} (hi : IsClosedImmersion i)
    {n₁ : St[Z₁] ⟶ St[N]} {n₂ : St[Z₂] ⟶ St[N]}
    {y₁ : St[Z₁] ⟶ St[Y]} {y₂ : St[Z₂] ⟶ St[Y]} {v : St[Y] ⟶ St[C]}
    {θ₁ : St[W] ⟶ St[Z₁]} {θ₂ : St[W] ⟶ St[Z₂]} {o : St[W] ⟶ St[D]}
    {k₁ k₂ : St[D] ⟶ St[Y]}
    (e₁ : n₁ ≫ i ≅ y₁ ≫ v) (e₂ : n₂ ≫ i ≅ y₂ ≫ v)
    (r₁ : θ₁ ≫ y₁ ≅ o ≫ k₁) (r₂ : θ₂ ≫ y₂ ≅ o ≫ k₂) (γ : k₁ ≫ v ≅ k₂ ≫ v) :
    ∃ α : θ₁ ≫ n₁ ≅ θ₂ ≫ n₂, ∀ V x,
      fib[i,V].map (cellAt α.hom V x) ≫ cellAt e₂.hom V (fib[θ₂,V].obj x) ≫
        fib[v,V].map (cellAt r₂.hom V x) =
      (cellAt e₁.hom V (fib[θ₁,V].obj x) ≫ fib[v,V].map (cellAt r₁.hom V x)) ≫
        cellAt γ.hom V (fib[o,V].obj x) := by
  obtain ⟨b₁,h₁⟩ := bigJFixed_origin_whisker e₁ r₁
  obtain ⟨b₂,h₂⟩ := bigJFixed_origin_whisker e₂ r₂
  obtain ⟨α,hα⟩ := exists_whiskerRightIso_eq_of_fullyFaithful (l := i)
    (fun V => (isClosedImmersion_fibrewise_fullyFaithful i hi V.as.unop).2)
    (fun V => (isClosedImmersion_fibrewise_fullyFaithful i hi V.as.unop).1)
    (b₁ ≪≫ (o ◁ᵢ γ) ≪≫ b₂.symm)
  refine ⟨α,?_⟩
  intro V x
  have h : (α ▷ᵢ i) ≪≫ b₂ = b₁ ≪≫ (o ◁ᵢ γ) := by rw [hα]; simp
  have hh := congrArg (fun e => cellAt e.hom V x) h
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,h₁,h₂] at hh
  exact hh
end HodgeAtoms.Stack
