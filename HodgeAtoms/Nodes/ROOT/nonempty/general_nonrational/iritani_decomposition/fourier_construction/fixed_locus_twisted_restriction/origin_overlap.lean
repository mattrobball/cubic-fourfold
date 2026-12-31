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

variable {S Q N C L Y : StackInGroupoids.{0}}
  {n : St[L] ⟶ St[N]} {y : St[L] ⟶ St[Y]} {v : St[Y] ⟶ St[C]}
  {i : St[N] ⟶ St[C]} {z : St[Q] ⟶ St[N]}

/-- Identify a lift of the marked point via the node with its ambient curve lift. -/
theorem bigJFixed_origin_path {R : StackInGroupoids.{0}}
    {a : St[R] ⟶ St[L]} {t : St[R] ⟶ St[Q]} {g : St[S] ⟶ St[R]} {x : St[S] ⟶ St[Y]}
    (e : n ≫ i ≅ y ≫ v) (ζ : a ≫ n ≅ t ≫ z) (r : g ≫ (a ≫ y) ≅ x) :
    ∃ p : ((g ≫ t) ≫ z) ≫ i ≅ x ≫ v, ∀ V u,
      cellAt p.hom V u = fib[i,V].map (cellAt ζ.inv V (fib[g,V].obj u)) ≫
        cellAt e.hom V (fib[a,V].obj (fib[g,V].obj u)) ≫ fib[v,V].map (cellAt r.hom V u) := by
  refine ⟨(((α_ g t z) ≪≫ (g ◁ᵢ ζ.symm)) ▷ᵢ i) ≪≫ (α_ g _ i) ≪≫
    (g ◁ᵢ ((α_ a n i) ≪≫ (a ◁ᵢ e) ≪≫ (α_ a y v).symm)) ≪≫
    (α_ g _ v).symm ≪≫ (r ▷ᵢ v),?_⟩
  intro V u
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id,Category.id_comp]
  rfl

/-- Compare the two ambient lifts on a marked overlap using its given stack cell. -/
theorem bigJFixed_origin_overlap {R₁ R₂ : StackInGroupoids.{0}}
    {a₁ : St[R₁] ⟶ St[L]} {a₂ : St[R₂] ⟶ St[L]}
    {t₁ : St[R₁] ⟶ St[Q]} {t₂ : St[R₂] ⟶ St[Q]}
    {g₁ : St[S] ⟶ St[R₁]} {g₂ : St[S] ⟶ St[R₂]} {x₁ x₂ : St[S] ⟶ St[Y]}
    (e : n ≫ i ≅ y ≫ v) (ζ₁ : a₁ ≫ n ≅ t₁ ≫ z) (ζ₂ : a₂ ≫ n ≅ t₂ ≫ z)
    (r₁ : g₁ ≫ (a₁ ≫ y) ≅ x₁) (r₂ : g₂ ≫ (a₂ ≫ y) ≅ x₂)
    (α : g₁ ≫ t₁ ≅ g₂ ≫ t₂) :
    ∃ η : x₁ ≫ v ≅ x₂ ≫ v, ∀ V u,
      fib[i,V].map (fib[z,V].map (cellAt α.hom V u)) ≫
        fib[i,V].map (cellAt ζ₂.inv V (fib[g₂,V].obj u)) ≫
        cellAt e.hom V (fib[a₂,V].obj (fib[g₂,V].obj u)) ≫ fib[v,V].map (cellAt r₂.hom V u) =
      (fib[i,V].map (cellAt ζ₁.inv V (fib[g₁,V].obj u)) ≫
        cellAt e.hom V (fib[a₁,V].obj (fib[g₁,V].obj u)) ≫ fib[v,V].map (cellAt r₁.hom V u)) ≫
        cellAt η.hom V u := by
  obtain ⟨p₁,h₁⟩ := bigJFixed_origin_path e ζ₁ r₁
  obtain ⟨p₂,h₂⟩ := bigJFixed_origin_path e ζ₂ r₂
  let η := p₁.symm ≪≫ ((α ▷ᵢ z) ▷ᵢ i) ≪≫ p₂
  refine ⟨η,?_⟩
  intro V u
  have h : ((α ▷ᵢ z) ▷ᵢ i) ≪≫ p₂ = p₁ ≪≫ η := by simp [η]
  have hh := congrArg (fun b => cellAt b.hom V u) h
  simp only [cellAt_trans_hom,cellAt_whiskerRightIso_hom,h₁,h₂] at hh
  exact hh
end HodgeAtoms.Stack
