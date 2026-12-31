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

/-- The exact pasted overlap used in descent, evaluated after any further
identification of the refining test with a map to the original overlap. -/
theorem bigJFixed_origin_refine {Q R₁ R₂ T S : StackInGroupoids.{0}}
    {t₁ : St[R₁] ⟶ St[Q]} {t₂ : St[R₂] ⟶ St[Q]}
    {g₁ : St[S] ⟶ St[R₁]} {g₂ : St[S] ⟶ St[R₂]}
    {p₁ : St[T] ⟶ St[R₁]} {p₂ : St[T] ⟶ St[R₂]}
    {E F : St[T] ⟶ St[S]} (h₁ : p₁ = E ≫ g₁) (h₂ : p₂ = E ≫ g₂)
    (d : E ≅ F) (α : g₁ ≫ t₁ ≅ g₂ ≫ t₂) :
    ∃ β : p₁ ≫ t₁ ≅ p₂ ≫ t₂,
      β ≪≫ (eqToIso (congrArg (fun z => z ≫ t₂) h₂) ≪≫ (α_ E g₂ t₂)) =
        (eqToIso (congrArg (fun z => z ≫ t₁) h₁) ≪≫ (α_ E g₁ t₁)) ≪≫ (E ◁ᵢ α) ∧
      ∀ V x, ∃ (i : fib[p₁,V].obj x ⟶ fib[g₁,V].obj (fib[F,V].obj x))
        (j : fib[p₂,V].obj x ⟶ fib[g₂,V].obj (fib[F,V].obj x)),
        cellAt β.hom V x ≫ fib[t₂,V].map j =
          fib[t₁,V].map i ≫ cellAt α.hom V (fib[F,V].obj x) := by
  subst p₁ p₂
  refine ⟨(α_ E g₁ t₁) ≪≫ (E ◁ᵢ α) ≪≫ (α_ E g₂ t₂).symm,by simp,?_⟩
  intro V x
  let u := cellAt d.hom V x
  refine ⟨fib[g₁,V].map u,fib[g₂,V].map u,?_⟩
  have h : fib[t₁,V].map (fib[g₁,V].map u) ≫ cellAt α.hom V (fib[F,V].obj x) =
      cellAt α.hom V (fib[E,V].obj x) ≫ fib[t₂,V].map (fib[g₂,V].map u) :=
    (α.hom.as.app V).toNatTrans.naturality u
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,Iso.symm_hom]
  erw [Category.id_comp,Category.comp_id]
  exact h.symm
end HodgeAtoms.Stack
