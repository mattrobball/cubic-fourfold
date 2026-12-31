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

/-- Project the node comparison through the ambient curve square to the
base of its principal parameter chart. -/
theorem bigJFixed_origin_cell {Z N C M Y B P : StackInGroupoids.{0}}
    {n : St[Z] ⟶ St[N]} {i : St[N] ⟶ St[C]} {p : St[C] ⟶ St[M]}
    {y : St[Z] ⟶ St[Y]} {v : St[Y] ⟶ St[C]} {f : St[Y] ⟶ St[B]}
    {l : St[B] ⟶ St[M]} {r : St[Z] ⟶ St[P]} {b : St[P] ⟶ St[B]}
    (e : n ≫ i ≅ y ≫ v) (c : v ≫ p ≅ f ≫ l) (h : y ≫ f ≅ r ≫ b) :
    ∃ a : n ≫ (i ≫ p) ≅ r ≫ (b ≫ l), ∀ V x,
      cellAt a.hom V x = fib[p,V].map (cellAt e.hom V x) ≫
        cellAt c.hom V (fib[y,V].obj x) ≫ fib[l,V].map (cellAt h.hom V x) := by
  refine ⟨(α_ n i p).symm ≪≫ (e ▷ᵢ p) ≪≫ (α_ y v p) ≪≫ (y ◁ᵢ c) ≪≫
    (α_ y f l).symm ≪≫ (h ▷ᵢ l) ≪≫ (α_ r b l),?_⟩
  intro V x
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id]
  rfl
end HodgeAtoms.Stack
