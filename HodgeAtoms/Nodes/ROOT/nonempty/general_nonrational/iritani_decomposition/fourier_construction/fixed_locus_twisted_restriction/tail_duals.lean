module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.atlas_direct_image_perfect.internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_dual_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pulled_dual_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_dual_pullback

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option quotPrecheck false in
local notation "Summand(" M "," hM "," X ")" =>
  ∃ W : D[M], Nonempty (Retract X W) ∧
    ∃ P' : (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor M)).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence M hM).functor.obj P'.obj.obj)

/-- **Pullback commutes with the dual of a summand of a perfect complex, also after a first
pullback.** For maps `N ⟶ P ⟶ M` of Deligne–Mumford stacks and a retract `X` of a complex on `M`
which is perfect locally for the étale topology, the map from the pullback to `P` of the dual of
`X` to the dual of the pullback is an isomorphism, and so is the same map along `N ⟶ P` for every
complex on `P` isomorphic to the pullback of `X`. -/
theorem bigJFixed_summand_dualPullback {M P N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hP : IsDeligneMumford P) (hN : IsDeligneMumford N) (h : StackInGroupoids.Hom P M)
    (g : StackInGroupoids.Hom N P) {X : D[M]} (hX : Summand(M,hM,X)) :
    IsIso (dualPullback hM hP h X) ∧
      ∀ Z : D[P], (Z ≅ (dmStackDerivedPullback h hM hP).obj X) → IsIso (dualPullback hP hN g Z) := by
  obtain ⟨W, ⟨R⟩, hW⟩ := hX
  refine ⟨bigJFixed_retract_dualPullback hM hP h R (bigJFixed_perfect_dualPullback hM hP h hW),
    fun Z e => ?_⟩
  exact bigJFixed_retract_dualPullback hP hN g e.retract
    (bigJFixed_retract_dualPullback hP hN g (R.map (dmStackDerivedPullback h hM hP))
      (bigJFixed_pulled_dualPullback hM hP hN h g hW))

/-- **The dual comparisons of the tail.** Let `P` and `B` be Deligne–Mumford stacks with a map
`g : B ⟶ P`, and let `P` map to a seed stack, to `n` arm stacks and to a centre stack, each with a
complex that is a retract of a complex perfect locally for the étale topology. Then pullback to
`P` commutes with the dual of each of these complexes, and pullback along `g` commutes with the
dual of every sum of `n+1` complexes on `P` isomorphic to the pullbacks of the arm complexes and,
in the last place, of the seed complex, and with the dual of the pullback of the centre
complex. -/
theorem bigJFixed_tail_duals {P B : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (hB : IsDeligneMumford B) (g : StackInGroupoids.Hom B P) {n : ℕ}
    {C₀ : StackInGroupoids.{0}} (hC₀ : IsDeligneMumford C₀) (r₀ : StackInGroupoids.Hom P C₀)
    {X₀ : D[C₀]} (h₀ : Summand(C₀,hC₀,X₀))
    {R : Fin n → StackInGroupoids.{0}} (hR : ∀ j, IsDeligneMumford (R j))
    (r : ∀ j, StackInGroupoids.Hom P (R j)) {X : ∀ j, D[R j]}
    (hX : ∀ j, Summand(R j,hR j,X j))
    {Kc : StackInGroupoids.{0}} (hKc : IsDeligneMumford Kc) (y : StackInGroupoids.Hom P Kc)
    {X₂ : D[Kc]} (h₂ : Summand(Kc,hKc,X₂))
    (Z : Fin (n+1) → D[P])
    (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback r₀ hC₀ hP).obj X₀)
    (z : ∀ j : Fin n, Z j.castSucc ≅ (dmStackDerivedPullback (r j) (hR j) hP).obj (X j)) :
    (∃ c₀ : (dmStackDerivedPullback r₀ hC₀ hP).obj (complexDual X₀) ≅
        complexDual ((dmStackDerivedPullback r₀ hC₀ hP).obj X₀),
      c₀.hom = dualPullback hC₀ hP r₀ X₀) ∧
    (∃ c : ∀ j, (dmStackDerivedPullback (r j) (hR j) hP).obj (complexDual (X j)) ≅
        complexDual ((dmStackDerivedPullback (r j) (hR j) hP).obj (X j)),
      ∀ j, (c j).hom = dualPullback (hR j) hP (r j) (X j)) ∧
    (∃ c₂ : (dmStackDerivedPullback y hKc hP).obj (complexDual X₂) ≅
        complexDual ((dmStackDerivedPullback y hKc hP).obj X₂),
      c₂.hom = dualPullback hKc hP y X₂) ∧
    IsIso (dualPullback hP hB g (⨁ Z)) ∧
    IsIso (dualPullback hP hB g ((dmStackDerivedPullback y hKc hP).obj X₂)) := by
  have A₀ := bigJFixed_summand_dualPullback hC₀ hP hB r₀ g h₀
  have A := fun j => bigJFixed_summand_dualPullback (hR j) hP hB (r j) g (hX j)
  have A₂ := bigJFixed_summand_dualPullback hKc hP hB y g h₂
  refine ⟨⟨@asIso _ _ _ _ (dualPullback hC₀ hP r₀ X₀) A₀.1, rfl⟩,
    ⟨fun j => @asIso _ _ _ _ (dualPullback (hR j) hP (r j) (X j)) (A j).1, fun j => rfl⟩,
    ⟨@asIso _ _ _ _ (dualPullback hKc hP y X₂) A₂.1, rfl⟩, ?_, A₂.2 _ (Iso.refl _)⟩
  exact bigJFixed_biproduct_dualPullback hP hB g Z
    (Fin.lastCases (A₀.2 _ z₀) (fun j => (A j).2 _ (z j)))

end HodgeAtoms.Stack
