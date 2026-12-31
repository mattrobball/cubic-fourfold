module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.key_multiplicity

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_lift_virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_push_pull
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change_descent
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits

/-- Over a split ordering atlas the obstruction theory lifts with a chosen
cotangent presentation and a compatible virtual cone witness. -/
theorem bigJFixed_ordered_theory {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B) (j : StackOver.Hom U X)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) X.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (R : SpaceRep j.left v)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk R.toBase))
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (P : RelativeDmCotangentPresentation pU.left) :
    ∃ (F : RelativePerfectObstructionTheory pU.left hU.1 hB.1),
      F.presentation = P ∧ E.IsBaseChangeCompatible F j.left (𝟙 B.X) e ∧
      F.HasRanks r₁ r₀ ∧ Nonempty (BehrendFantechiConeWitness (E := F) hU hB pU r₁ r₀) := by
  have lift := (bigJFixed_flags_lift p pU j I v hv hs R hR e).2
  obtain ⟨h₀, h₁⟩ := relativeDmCotangentDescent_lowDegree_of_lift hX.1 hU.1 hB.1 hB.1
    j.left (𝟙 B.X) e lift E.presentation P
  obtain ⟨F, hpres, hc, hr, hw⟩ := E.exists_compatibleBaseChange_termwise_of_comparison
    j.left (𝟙 B.X) e P h₀ h₁
  obtain ⟨hE₀, hF, k, cart, cone⟩ := bfConeWitnesses_matching hX hU hB hB p pU j
    (𝟙 (StackOver.toOver B)) e lift identity_isRepresentableWith_flat E hE.geometry F hc
    (hr r₁ r₀ hE.geometry.ranks) hw
  exact ⟨F, hpres, hc, hr r₁ r₀ hE.geometry.ranks, ⟨hF⟩⟩

end HodgeAtoms.Stack
