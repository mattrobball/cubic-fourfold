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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits


/-- The identity square realizes any desired cotangent presentation,
preserving the virtual class and the full obstruction arrow. -/
theorem bigJFixed_component_theory {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (P : RelativeDmCotangentPresentation p.left) :
    ∃ (F : RelativePerfectObstructionTheory p.left hX.1 hB.1)
      (H : BehrendFantechiConeWitness hX hB p F r₁ r₀)
      (α : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution),
      F.presentation = P ∧
      behrendFantechiVirtualClass hX hB p F H = behrendFantechiVirtualClass hX hB p E hE ∧
      α.hom ≫ F.morphism = E.morphism ≫
        (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom := by
  let j := 𝟙 (StackOver.toOver X)
  let e := Bicategory.leftUnitor (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left ≪≫
    (Bicategory.rightUnitor (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left).symm
  have lift := isRepresentableEtale_lift_of_etale p.left (𝟙 B.X) (𝟙 X.X) p.left e
    (isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id X.X))
    (isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X))
  obtain ⟨h₀, h₁⟩ := relativeDmCotangentDescent_lowDegree_of_lift hX.1 hX.1 hB.1 hB.1
    (𝟙 X.X) (𝟙 B.X) e lift E.presentation P
  obtain ⟨F, hpres, hc, hr, hw⟩ := E.exists_compatibleBaseChange_termwise_of_comparison
    (𝟙 X.X) (𝟙 B.X) e P h₀ h₁
  obtain ⟨_, H, _⟩ := bfConeWitnesses_matching hX hX hB hB p p j
    (𝟙 (StackOver.toOver B)) e lift identity_isRepresentableWith_flat E hE.geometry F hc
    (hr r₁ r₀ hE.geometry.ranks) hw
  obtain ⟨β,hβ⟩ := hc
  let u := dmDerivedPullbackIdentityIso X.X hX.1
  let α := (u.app (DerivedCategory.Q.obj E.resolution)).symm ≪≫ β
  have ha : α.hom ≫ F.morphism = E.morphism ≫
      (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom := by
    have hn : E.morphism ≫ u.inv.app _ = u.inv.app _ ≫
        (dmStackDerivedPullback (𝟙 X.X) hX.1 hX.1).map E.morphism := u.inv.naturality E.morphism
    change (u.inv.app _ ≫ β.hom) ≫ F.morphism = _
    erw [Category.assoc, hβ, ← Category.assoc, ← hn, Category.assoc]
    rfl
  refine ⟨F,H,α,hpres,?_,ha⟩
  have he := behrendFantechiVirtualClass_presentationIndependence hX hB p E F hE H α ha rfl
  rw [rationalChowReindex_apply] at he
  exact he.symm

end HodgeAtoms.Stack
