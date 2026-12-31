module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a zero section along any scheme is a closed immersion, hence finite.
This supplies all four conditions of intrinsic properness. -/
@[blueprint "stack_vector_bundle_zero_section_proper"]
theorem stackVectorBundle_zeroSection_proper {B : Scheme.{u}} (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver B := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    ∀ hV : IsDeligneMumford V.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V,
      IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) := by
  intro V hV
  let i : StackOver.Hom X V := vectorBundleZeroSectionOver X hX.1 E bundle
  have hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      i.left := by
    rw [show i.left = bundle.zero from vectorBundleZeroSectionOver_left X hX.1 E bundle]
    refine ⟨X.X.isGroupoid, bundle.total.isGroupoid, fun T t => ?_⟩
    obtain ⟨Z, j, hj, R, hSpace, hBase⟩ :=
      bundle_zero_spaceRep bundle.toBundleTotalGeography T t
    refine ⟨R, Z, eqToIso hSpace.symm, ?_⟩
    change IsFinite (yoneda.preimage (eqToHom hSpace.symm ≫ R.toBase))
    rw [hBase, yoneda.preimage_map]
    infer_instance
  exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hX hV i hfin,
    isProperMorphismDMStacks_of_representable_finite_lft hX hV i hfin,
    isProperMorphismDMStacks_of_representable_finite_separated hX hV i hfin,
    isProperMorphismDMStacks_of_representable_finite_closed hX hV i hfin⟩

end HodgeAtoms.Stack
