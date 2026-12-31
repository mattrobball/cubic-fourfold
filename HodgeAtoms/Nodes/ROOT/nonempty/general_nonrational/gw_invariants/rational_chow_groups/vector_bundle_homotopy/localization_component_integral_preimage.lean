module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_preimage_etale_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_preimage_points_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic inverse image of the integral closure `W̄` along the complementary
open inclusion is itself integral: it is a nonempty open part of the irreducible `W̄`, cut out
as a closed substack of the open. Maximality of the component `W` then identifies `W` with it. -/
@[blueprint "localization_component_integral_preimage"]
theorem localizationComponentIntegralPreimage
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (hcomp : IsInverseImageComponent (Z₀.openComplement X).2 Wbar W) :
    ∃ W' : IntegralClosedSubstack (Z₀.openComplement X).1,
      W'.W = Wbar.W.inverseImage (Z₀.openComplement X).2.left := by
  classical
  obtain ⟨A0, p0, hp0E, hp0S, hA0red⟩ := localizationPreimageEtaleAtlas X Z₀ Wbar
  have hirr := localizationPreimagePointsIrreducible X Z₀ W Wbar hcomp.1
  have etale_surj_isReduced_iff : ∀ {U₁ U₂ : Scheme.{u}} (g : U₁ ⟶ U₂) [Etale g]
      [Surjective g], IsReduced U₁ ↔ IsReduced U₂ := by
    intro U₁ U₂ g _ hgS
    constructor
    · intro _
      have hred : ∀ y : U₂, _root_.IsReduced (U₂.presheaf.stalk y) := fun y => by
        obtain ⟨x, rfl⟩ := hgS.surj y
        have hx := isReduced_stalk_of_isReduced U₁ x
        haveI := hx
        exact g.isReduced_stalk_of_flat x
      exact isReduced_of_isReduced_stalk U₂
    · intro _
      exact g.isReduced_of_smooth
  have hRed : ∀ (A : Scheme.{u})
      (q : StackInGroupoids.Hom (schemeStack A)
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q → IsReduced A := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ :=
      etaleAtlas_common_cover p0 q hp0E hp0S hqE hqS
    haveI : Etale f₁ := hf₁E
    haveI : Surjective f₁ := hf₁S
    haveI : Etale f₂ := hf₂E
    haveI : Surjective f₂ := hf₂S
    exact (etale_surj_isReduced_iff f₂).mp ((etale_surj_isReduced_iff f₁).mpr hA0red)
  have hDim : ∀ (A : Scheme.{u})
      (q : StackInGroupoids.Hom (schemeStack A)
        (Wbar.W.inverseImage (Z₀.openComplement X).2.left).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q →
        topologicalKrullDim A = topologicalKrullDim A0 := by
    intro A q hqE hqS
    obtain ⟨C, f₁, f₂, hf₁E, hf₁S, hf₂E, hf₂S⟩ :=
      etaleAtlas_common_cover p0 q hp0E hp0S hqE hqS
    haveI : Etale f₁ := hf₁E
    haveI : Surjective f₁ := hf₁S
    haveI : Etale f₂ := hf₂E
    haveI : Surjective f₂ := hf₂S
    exact f₂.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite.symm.trans
      f₁.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  refine ⟨{ isSeparated := W.isSeparated
            isFiniteType := W.isFiniteType
            isDeligneMumford := W.isDeligneMumford
            W := Wbar.W.inverseImage (Z₀.openComplement X).2.left
            irreducible := hirr
            etaleAtlas_exists := ⟨A0, p0, hp0E, hp0S⟩
            etaleAtlases_reduced := hRed
            dimension := topologicalKrullDim A0
            dimension_eq_atlas := hDim }, rfl⟩

end HodgeAtoms.Stack
