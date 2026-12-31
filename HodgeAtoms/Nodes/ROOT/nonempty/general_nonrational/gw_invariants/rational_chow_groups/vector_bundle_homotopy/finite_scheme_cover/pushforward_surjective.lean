module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import Mathlib.Basic.Complex.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_cycle_generator_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finsupp_linear_map_surjective_from_generator_scalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Etale.StandardEtale
import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open IntegralSubstack

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- Along a finite surjective scheme cover, the proper pushforward on rational cycles induces a
surjection on the rational Chow groups in every integer degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.pushforward_surjective"]
theorem finiteSchemeCoverPushforwardSurjective (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p) :
    ∃ (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
      (hp : IsProperMorphismDMStacks hZ hX p),
      ∀ k : ℤ,
        let RZ := rationalEquivalenceSubspace ℂ (schemeOverAsStack Z) hZ k
        let RX := rationalEquivalenceSubspace ℂ X hX k
        let push := cyclePushforward hZ hX p hp k
        let eZ := (rationalChowQuotientComparison (schemeOverAsStack Z) hZ k).exists.choose
        let eX := (rationalChowQuotientComparison X hX k).exists.choose
        ∃ h : RZ ≤ RX.comap push,
          Function.Surjective (eX.toLinearMap ∘ₗ RZ.mapQ RX push h ∘ₗ eZ.symm.toLinearMap) := by
  have hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z) := by
    letI : IsSeparated Z.hom := hcover.2.2.2.1
    letI : LocallyOfFiniteType Z.hom := hcover.2.2.2.2.1
    letI : QuasiCompact Z.hom := hcover.2.2.2.2.2.1
    exact schemeStackOver_dm_ft Z
  have hcoverRep := hcover.2.2.2.2.2.2.1
  have hpFinite : IsRepresentableWith
      (fun {Y : TauCeti.AlgebraicGeometry.SchemePresheaf} {T : Scheme} (q : Y ⟶ yoneda.obj T) =>
        ∃ (S : Scheme) (e : yoneda.obj S ≅ Y), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
    refine ⟨hcoverRep.1, hcoverRep.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hcoverRep.2.2 T t
    exact ⟨R, hR.2⟩
  have hp : IsProperMorphismDMStacks hZ hX p := by
    exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hZ hX p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_lft hZ hX p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_separated hZ hX p hpFinite,
      isProperMorphismDMStacks_of_representable_finite_closed hZ hX p hpFinite⟩
  refine ⟨hZ, hp, ?_⟩
  intro k
  let RZ := rationalEquivalenceSubspace ℂ (schemeOverAsStack Z) hZ k
  let RX := rationalEquivalenceSubspace ℂ X hX k
  let push := cyclePushforward hZ hX p hp k
  let eZ := (rationalChowQuotientComparison (schemeOverAsStack Z) hZ k).exists.choose
  let eX := (rationalChowQuotientComparison X hX k).exists.choose
  have h : RZ ≤ RX.comap push :=
    (Submodule.map_le_iff_le_comap).1
      (cyclePushforward_preservesRationalEquivalence ℂ k hZ hX p hp)
  have hgen : ∀ (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      ∃ (D : {D : IntegralClosedSubstack (schemeOverAsStack Z) //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (c : ℚ),
        c ≠ 0 ∧ push (Finsupp.single D (1 : ℚ)) = c • Finsupp.single W (1 : ℚ) := by
    intro W
    exact finiteCover_cycleGeneratorLift X hX Z p hcover hZ hp k W
  have hpush : Function.Surjective push :=
    finsuppLinearMap_surjective_from_generator_scalars push hgen
  refine ⟨h, ?_⟩
  have hquot : Function.Surjective (RZ.mapQ RX push h) :=
    Submodule.mapQ_surjective RZ RX push h hpush
  exact eX.surjective.comp (hquot.comp eZ.symm.surjective)

end HodgeAtoms.Stack
