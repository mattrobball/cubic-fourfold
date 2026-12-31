module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- GAP R -/
theorem bf_rank_eq {K : Type} [Field K] {W B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hW : DM W) (hB : SmoothAlgebraicStackOfDimension B b) [hne : Nonempty (StackPoints W.X)]
    (p : StackOver.Hom W B)
    (E F : RelativePerfectObstructionTheory p.left hW.1 hB.1) {r₁ r₀ s₁ s₀ : ℕ}
    (hE : BehrendFantechiConeWitness (E := E) hW hB p r₁ r₀)
    (hF : BehrendFantechiConeWitness (E := F) hW hB p s₁ s₀)
    (c : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (hc : c.hom ≫ F.morphism = E.morphism ≫
      (dmCotangentIdentitySquareIso hW.1 hB.1 p.left E.presentation F.presentation).hom) :
    (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁ := by
  obtain ⟨N, V, g, h, hU, -, hVd, -, -, hhf, hhd, -, ⟨cell⟩, -⟩ :=
    bfMarkedConeCommonBundle hW hB p E F hE hF c hc
  have hcomp := (flat_and_pure_rel_dim_comp hU hF.presentation.bundleDM hW h
    hF.presentation.projection hhf hF.presentation.projectionFlat r₀ s₁ hhd
    hF.presentation.projectionDim).2
  have hd : IsPureRelativeDimensionDMStacks V.proj (s₁ + r₀) :=
    dmStacks_iso_transfer_pure cell hcomp
  have hs : (show W.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from V.zero.vcomp V.proj) ≅
      Pseudofunctor.StrongTrans.id W.X.toSchPseudofunctor := eqToIso V.proj_zero
  have := isPureRelativeDimensionDMStacks_eq_of_section hVd hd hne V.zero hs
  omega

end HodgeAtoms.Stack
