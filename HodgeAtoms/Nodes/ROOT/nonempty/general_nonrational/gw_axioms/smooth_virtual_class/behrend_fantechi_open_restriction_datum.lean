module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_relative_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.open_restriction_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.restricted_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The relative Behrend–Fantechi datum restricts to a representable open substack, with
degree-zero flat pullback of its class. -/
@[blueprint "smooth_virtual_class_bf_open_restriction"]
theorem behrendFantechi_openRestrictionDatum
    {X U B : StackOver (Spec (CommRingCat.of ℂ))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (r₁ r₀ : ℕ)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (witness : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (j : StackOver.Hom U X)
    (hU : IsSeparatedDMFiniteType U)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (flat : IsFlatMorphismDMStacks j.left)
    (pure : IsPureRelativeDimensionDMStacks j.left 0) :
    ∃ (pU : StackOver.Hom U B),
      ∃ (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1),
        ∃ (witnessU : BehrendFantechiConeWitness (E := EU) hU hB pU r₁ r₀),
          rationalChowReindex (X := U.X) (Int.add_zero (b + (r₀ : ℤ) - r₁))
              (rationalChowFlatPullback hU hX j flat 0 pure (b + (r₀ : ℤ) - r₁)
                (behrendFantechiVirtualClass hX hB p E witness)) =
            behrendFantechiVirtualClass hU hB pU EU witnessU := by
  let pU : StackOver.Hom U B := show U.toOver ⟶ B.toOver from j ≫ p
  let e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X) :=
    (Bicategory.rightUnitor (a := U.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor)
      (j.left.vcomp p.left)).symm
  obtain ⟨EU, hR, hCompat, hterm⟩ := openRestriction_obstructionTheory hX hB p r₁ r₀ E
    witness.geometry.ranks j hU openImmersion
  have hConeHyp : EU.ConeHypotheses hU hB pU r₁ r₀ := {
    locallyFiniteType := openRestriction_locallyFiniteType hX.1 hB.1 p.left j.left
      openImmersion witness.geometry.locallyFiniteType
    relativeDM := openRestriction_relativeDM p.left j.left openImmersion witness.geometry.relativeDM
    charts := openRestriction_embeddingCharts p.left j.left openImmersion witness.geometry.charts
    perfect := pot_perfectAmplitudeComplex_of_hasRanks hU hB pU EU hR
    ranks := hR }
  obtain ⟨witnessU⟩ := relativeBehrendFantechiConePresentation hU hB pU EU hConeHyp
  exact ⟨pU, EU, witnessU,
    behrendFantechiVirtualClass_openRestriction hX hU hB j openImmersion flat pure
      p pU e E EU hCompat hterm witness witnessU⟩

end HodgeAtoms.Stack
