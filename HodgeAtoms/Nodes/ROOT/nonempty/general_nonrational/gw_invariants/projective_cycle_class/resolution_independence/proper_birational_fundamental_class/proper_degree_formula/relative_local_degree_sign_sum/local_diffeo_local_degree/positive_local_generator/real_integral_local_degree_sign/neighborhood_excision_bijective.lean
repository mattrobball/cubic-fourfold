module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.isIso_map_iff
public import TauCeti.AlgebraicTopology.Singular.Excision
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativePairExcision

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

/-- Integral point excision: inclusion of an open neighbourhood of `x` induces a bijection on
integral relative homology of the pairs `(U, U ∖ {x}) → (X, X ∖ {x})`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective"]
public theorem neighborhood_excision_bijective {X : Type} [TopologicalSpace X] [T1Space X]
    (U : Set X) (x : X) (hU : IsOpen U) (hx : x ∈ U) (n : ℕ) :
    Function.Bijective (relativeHomologyMap ℤ n (neighborhoodPointComplementPairMap U x)) := by
  -- Tau Ceti's excision onto a neighbourhood (`K = {x}` closed in `U` open), through the
  -- HC <-> TC comparison `relativeHomologyTauCetiIso`.
  have hE : neighborhoodPointComplementPairMap U x =
      TopPair.excisionMap (X := TopCat.of X) U ({x}ᶜ : Set X) := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext p; apply Subtype.ext; erw [TopPair.excisionMap_snd_apply]; rfl
    · ext p; erw [TopPair.excisionMap_fst_apply]; rfl
  have hTC := TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    (ModuleCat.of ℤ ℤ) (X := TopCat.of X) (U := U) (K := {x}) hU isClosed_singleton
    (Set.singleton_subset_iff.2 hx) n
  have hIso := (HodgeAtoms.relativeHomologyTauCetiIso_isIso_map_iff ℤ _ n).2 hTC
  rw [← hE] at hIso
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso
