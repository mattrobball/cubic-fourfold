module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Stack.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria.universally_closed_to_valuative_existence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria.valuative_existence_to_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria.separated_to_valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.stack_valuative_criteria.valuative_uniqueness_to_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Valuative criteria for Deligne–Mumford stacks of finite type over a locally Noetherian scheme

For a stack `𝒳` over a scheme `B`, a discrete valuation ring `R` with fraction field `K` and a
morphism `sR : Spec R ⟶ B`, objects of `𝒳` over `Spec K` lying over `Spec K ⟶ Spec R ⟶ B` are
restricted along `Spec K ⟶ Spec R`. A valuation ring `R'` of a field extension `K'` of `K`
dominates `R` when `R ⟶ R'` (compatible with `R ⟶ K ⟶ K'`) is a local homomorphism.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Existence part of the valuative criterion: a Deligne–Mumford stack `𝒳` of finite type over a
locally Noetherian scheme `B`, with quasi-compact and quasi-separated diagonal, is universally
closed over `B` iff for every discrete valuation ring `R` with fraction field `K`, every
`sR : Spec R ⟶ B` and every object `x` over `Spec K` lying over `Spec K ⟶ Spec R ⟶ B`, after a
field extension `K'` of `K`, `x` extends to an object `x'` over `Spec R'` lying over
`Spec R' ⟶ Spec R ⟶ B`, for a valuation ring `R'` of `K'` dominating `R`. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.existence_criterion"]
theorem universallyClosed_iff_valuative_existence {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔
      StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase := by
  constructor
  · exact universallyClosed_to_valuative_existence 𝒳 hDM hft hΔ
  · exact valuative_existence_to_universallyClosed 𝒳 hft hΔ

/-- Uniqueness part of the valuative criterion: a Deligne–Mumford stack `𝒳` of finite type over a
locally Noetherian scheme `B`, with quasi-compact and quasi-separated diagonal, is separated over
`B` iff, for every discrete valuation ring `R` with fraction field `K` and every
`sR : Spec R ⟶ B`, every isomorphism between the restrictions to `Spec K` of two objects over
`Spec R` lying over `sR` is the restriction of exactly one isomorphism over `Spec R`. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.uniqueness_criterion"]
theorem separated_iff_valuative_uniqueness {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι := by
  constructor
  · exact separated_to_valuative_uniqueness 𝒳
  · exact valuative_uniqueness_to_separated 𝒳 hDM hft hΔ

/-- Valuative criteria for a Deligne–Mumford stack `𝒳` of finite type over a locally Noetherian
scheme `B` with quasi-compact and quasi-separated diagonal: (a) `𝒳` is universally closed over `B`
iff the existence part holds; (b) `𝒳` is separated over `B` iff the uniqueness part holds; hence
`𝒳` is proper over `B` iff both hold. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria"]
theorem stack_valuative_criteria {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    (dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔
      StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase) ∧
    (dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι) ∧
    (dmFiniteTypeProperStacks.IsProperStack 𝒳 ↔
      StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase ∧
      ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
        (sR : Spec (CommRingCat.of R) ⟶ B)
        (x y : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of R))⟩),
        𝒳.str x = sR → 𝒳.str y = sR →
        ∀ ι : (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj x ≅
            (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.obj y,
          ∃! φ : x ≅ y, (𝒳.X.toSchPseudofunctor.map
              (Spec.map (CommRingCat.ofHom (algebraMap R K))).op.toLoc).toFunctor.mapIso φ = ι) := by
  have ha := universallyClosed_iff_valuative_existence 𝒳 hDM hft hΔ
  have hb := separated_iff_valuative_uniqueness 𝒳 hDM hft hΔ
  refine ⟨ha, hb, ?_⟩
  change dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 ∧
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ∧
        dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔ _
  rw [← ha, ← hb]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hft, h.2, h.1⟩⟩

end HodgeAtoms.Stack
