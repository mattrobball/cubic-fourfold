module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_twist
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas_natural.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.atlas_section
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Restricting a quotient comparison to the torsor atlas removes its character twist. -/
theorem bigJFixed_survivor_atlas (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d)
    (B : StackFiniteLocallyFreeModule (OnBase F).X) (a : ULift.{0} (Fin 1) →₀ ℤ)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient T X A).X) :
    let C := trivialCoherentAction (yonedaGrp.obj T) F.val
    let p := (trivialActionQuotientProjection T F d hd).left
    let q := (stackActionQuotientForget T F C).left
    let m := (stackActionQuotientMap T F X C A α).left
    let i := (coherentActionUnderlyingMap T F C X A α).left
    let j := (stackActionQuotientAtlasMap T X A).left
    Nonempty ((PB m L).carrier ≅ (stackFiniteLocallyFree_tensor (PB p B)
      (PB q (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a))).carrier) →
    Nonempty (B.carrier ≅ (PB i (PB j L)).carrier) := by
  intro C p q m i j h
  let t := (stackActionQuotientAtlasMap T F C).left
  obtain ⟨z,⟨s⟩,⟨v⟩⟩ := exists_trivialQuotient_atlas_isos T F d hd
  obtain ⟨u⟩ := stackActionQuotientAtlasMap_natural T F X C A α
  obtain ⟨w⟩ := pullback_carrier_iso_of_modification u L
  let N := torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm a
  obtain ⟨e⟩ := (bigJFixed_section_iso (j := t) (p := p) (q := q) (OnBase F).toBase
    z s v B N (fun y x => torusCharacterLine_rank a y x)).2
  exact ⟨e ≪≫ stackFiniteLocallyFree_pullbackCarrierIso t h.some.symm ≪≫
    stackFiniteLocallyFree_pullbackCompIso t m L ≪≫ w.symm ≪≫
    (stackFiniteLocallyFree_pullbackCompIso i j L).symm⟩
end HodgeAtoms
