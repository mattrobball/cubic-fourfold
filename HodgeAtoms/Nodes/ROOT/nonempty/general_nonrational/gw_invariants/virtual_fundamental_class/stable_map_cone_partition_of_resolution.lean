module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_clopen_chern_todd_independent
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.restricted_obstruction_theory
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_cone_pullback_compatible
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512

local notation "BaseC" => Spec (CommRingCat.of ℂ)

/-- One obstruction theory with constant ranks on a two-term complex gives a clopen
decomposition of a separated finite-type Deligne–Mumford stack on whose pieces every obstruction
theory realizing the same obstruction complex pulls back to one with marked cone presentations of
these ranks. -/
@[blueprint "cone_partition_of_global_resolution"]
theorem conePartition_of_globalResolution
    {moduli Bover : StackOver BaseC} {b : ℤ}
    (hM : IsSeparatedDMFiniteType moduli) (hB : SmoothAlgebraicStackOfDimension Bover b)
    (p : StackOver.Hom moduli Bover)
    (G : RelativePerfectObstructionTheory p.left hM.1 hB.1) {r₁ r₀ : ℕ} (hG : G.HasRanks r₁ r₀)
    (I : RelativeDmCotangentPresentation p.left)
    {Eobj : DerivedCategory (DifferentialStackModules moduli.X)}
    (φ : Eobj ⟶ I.cotangentObject hM.1 hB.1)
    (hPresG : G.presentation = I) (eG : (show DerivedCategory (DifferentialStackModules moduli.X) from
      DerivedCategory.Q.obj G.resolution) ≅ Eobj)
    (hcommG : eG.hom ≫ φ = G.morphism ≫
      eqToHom (congrArg (fun P => P.cotangentObject hM.1 hB.1) hPresG)) :
    ∃ (ι : Type) (_hFin : Fintype ι) (partition : ConePresentationPartition moduli ι)
      (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver moduli))
      (_hProper : ∀ i : ι, IsProperMorphismDMStacks (hPiece i) hM
        ((partition.piece i).inclusionOver moduli)),
      ∀ pot : RelativePerfectObstructionTheory p.left hM.1 hB.1,
        (∃ (hPres : pot.presentation = I)
          (eE : (show DerivedCategory (DifferentialStackModules moduli.X) from
            DerivedCategory.Q.obj pot.resolution) ≅ Eobj),
          eE.hom ≫ φ = pot.morphism ≫
            eqToHom (congrArg (fun P => P.cotangentObject hM.1 hB.1) hPres)) →
        ∃ (potPiece : ∀ i : ι, RelativePerfectObstructionTheory
            (show ((partition.piece i).toStackOver moduli).toOver ⟶ Bover.toOver from
              (partition.piece i).inclusionOver moduli ≫ p).left (hPiece i).1 hB.1)
          (_hCone : ∀ i : ι, BehrendFantechiConeWitness (E := potPiece i) (hPiece i) hB
            (show ((partition.piece i).toStackOver moduli).toOver ⟶ Bover.toOver from
              (partition.piece i).inclusionOver moduli ≫ p) r₁ r₀),
          ∀ i : ι, Nonempty (pot.Pullback (potPiece i)
            ((partition.piece i).inclusionOver moduli).left (𝟙 Bover.X)
            (Bicategory.rightUnitor (a := ((partition.piece i).toStackOver moduli).X.toSchPseudofunctor)
              (b := Bover.X.toSchPseudofunctor)
              (((partition.piece i).inclusionOver moduli).left.vcomp p.left)).symm) := by
  obtain ⟨⟨RP⟩, -⟩ := stackClopenChernTodd_independent _ hM (fun e : Empty => e.elim)
  have hpiece := fun i => openRestriction_obstructionTheory_termwise hM hB p G
    ((RP.partition.piece i).inclusionOver moduli) (RP.good i) (RP.partition.isOpen i)
  choose potPiece hres hcompat _hterm using hpiece
  have hRanks : ∀ i, (potPiece i).HasRanks r₁ r₀ := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hres i]
      exact etaleModuleHasRank_modulePullback hM.1 (RP.good i).1
        ((RP.partition.piece i).inclusionOver moduli).left (G.resolution.X (-1)) r₁ hG.1
    · rw [hres i]
      exact etaleModuleHasRank_modulePullback hM.1 (RP.good i).1
        ((RP.partition.piece i).inclusionOver moduli).left (G.resolution.X 0) r₀ hG.2
  refine ⟨Fin RP.size, inferInstance, RP.partition, RP.good, RP.proper, ?_⟩
  intro pot hpot
  obtain ⟨hPres, eE, hcomm⟩ := hpot
  have hjEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale)
      ((RP.partition.piece i).inclusionOver moduli).left := fun i => by
    obtain ⟨hSource, hTarget, hReps⟩ :=
      (representableOpenImmersion_iff _).mp (RP.partition.isOpen i)
    refine ⟨hSource, hTarget, fun T t => ?_⟩
    obtain ⟨R, U₀, e, hUopen⟩ := hReps T t
    refine ⟨R, ⟨⟨U₀, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    have hEt : Etale (yoneda.preimage (e.inv ≫ R.toBase)) := by
      haveI := hUopen
      infer_instance
    exact hEt
  have hCone := fun i => relativeBehrendFantechiConePresentation (RP.good i) hB
    (show ((RP.partition.piece i).toStackOver moduli).toOver ⟶ Bover.toOver from
      (RP.partition.piece i).inclusionOver moduli ≫ p) (potPiece i)
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks (RP.good i) hB
      (show ((RP.partition.piece i).toStackOver moduli).toOver ⟶ Bover.toOver from
      (RP.partition.piece i).inclusionOver moduli ≫ p) (potPiece i) (hRanks i))
  refine ⟨potPiece, fun i => (hCone i).some, fun i => ?_⟩
  obtain ⟨e, he⟩ := hcompat i
  exact pullbackDatumOfCompatible pot G (potPiece i) I hPres hPresG φ eE eG hcomm
    hcommG _ rfl HEq.rfl (hjEtale i) e he

end HodgeAtoms.Stack
