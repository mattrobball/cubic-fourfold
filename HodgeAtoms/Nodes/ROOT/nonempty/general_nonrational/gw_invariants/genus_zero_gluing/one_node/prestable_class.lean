module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.slice_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.identify_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cone_equiv
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition
import HodgeAtoms.Nodes.Concepts.singleton_cone_presentation_partition
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.equiv_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_cone_partition_and_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- The curve of a stable map, as a map over the complex numbers. -/
abbrev PrestableTheory.map (T : PrestableTheory Y n β) :
    StackOver.Hom (stableMapDMRealization Y n β) T.base :=
  StackOver.Hom.mk' T.p (fun U x => by
    rw [← T.theory.hpOver]
    exact StackOver.Hom.str_app T.theory.pOver U x)

/-- **The virtual class over the stack of prestable curves.** The obstruction theory of the stable maps
can be chosen with constant ranks and a cone presentation, and the virtual class is then its
Behrend–Fantechi class. -/
theorem PrestableTheory.exists_virtualClass (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β)) :
    ∃ (T : PrestableTheory Y n β) (r₁ r₀ : ℕ)
      (W : BehrendFantechiConeWitness (E := T.theory.pot) hM T.theory.hB_dim T.map r₁ r₀)
      (hd : (n : ℤ) - 3 + (r₀ : ℤ) - r₁ = descendantCycleDim Y n (fun _ => 0) β),
      virtualFundamentalClass Y n β (descendantCycleDim Y n (fun _ => 0) β) =
        rationalChowReindex hd
          (behrendFantechiVirtualClass hM T.theory.hB_dim T.map T.theory.pot W) := by
  obtain ⟨T0⟩ := exists_prestableTheory Y n β
  set d := (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose with hd_def
  haveI : SmoothOfRelativeDimension d Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  obtain ⟨hLift, hCellC, hCellM, hNorm, hTrace, hCot, ⟨eRel⟩, hPerf, hbc, hproj, hPres, eE,
    hComm⟩ := T0.theory.valid
  have hSq0 : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X T0.B),
      HEq T0.p p₀ ∧
      twoFibreProductStack T0.p T0.q = twoFibreProductStack p₀ T0.q ∧
      HEq (TauCeti.Stack.twoFiberProduct.fst T0.p T0.q)
        (TauCeti.Stack.twoFiberProduct.fst p₀ T0.q) ∧
      HEq (TauCeti.Stack.twoFiberProduct.snd T0.p T0.q)
        (TauCeti.Stack.twoFiberProduct.snd p₀ T0.q) ∧
      HEq (twoFibreProductComm T0.p T0.q) (twoFibreProductComm p₀ T0.q) ∧
      HEq (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β T0.p T0.q h F)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ T0.q h F) :=
    ⟨T0.p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨ι, fin, part0, hPart0, hPr0, pieces0⟩ :=
    stableMapConePartitionAndRank (B := T0.B) (C := T0.C)
      (U := twoFibreProductStack T0.p T0.q) Y d n β
      (stableMapDMRealization Y n β) rfl T0.p T0.q
    (TauCeti.Stack.twoFiberProduct.fst T0.p T0.q) (TauCeti.Stack.twoFiberProduct.snd T0.p T0.q)
    (twoFibreProductComm T0.p T0.q)
    (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β T0.p T0.q h F)
    hSq0 T0.theory hbc hproj
  haveI := fin
  obtain ⟨r₁0, r₀0, potPiece0, hCone0, hSpec0⟩ := pieces0 T0.theory.pot ⟨hPres, eE, hComm⟩
  obtain ⟨r₁', r₀', E', hPres', α, hαEq, hRanks', hdiff'⟩ :=
    pot_hasRanks_stabilization_partition hM T0.theory.hB_dim T0.map T0.theory.pot
      part0 hPart0 r₁0 r₀0 potPiece0
      (fun i => ⟨_, (hSpec0 i).1⟩) (fun i => (hCone0 i).geometry.ranks)
      ((d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β)
      (fun i hi => (hSpec0 i).2 hi)
  let T : PrestableTheory Y n β := { T0 with
    theory := { T0.theory with
      pot := E'
      valid := ⟨hLift, hCellC, hCellM, hNorm, hTrace, hCot, ⟨eRel⟩, hPerf, hbc, hproj,
        hPres'.trans hPres, α ≪≫ eE, by
          rw [Iso.trans_hom, CategoryTheory.Category.assoc, hComm, ← CategoryTheory.Category.assoc,
            hαEq, CategoryTheory.Category.assoc, eqToHom_trans]⟩ } }
  have hd : (n : ℤ) - 3 + (r₀' : ℤ) - r₁' = descendantCycleDim Y n (fun _ => 0) β := by
    rw [descendantCycleDim_eq]
    show (n : ℤ) - 3 + (r₀' : ℤ) - r₁' =
      (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β + (n : ℤ) - 3 -
        ∑ i : Fin n, (0 : ℤ)
    simp only [Finset.sum_const_zero]
    omega
  obtain ⟨W'⟩ := relativeBehrendFantechiConePresentation hM T.theory.hB_dim T.map E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hM T.theory.hB_dim T.map E'
      hRanks')
  have hSqT : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X T.B),
      HEq T.p p₀ ∧
      twoFibreProductStack T.p T.q = twoFibreProductStack p₀ T.q ∧
      HEq (TauCeti.Stack.twoFiberProduct.fst T.p T.q)
        (TauCeti.Stack.twoFiberProduct.fst p₀ T.q) ∧
      HEq (TauCeti.Stack.twoFiberProduct.snd T.p T.q)
        (TauCeti.Stack.twoFiberProduct.snd p₀ T.q) ∧
      HEq (twoFibreProductComm T.p T.q) (twoFibreProductComm p₀ T.q) ∧
      HEq (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β T.p T.q h F)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ T.q h F) :=
    ⟨T.p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨z', hz', -, hform'⟩ :=
    stableMapVfcFromPotOnSlice_formula (B := T.B) (C := T.C)
      (U := twoFibreProductStack T.p T.q) Y d n β
      (stableMapDMRealization Y n β) rfl T.p T.q
    (TauCeti.Stack.twoFiberProduct.fst T.p T.q) (TauCeti.Stack.twoFiberProduct.snd T.p T.q)
    (twoFibreProductComm T.p T.q)
    (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β T.p T.q h F)
    hSqT T.theory
  have hvirt' : virtualFundamentalClass Y n β = z' :=
    virtualFundamentalClass_eq_of_universal_slice Y d n β T.p T.q T.universal z' hz'
  refine ⟨T, r₁', r₀', W', hd, ?_⟩
  rw [hvirt']
  obtain ⟨part1, htop, hjEquiv, u1, huEquiv, -, -, -⟩ :=
    exists_singleton_conePresentationPartition T.map
  have hPiece1 : IsSeparatedDMFiniteType ((part1.piece PUnit.unit).toStackOver
      (stableMapDMRealization Y n β)) :=
    isSeparatedDMFiniteType_of_isFiberwiseEquiv u1 huEquiv hM
  obtain ⟨hjProper, hjFlat, hjPure⟩ := equiv_isProper_flat_pureDimensionZero hPiece1 hM
    ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)) hjEquiv
  obtain ⟨Ftop, wtop, hcompat, hBFtop⟩ := behrendFantechiVirtualClass_equiv hM hPiece1
    T.theory.hB_dim T.map
    (StackOver.Hom.mk' (((part1.piece PUnit.unit).inclusionOver
      (stableMapDMRealization Y n β)).left.vcomp T.p) (fun U x =>
        (StackOver.Hom.str_app T.map U _).trans
          (StackOver.Hom.str_app ((part1.piece PUnit.unit).inclusionOver
            (stableMapDMRealization Y n β)) U x)))
    ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)) hjEquiv hjFlat hjPure
    (Bicategory.rightUnitor _).symm E' W'
  obtain ⟨compIso, hcompEq⟩ := hcompat
  have hPullTop : Nonempty (E'.Pullback Ftop
      ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)).left
      (𝟙 T.base.X) (Bicategory.rightUnitor _).symm) := by
    refine ⟨⟨?_, compIso, hcompEq⟩⟩
    exact isIso_relativeDmCotangentDescent_of_equiv hM.1 hPiece1.1 T.theory.hB T.theory.hB
      T.p _ _ hjEquiv _ ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun _ =>
        show (𝟭 _).IsEquivalence from inferInstance) _ E'.presentation Ftop.presentation
  have hzdes := hform' PUnit part1 (fun _ => hPiece1) (fun _ => hjProper)
    (fun _ => r₁') (fun _ => r₀') (fun _ => Ftop) (fun _ => wtop) (fun _ => hPullTop)
    (descendantCycleDim Y n (fun _ => 0) β)
  have hfinal : chowProperPushforward ℂ (descendantCycleDim Y n (fun _ => 0) β) hPiece1 hM
        ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)) hjProper
        (cast (congrArg (rationalChowGroup
            ((part1.piece PUnit.unit).toStackOver (stableMapDMRealization Y n β)).X) hd)
          (behrendFantechiVirtualClass hPiece1 T.theory.hB_dim
            (StackOver.Hom.mk' (((part1.piece PUnit.unit).inclusionOver
              (stableMapDMRealization Y n β)).left.vcomp T.p) (fun U x =>
                (StackOver.Hom.str_app T.map U _).trans
                  (StackOver.Hom.str_app ((part1.piece PUnit.unit).inclusionOver
                    (stableMapDMRealization Y n β)) U x))) Ftop wtop)) =
      rationalChowReindex hd
        (behrendFantechiVirtualClass hM T.theory.hB_dim T.map T.theory.pot W') := by
    rw [← hBFtop, cast_eq_rationalChowReindex, rationalChowReindex_trans_apply,
      chowProperPushforward_reindex hPiece1 hM
        ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)) hjProper
        ((Int.add_zero ((n : ℤ) - 3 + (r₀' : ℤ) - r₁')).trans hd),
      ← rationalChowReindex_trans_apply]
    congr 1
    rw [← chowProperPushforward_reindex hPiece1 hM
      ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β)) hjProper
      (Int.add_zero _)]
    exact chowProperPushforward_flatPullback_of_equiv hPiece1 hM
      ((part1.piece PUnit.unit).inclusionOver (stableMapDMRealization Y n β))
      hjEquiv hjProper hjFlat hjPure _ _
    all_goals (first | exact hd | exact Int.add_zero _)
  rw [hzdes, Fintype.sum_unique, dif_pos hd]
  exact hfinal

end HodgeAtoms.Stack
