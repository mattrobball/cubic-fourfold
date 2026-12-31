module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.stalk_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_fibre
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import StacksFrontier.AlgebraicGeometry.Modules.LocallySplitShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- The normalization sequence `0 → O_D → ν_* O_D̃ → ∏_q k(q) → 0` is short exact for a
proper reduced curve `D` over an algebraically closed field whose irreducible components
all have dimension one and whose closed points have the smooth or ordinary-node completed
local ring alternatives, for every ordering of the two normalization branches at every
ordinary node. -/
theorem stabilizationChart_shortExact
    (K : Type) [Field K] [IsAlgClosed K] (D : Scheme)
    (rho : D ⟶ Spec (CommRingCat.of K)) [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra K (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (rho x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K))))))
    [Finite («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho)] :
    let g := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D rho
    ∀ (e : ∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho,
        Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1),
    let Dtilde := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    letI : Fintype («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) := Fintype.ofFinite _
    letI : DecidableEq («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) := Classical.decEq _
    letI : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
    letI : HasBiproduct (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
    let source : D.Modules :=
      (Scheme.Modules.pushforward nu).obj (SheafOfModules.unit Dtilde.ringCatSheaf)
    let u : SheafOfModules.unit D.ringCatSheaf ⟶ source :=
      SheafOfModules.unitToPushforwardObjUnit nu.toRingCatSheafHom
    let Qsh : D.Modules :=
      ⨁ fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => D.skyscraperResidueField q.1
    let δ : source ⟶ Qsh :=
      branchDifference nu (fun q => q.1) (fun q j => (e q j).val) (fun q j => (e q j).property)
        (fun q j => by
          let b := e q j
          let hbranches := two_branches_and_residue_maps K D rho q
          exact (Function.Bijective.of_comp_iff
            (((D.residueFieldCongr b.property).inv ≫ nu.residueFieldMap b.val).hom) hbranches.1).mp
            (hbranches.2.2 b).2.1)
    let QshS : SheafOfModules D.ringCatSheaf := Qsh
    let z : SheafOfModules.unit D.ringCatSheaf ⟶ QshS := 0
    ∃ w : u ≫ δ = z,
      (ShortComplex.mk (C := SheafOfModules D.ringCatSheaf) u δ w).ShortExact := by
  intro g e Dtilde nu source u Qsh δ QshS z
  have hordered := stalk_exactness K D rho hDim hCompleted e
  have hzero : u ≫ δ = z := hordered.2.2.1
  have hstalk (x : D) :
      Function.Injective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf u)) ∧
        AddMonoidHom.ker
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf δ)).hom =
          AddMonoidHom.range
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf u)).hom ∧
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf δ)) := by
    exact hordered.2.2.2.2.1 x
  let complex := ShortComplex.mk u δ hzero
  let forgetModules := SheafOfModules.toSheaf D.ringCatSheaf
  have hAbExact : (complex.map forgetModules).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [ShortComplex.ab_exact_iff_range_eq_ker]
    exact (hstalk x).2.1.symm
  have hAbMono : Mono (complex.map forgetModules).f := by
    rw [TopCat.Presheaf.mono_iff_stalk_mono]
    intro x
    rw [AddCommGrpCat.mono_iff_injective]
    exact (hstalk x).1
  have hAbEpi : Epi (complex.map forgetModules).g := by
    rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
    rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
    intro x
    exact (hstalk x).2.2
  exact ⟨hzero, ShortComplex.ShortExact.mk'
    ((complex.exact_map_iff_of_faithful forgetModules).1 hAbExact)
    (forgetModules.mono_of_mono_map hAbMono) (forgetModules.epi_of_epi_map hAbEpi)⟩
