module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
public import HodgeConjecture.Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- Comparing two nested pushforward maps in singular homology collapses to the pushforward
along the composite, through the homology comparison isomorphism. -/
theorem homologyComparison_integralHomologyMap_comp
    {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (c : IntegralSingularHomology 2 X) :
    IntegralKronecker.homologyComparison Z 2
        (IntegralKronecker.integralHomologyMap 2 g
          (IntegralKronecker.integralHomologyMap 2 f c)) =
      homologyMap ℤ 2 (f ≫ g) (IntegralKronecker.homologyComparison X 2 c) := by
  rw [IntegralKronecker.homologyComparison_naturality 2 g,
    IntegralKronecker.homologyComparison_naturality 2 f, homologyMap_comp ℤ 2 f g]
  rfl

/-- The homology comparison takes a finite sum of integral pushforwards of chosen fundamental
classes to the finite sum of their rational homology pushforwards along the composites. -/
theorem homologyComparison_integralHomologyMap_sum
    {ι : Type*} [Fintype ι] {T C : TopCat.{0}} (p : C ⟶ T)
    (D : ι → TopCat.{0}) (q : ∀ i, D i ⟶ C)
    (c : ∀ i, Homology ℤ (D i) 2) :
    IntegralKronecker.homologyComparison T 2
      (IntegralKronecker.integralHomologyMap 2 p
        (∑ i, IntegralKronecker.integralHomologyMap 2 (q i)
          ((IntegralKronecker.homologyComparison (D i) 2).symm (c i)))) =
      ∑ i, homologyMap ℤ 2 (q i ≫ p) (c i) := by
  have hC : IntegralKronecker.homologyComparison C 2
      (∑ i, IntegralKronecker.integralHomologyMap 2 (q i)
        ((IntegralKronecker.homologyComparison (D i) 2).symm (c i))) =
      ∑ i, homologyMap ℤ 2 (q i) (c i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntegralKronecker.homologyComparison_naturality 2 (q i)]
    rw [AddEquiv.apply_symm_apply]
  calc IntegralKronecker.homologyComparison T 2
        (IntegralKronecker.integralHomologyMap 2 p
          (∑ i, IntegralKronecker.integralHomologyMap 2 (q i)
            ((IntegralKronecker.homologyComparison (D i) 2).symm (c i))))
      = homologyMap ℤ 2 p (IntegralKronecker.homologyComparison C 2
          (∑ i, IntegralKronecker.integralHomologyMap 2 (q i)
            ((IntegralKronecker.homologyComparison (D i) 2).symm (c i)))) := by
        rw [IntegralKronecker.homologyComparison_naturality 2 p]
    _ = homologyMap ℤ 2 p (∑ i, homologyMap ℤ 2 (q i) (c i)) := by rw [hC]
    _ = ∑ i, homologyMap ℤ 2 p (homologyMap ℤ 2 (q i) (c i)) := by
        exact map_sum _ _ _
    _ = ∑ i, homologyMap ℤ 2 (q i ≫ p) (c i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AlgebraicTopology.Singular.homologyMap_comp ℤ 2 (q i) p]
        rfl

/-- Scaffolding for `fiberPointCyclePairing`: the fibre degree of `η_{t₀}` pushes forward,
component by component, to the singular homology pushforwards of the fundamental classes of the
normalization components, against the comparison map to singular homology. -/
theorem fiberPointCyclePairing_markedMapFibreDegree
    (Y : Over (Spec (.of ℂ)))
    (n : ℕ)
    (T : Over (Spec (.of ℂ))) [IsLocallyNoetherian T.left] [IsProjective T.hom]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let s : ComplexPoint T := Over.homMk t₀ ht₀
    let ηB : MarkedMapObject Y.hom (𝟙 (Spec (.of ℂ))) n :=
      ((markedMapSlicePseudofunctor Y.hom n).map s.op.toLoc).toFunctor.obj eta
    let CB : Over (Spec (.of ℂ)) := Over.mk ηB.of.obj.curve.toBase
    let fOver : CB ⟶ Over.mk Y.hom :=
      Over.homMk (ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))) (by
        change (ηB.of.obj.map ≫ pullback.fst Y.hom (𝟙 (Spec (.of ℂ)))) ≫ Y.hom =
          ηB.of.obj.curve.toBase
        rw [Category.assoc, pullback.condition, Category.comp_id, ηB.of.obj.w])
    let gN : (∐ fun Z : irreducibleComponents CB.left =>
        Spec (CB.left.residueField Z.property.1.genericPoint)) ⟶ CB.left :=
      Limits.Sigma.desc (fun Z => CB.left.fromSpecResidueField Z.property.1.genericPoint)
    let insts := markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n ηB
    let hqc : QuasiCompact gN := insts.2.2.2.2.1
    let hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
    let N : Scheme := Scheme.Hom.normalization gN
    let ν : N ⟶ CB.left := Scheme.Hom.fromNormalization gN
    let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
    let Dc (Z : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
      Over.mk ((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ ηB.of.obj.curve.toBase)
    let iC (Z : irreducibleComponents N) : Dc Z ⟶ CB :=
      Over.homMk (N.irreducibleComponentι Z.1 Z.2 ≫ ν) rfl
    let hZ (Z : irreducibleComponents N) :
        SmoothOfRelativeDimension 1 (Dc Z).hom ∧ IsProjective (Dc Z).hom ∧
          ConnectedSpace (Dc Z).left :=
      insts.2.2.2.2.2.2.2 hqc hqs hNoeth Z
    IntegralKronecker.homologyComparison TY 2 (markedMapFibreDegree Y.left Y.hom n ηB) =
      ∑ᶠ Z : irreducibleComponents N,
        homologyMap ℤ 2 (complexAnalytification.map (iC Z ≫ fOver))
          (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
            (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)) := by
  intro TY s ηB CB fOver gN insts hqc hqs N ν hNoeth Dc iC hZ
  letI : QuasiCompact gN := hqc
  letI : QuasiSeparated gN := hqs
  letI : IsNoetherian N := hNoeth
  letI : Finite (irreducibleComponents N) :=
    finite_irreducibleComponents_of_isNoetherian (X := N)
  let fty : Fintype (irreducibleComponents N) := Fintype.ofFinite _
  letI : Fintype (irreducibleComponents N) := fty
  have hbase_sum :
      markedMapFibreDegree Y.left Y.hom n ηB =
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map fOver)
          (∑ Z : irreducibleComponents N,
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (iC Z))
              ((IntegralKronecker.homologyComparison
                  (TopCat.of (ComplexPoint (Dc Z))) 2).symm
                (Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
                  (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2)))) := by
    rw [markedMapFibreDegree_eq_finsum_fundamental_choose Y.left Y.hom n ηB,
      finsum_eq_sum_of_fintype]
  rw [hbase_sum]
  have hmain := @homologyComparison_integralHomologyMap_sum
    (irreducibleComponents N) fty TY (TopCat.of (ComplexPoint CB))
    (complexAnalytification.map fOver)
    (fun Z : irreducibleComponents N => TopCat.of (ComplexPoint (Dc Z)))
    (fun Z : irreducibleComponents N => complexAnalytification.map (iC Z))
    (fun Z : irreducibleComponents N =>
      Classical.choose (@integral_complex_fundamental_class 1 (Dc Z)
        (hZ Z).1 (hZ Z).2.1 (hZ Z).2.2))
  refine Eq.trans hmain ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Functor.map_comp]
  rfl

end HodgeAtoms.Stack
