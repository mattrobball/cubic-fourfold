module

public meta import HodgeAtoms.Blueprint.Attr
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
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree_normalized
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack

/-- For a reduced Noetherian prestable curve over `ℂ` with vanishing `H¹`, with normalization
components that are smooth connected projective curves, the class of a closed subscheme slice
is the finite sum of the pushed-forward classes of the normalization components. -/
theorem normalizationComponents_cycle
    (B C : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsReduced B.left] [AlgebraicGeometry.IsNoetherian B.left]
    [AlgebraicGeometry.LocallyOfFiniteType B.hom]
    [TauCeti.AlgebraicGeometry.PrestableFamily B.hom]
    [AlgebraicGeometry.IsLocallyNoetherian C.left]
    [AlgebraicGeometry.LocallyOfFiniteType (C.left ↘ Spec (.of ℂ))]
    (hH1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit B.left.ringCatSheaf) 1))
    (hkrullB : Order.krullDim B.left ≤ (1 : WithBot ℕ∞))
    (j : B.left ⟶ C.left) [AlgebraicGeometry.IsClosedImmersion j]
    (g : (∐ fun Z : irreducibleComponents B.left =>
        Spec (B.left.residueField Z.property.1.genericPoint)) ⟶ B.left)
    (hg : g = Limits.Sigma.desc (fun Z : irreducibleComponents B.left =>
      B.left.fromSpecResidueField Z.property.1.genericPoint))
    (hqc : AlgebraicGeometry.QuasiCompact g)
    (hqs : AlgebraicGeometry.QuasiSeparated g)
    (hNoeth : AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization g))
    [hFintypeN : Fintype (irreducibleComponents (Scheme.Hom.normalization g))]
    (hZ : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      SmoothOfRelativeDimension 1
        (Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ B.hom)).hom ∧
      AlgebraicGeometry.IsProjective
        (Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ B.hom)).hom ∧
      ConnectedSpace
        (Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ B.hom)).left)
    [hLNc : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      AlgebraicGeometry.IsLocallyNoetherian
        (Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ B.hom)).left]
    [hLFTc : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      AlgebraicGeometry.LocallyOfFiniteType
        ((Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ B.hom)).left ↘ Spec (.of ℂ))]
    (fZ : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
        Scheme.Hom.fromNormalization g) ≫ B.hom) ⟶ C)
    [hQCf : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      AlgebraicGeometry.QuasiCompact (fZ Z).left]
    (hfZ : ∀ Z : irreducibleComponents (Scheme.Hom.normalization g),
      (fZ Z).left =
        ((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
          Scheme.Hom.fromNormalization g) ≫ j) :
    HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ) =
      ∑ Z : irreducibleComponents (Scheme.Hom.normalization g),
        TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (fZ Z).left
          (HodgeAtoms.Chow.closedSubschemeCycle
            (𝟙 (Over.mk (((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
              Scheme.Hom.fromNormalization g) ≫ B.hom)).left) (1 : ℤ)) := by
  classical
  let N := Scheme.Hom.normalization g
  let ν := Scheme.Hom.fromNormalization g
  let Dc (Z : irreducibleComponents N) : Over (Spec (.of ℂ)) :=
    Over.mk (((N.irreducibleComponentι Z.1 Z.2 ≫ ν)) ≫ B.hom)
  let mapZ (Z : irreducibleComponents N) : (Dc Z).left ⟶ C.left := (fZ Z).left
  have hmapZ (Z : irreducibleComponents N) :
      mapZ Z = (N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ j := hfZ Z
  letI : AlgebraicGeometry.QuasiCompact g := hqc
  letI : AlgebraicGeometry.QuasiSeparated g := hqs
  letI : AlgebraicGeometry.IsNoetherian N := hNoeth
  haveI hSmoothZ : ∀ Z : irreducibleComponents N,
      SmoothOfRelativeDimension 1 (Dc Z).hom := fun Z => (hZ Z).1
  haveI hProjZ : ∀ Z : irreducibleComponents N, IsProjective (Dc Z).hom :=
    fun Z => (hZ Z).2.1
  haveI hConnZ : ∀ Z : irreducibleComponents N, ConnectedSpace (Dc Z).left :=
    fun Z => (hZ Z).2.2
  haveI hSmoothClassZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.Smooth (Dc Z).hom :=
    fun Z => SmoothOfRelativeDimension.smooth 1 (Dc Z).hom
  haveI hRedZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.IsReduced (Dc Z).left :=
    fun Z => isReduced_of_smooth (Dc Z).hom
  haveI hIrrZ : ∀ Z : irreducibleComponents N,
      IrreducibleSpace (Dc Z).left :=
    fun Z => irreducibleSpace_of_smooth_connectedSpace (Dc Z).hom
  haveI hIntZ : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.IsIntegral (Dc Z).left :=
    fun Z => isIntegral_of_irreducibleSpace_of_isReduced (Dc Z).left
  haveI hLN_Z : ∀ Z : irreducibleComponents N,
      IsLocallyNoetherian (Dc Z).left :=
    fun Z => LocallyOfFiniteType.isLocallyNoetherian (Dc Z).hom
  haveI hLFT_Z : ∀ Z : irreducibleComponents N,
      AlgebraicGeometry.LocallyOfFiniteType ((Dc Z).left ↘ Spec (.of ℂ)) :=
    fun Z => inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType (Dc Z).hom)
  have hbc := normalization_component_bijection ℂ B.left B.hom
  dsimp only at hbc
  rw [← hg] at hbc
  let zOf (Z : irreducibleComponents N) : B.left :=
    (hbc.mapsTo Z.2).1.genericPoint
  have hgenZ (Z : irreducibleComponents N) :
      IsGenericPoint (zOf Z) (closure (ν '' Z.1)) := by
    exact (hbc.mapsTo Z.2).1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents _ (hbc.mapsTo Z.2))
  have htopB : topologicalKrullDim B.left = 1 :=
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily B.hom).1
  have htopB_le : topologicalKrullDim B.left ≤ (1 : WithBot ℕ∞) := by
    rw [htopB]
  have hpureB : TauCeti.IsPureDimensional 1 B.left := by
    have hPureRel : TauCeti.AlgebraicGeometry.PureRelativeDimension 1 B.hom := inferInstance
    exact ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field B.hom).mp hPureRel).2
  have hdimE (E : irreducibleComponents B.left) : topologicalKrullDim E.1 = 1 :=
    (TauCeti.isPureDimensional_iff.mp hpureB) E.1 E.2
  let pdEquiv := TauCeti.AlgebraicGeometry.Chow.pointsOfDimensionEquivIrreducibleComponents
    (X := B.left) (n := 1) htopB_le
  have hptZ (Z : irreducibleComponents N) :
      zOf Z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ) := by
    let E : irreducibleComponents B.left := ⟨closure (ν '' Z.1), hbc.mapsTo Z.2⟩
    let x : TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ) :=
      pdEquiv.symm ⟨E.1, E.2, hdimE E⟩
    have hxcl : closure {x.1} = E.1 := by
      simpa [x, E, pdEquiv] using
        (TauCeti.AlgebraicGeometry.Chow.closure_pointsOfDimensionEquivIrreducibleComponents_symm_apply
          (hX := htopB_le) (Z := ⟨E.1, E.2, hdimE E⟩))
    have hxgen : IsGenericPoint x.1 E.1 := isGenericPoint_def.mpr hxcl
    have hEq : zOf Z = x.1 := (hgenZ Z).eq hxgen
    rw [hEq]
    exact x.2
  have hzOf_inj : Function.Injective zOf := by
    intro Z₁ Z₂ h
    have hset : closure (ν '' Z₁.1) = closure (ν '' Z₂.1) := by
      rw [← (hgenZ Z₁).def, ← (hgenZ Z₂).def, h]
    have hZ := hbc.injOn Z₁.2 Z₂.2 hset
    exact Subtype.ext hZ
  have hzOf_surj : ∀ z : B.left,
      z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ) →
        ∃ Z : irreducibleComponents N, zOf Z = z := by
    intro z hz
    let x : TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ) := ⟨z, hz⟩
    let E := pdEquiv x
    have hEcl : closure ({z} : Set B.left) = E.1 := by
      have h := TauCeti.AlgebraicGeometry.Chow.coe_pointsOfDimensionEquivIrreducibleComponents_apply
        (hX := htopB_le) (x := x)
      simpa [E, x] using h.symm
    obtain ⟨Zset, hZmem, hZeq⟩ := hbc.surjOn (show E.1 ∈ irreducibleComponents B.left from E.2.1)
    let Z : irreducibleComponents N := ⟨Zset, hZmem⟩
    have hZgen : IsGenericPoint (zOf Z) E.1 := by
      have h : IsGenericPoint (zOf Z) (closure (ν '' Zset)) := hgenZ Z
      have hZeq' : closure (ν '' Zset) = E.1 := hZeq
      rw [hZeq'] at h
      exact h
    have hzgen : IsGenericPoint z E.1 := isGenericPoint_def.mpr hEcl
    exact ⟨Z, hZgen.eq hzgen⟩
  have hνZ_eq (Z : irreducibleComponents N) :
      (N.irreducibleComponentι Z.1 Z.2 ≫ ν)
          (genericPoint (N.irreducibleComponent Z.1 Z.2)) = zOf Z := by
    have hxN_gen : IsGenericPoint (N.irreducibleComponentι Z.1 Z.2
        (genericPoint (N.irreducibleComponent Z.1 Z.2))) Z.1 := by
      have h := (genericPoint_spec (N.irreducibleComponent Z.1 Z.2)).image
        (N.irreducibleComponentι Z.1 Z.2).continuous
      have hr : Set.range (N.irreducibleComponentι Z.1 Z.2) = Z.1 := by
        simpa using Stacks.AlgebraicGeometry.range_irreducibleComponentι N Z.1 Z.2
      have himg : closure ((N.irreducibleComponentι Z.1 Z.2) '' Set.univ) = Z.1 := by
        rw [Set.image_univ, hr, (isClosed_of_mem_irreducibleComponents Z.1 Z.2).closure_eq]
      rw [himg] at h
      exact h
    exact (hxN_gen.image ν.continuous).eq (hgenZ Z)
  have hξD (Z : irreducibleComponents N) :
      genericPoint (Dc Z).left ∈
        TauCeti.AlgebraicGeometry.Chow.pointsOfDimension (Dc Z).left (1 : ℤ) :=
    HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth (Z := Dc Z) 1
  have hcycleD (Z : irreducibleComponents N) :
      HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ) =
        ⟨Function.locallyFinsuppWithin.single (genericPoint (Dc Z).left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hξD Z)⟩ := by
    apply Subtype.ext
    ext y
    have hOrder : Order.krullDim (Dc Z).left = (1 : WithBot ℕ∞) :=
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := (Dc Z).hom) (d := 1)
    have hcoord := (HodgeAtoms.IncidenceChowClass.reduced_closedSubschemeCycle_apply
      (X := (Dc Z).left) (Z := (Dc Z).left) (i := (𝟙 (Dc Z).left)) (d := 1)
      (le_of_eq hOrder)).1 y
    have hcoord' : (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ) :
        AlgebraicCycle (Dc Z).left ℤ) y =
          if y ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension (Dc Z).left (1 : ℤ)
            then 1 else 0 := by
      simpa using hcoord
    rw [hcoord']
    by_cases hy : y = genericPoint (Dc Z).left
    · subst hy
      rw [if_pos (hξD Z), Function.locallyFinsuppWithin.single_apply, if_pos rfl]
    · have hnot : y ∉
          TauCeti.AlgebraicGeometry.Chow.pointsOfDimension (Dc Z).left (1 : ℤ) := by
        intro hmem
        have hiff := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
          ℂ (X := (Dc Z).left) (n := 1) (by
            rw [Scheme.topologicalKrullDim_eq_orderKrullDim]; exact hOrder) (x := y)
        exact hy (hiff.mp hmem)
      rw [if_neg hnot, Function.locallyFinsuppWithin.single_apply, if_neg hy]
  have hterm_eq (Z : irreducibleComponents N) :
      ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left (1 : ℤ)) :
          AlgebraicCycle C.left ℤ) =
        Function.locallyFinsuppWithin.single (j (zOf Z)) (1 : ℤ) := by
    rw [hcycleD Z]
    have hfdeg : (mapZ Z).residueDegree
        (genericPoint (Dc Z).left) = 1 := by
      rw [hmapZ Z]
      change (((N.irreducibleComponentι Z.1 Z.2 ≫ ν) ≫ j).residueDegree
        (genericPoint (N.irreducibleComponent Z.1 Z.2))) = 1
      rw [AlgebraicGeometry.Scheme.Hom.residueDegree_comp]
      have h1 : (N.irreducibleComponentι Z.1 Z.2 ≫ ν).residueDegree
          (genericPoint (N.irreducibleComponent Z.1 Z.2)) = 1 :=
        HodgeAtoms.Stack.normalization_component_residueDegree_eq_one
          B.left B.hom hH1 g hg Z
      have h2 : j.residueDegree ((N.irreducibleComponentι Z.1 Z.2 ≫ ν)
          (genericPoint (N.irreducibleComponent Z.1 Z.2))) = 1 :=
        Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion j _
      rw [h1, h2]
    have himg : mapZ Z (genericPoint (Dc Z).left) = j (zOf Z) := by
      rw [hmapZ Z]
      change j ((N.irreducibleComponentι Z.1 Z.2 ≫ ν)
        (genericPoint (N.irreducibleComponent Z.1 Z.2))) = j (zOf Z)
      rw [hνZ_eq Z]
    rw [TauCeti.AlgebraicGeometry.Chow.cyclesMap_single ℂ (mapZ Z)
      (HodgeAtoms.Chow.single_mem_cyclesOfDimension (hξD Z)), himg, hfdeg]
    simp
  have hj_inj : Function.Injective j :=
    (IsClosedImmersion.isClosedEmbedding j).injective
  have hL := (HodgeAtoms.IncidenceChowClass.reduced_closedSubschemeCycle_apply
    (X := C.left) (Z := B.left) (i := j) (d := 1) hkrullB)
  apply Subtype.ext
  ext y
  have hRHSval :
      ((∑ Z : irreducibleComponents N,
          TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left (1 : ℤ)) :
        AlgebraicCycle C.left ℤ) =
      ∑ Z : irreducibleComponents N,
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
          AlgebraicCycle C.left ℤ) := by
    simpa using map_sum
      (TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left (1 : ℤ)).subtype
      (fun Z : irreducibleComponents N =>
        TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)))
      Finset.univ
  have hsum_eq :
      (∑ Z : irreducibleComponents N,
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
          AlgebraicCycle C.left ℤ)) =
      ∑ Z : irreducibleComponents N,
        Function.locallyFinsuppWithin.single (j (zOf Z)) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun Z _ => hterm_eq Z
  change (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ) :
      AlgebraicCycle C.left ℤ) y =
    ((∑ Z : irreducibleComponents N,
      TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension C.left (1 : ℤ)) :
      AlgebraicCycle C.left ℤ) y
  rw [hRHSval]
  have hsum_apply :
      (∑ Z : irreducibleComponents N,
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
          AlgebraicCycle C.left ℤ)) y =
      ∑ Z : irreducibleComponents N,
        ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
          AlgebraicCycle C.left ℤ) y) := by
    simpa using (sum_apply Finset.univ
      (fun Z : irreducibleComponents N =>
        (TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
          AlgebraicCycle C.left ℤ)) y)
  rw [hsum_apply]
  by_cases hy : ∃ z : B.left, j z = y
  · obtain ⟨z, rfl⟩ := hy
    have hLz : (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ) :
        AlgebraicCycle C.left ℤ) (j z) =
          if z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ)
            then 1 else 0 := by
      simpa using hL.1 z
    rw [hLz]
    have hsum_eval :
        (∑ Z : irreducibleComponents N,
          ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
            AlgebraicCycle C.left ℤ) (j z))) =
        ∑ Z : irreducibleComponents N,
          (if zOf Z = z then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [hterm_eq Z, Function.locallyFinsuppWithin.single_apply]
      have hiff : j (zOf Z) = j z ↔ zOf Z = z := by
        constructor
        · intro h; exact hj_inj h
        · intro h; rw [h]
      by_cases hzz : zOf Z = z
      · have hjz : j z = j (zOf Z) := by rw [hzz]
        simp [hzz, hjz]
      · have hjz : ¬ j z = j (zOf Z) := by
          intro h; exact hzz (hj_inj h.symm)
        simp [hzz, hjz]
    rw [hsum_eval]
    by_cases hz : z ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension B.left (1 : ℤ)
    · rw [if_pos hz]
      obtain ⟨Z0, hZ0⟩ := hzOf_surj z hz
      rw [Finset.sum_eq_single Z0]
      · have h0 : zOf Z0 = z := hZ0
        simp [h0]
      · intro Z _ hne
        have hzof : zOf Z ≠ z := by
          intro hEq
          apply hne
          apply hzOf_inj
          rw [hEq, hZ0]
        simp [hzof]
      · intro hmem; exact absurd (Finset.mem_univ Z0) hmem
    · rw [if_neg hz]
      have hzero : ∀ Z : irreducibleComponents N,
          (if zOf Z = z then (1 : ℤ) else 0) = 0 := by
        intro Z
        rw [if_neg]
        intro hEq
        apply hz
        rw [← hEq]
        exact hptZ Z
      simp [hzero]
  · have hy' : y ∉ Set.range j := by
      rintro ⟨z, rfl⟩; exact hy ⟨z, rfl⟩
    have hL0 : (HodgeAtoms.Chow.closedSubschemeCycle j (1 : ℤ) :
        AlgebraicCycle C.left ℤ) y = 0 := hL.2 y hy'
    rw [hL0]
    have hRHS0 :
        (∑ Z : irreducibleComponents N,
          ((TauCeti.AlgebraicGeometry.Chow.cyclesMap ℂ (mapZ Z)
            (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Dc Z).left) (1 : ℤ)) :
            AlgebraicCycle C.left ℤ) y)) = 0 := by
      refine Finset.sum_eq_zero fun Z _ => ?_
      rw [hterm_eq Z, Function.locallyFinsuppWithin.single_apply]
      rw [if_neg]
      intro hpoint
      apply hy
      refine ⟨zOf Z, ?_⟩
      exact hpoint.symm
    rw [hRHS0]

end HodgeAtoms.Stack
