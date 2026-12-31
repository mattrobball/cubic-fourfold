module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_tangent_cotangent_dual_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On a smooth cubic fourfold, the tangent first-Chern degree of an effective numerical curve class is three times its degree against `O_V(1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.tangent_degree"]
theorem cubicEuler_tangent_degree
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI hSmoothOver : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hsmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap)
    letI : IsProper (V.over.left ↘ Spec (.of ℂ)) := by
      change IsProper V.structureMap
      exact IsProjective.isProper (f := V.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme)
        (V.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap
      infer_instance
    ∀ (w : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V.scheme)
      (hw : QuotientAddGroup.mk w ∈ effectiveNumericalCurveClasses V.structureMap),
      numericalTangentFirstChernDegree (k := ℂ) (X := V.over.left)
          (TopologicalSpace.dim V.scheme) ⟨QuotientAddGroup.mk w, hw⟩ =
        3 * _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX w := by
  intro Yoh V X i P power powerU OX w hw
  classical
  letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  letI : IsProjective Yoh.hom :=
    cubicHypersurface_isProjective F hF hhom hsmooth
  letI : AlgebraicGeometry.IsIntegral Yoh.left :=
    (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  letI : QuasiSeparated Yoh.hom := inferInstance
  letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
  letI : ConnectedSpace Yoh.left := inferInstance
  letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
  letI : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
  letI : IsProjective V.over.hom := V.projective
  letI : Smooth V.over.hom := V.smooth
  letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap)
  letI : IsProper (V.over.left ↘ Spec (.of ℂ)) := by
    change IsProper V.structureMap
    exact IsProjective.isProper (f := V.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme)
      (V.over.left ↘ Spec (.of ℂ)) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap
    infer_instance
  letI : Smooth (V.over.left ↘ Spec ↧ℂ) := by
    change Smooth V.over.hom
    infer_instance
  letI : CompactSpace V.scheme := QuasiCompact.compactSpace_of_compactSpace V.structureMap
  let tangent := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ V.over.left).dual
  let tRank : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank V.over.left
      (TopologicalSpace.dim V.scheme) :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff tangent
      (TopologicalSpace.dim V.scheme)).2 (HodgeAtoms.actualTangentCotangentDualRank V.over
        (TopologicalSpace.dim V.scheme))⟩
  let detT : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant V.scheme
      (TopologicalSpace.dim V.scheme)).obj tRank
  have hA : numericalTangentFirstChernDegree (k := ℂ) (X := V.over.left)
        (TopologicalSpace.dim V.scheme) ⟨QuotientAddGroup.mk w, hw⟩ =
      degreeOnNumericalQuotient V.structureMap detT (QuotientAddGroup.mk w) := rfl
  have hB : degreeOnNumericalQuotient V.structureMap detT (QuotientAddGroup.mk w) =
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap detT w := by
    exact QuotientAddGroup.lift_mk' _ (iInf_le _ detT) w
  have hkrull : topologicalKrullDim ↥V.scheme = (4 : WithBot ℕ∞) := by
    haveI hS : SmoothOfRelativeDimension 4 V.structureMap := by
      change SmoothOfRelativeDimension 4 Yoh.hom
      infer_instance
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      V.structureMap
  have hdim : TopologicalSpace.dim V.scheme = 4 := by
    show ((topologicalKrullDim ↥V.scheme).unbotD 0).toNat = 4
    rw [hkrull]
    rfl
  letI : AlgebraicGeometry.IsIntegral V.over.left := by
    change AlgebraicGeometry.IsIntegral Yoh.left
    infer_instance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.over.hom := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.structureMap
    infer_instance
  let Kinv : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
    ⟨(ihom (canonicalSheaf V.over (TopologicalSpace.dim V.scheme))).obj
        (SheafOfModules.unit V.scheme.ringCatSheaf),
      (determinant_tangent_iso_dual_canonical V.over
        (TopologicalSpace.dim V.scheme)).2⟩
  have hIso : detT.obj ≅ Kinv.obj := by
    dsimp only [detT, tRank, tangent, Kinv]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact (determinant_tangent_iso_dual_canonical V.over
      (TopologicalSpace.dim V.scheme)).1.some
  let twist : ℤ → Scheme.Modules V.scheme := fun k =>
    (Scheme.Modules.pullback (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k)
  obtain ⟨hCan⟩ := HodgeAtoms.canonical_sheaf F hF hhom hsmooth
  have hω : HodgeAtoms.canonicalSheaf V.over (TopologicalSpace.dim V.scheme) ≅ twist (-3 : ℤ) := by
    rw [← hdim] at hCan
    exact hCan
  obtain ⟨hInv, hUnit, hAdd, hTriple⟩ :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition» F hF hhom
  let L3m : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme := ⟨twist (-3 : ℤ), hInv (-3)⟩
  let L3 : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme := ⟨twist (3 : ℤ), hInv 3⟩
  have hsum : TauCeti.AlgebraicGeometry.LineBundleClass.mk L3m *
        TauCeti.AlgebraicGeometry.LineBundleClass.mk L3 = 1 := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff]
    obtain ⟨h0⟩ := hUnit
    obtain ⟨hAdd33⟩ := (hAdd (-3 : ℤ) 3).2.2.2
    exact ⟨CategoryTheory.eqToIso
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L3m L3) ≪≫ hAdd33 ≪≫ h0⟩
  have hcls : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L3m) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L3 := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk, inv_eq_iff_mul_eq_one]
    exact hsum
  obtain ⟨hIso3⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hcls
  have hIsoDual : Kinv.obj ≅ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L3m).obj :=
    SheafOfModules.dualIso hω ≪≫ CategoryTheory.eqToIso
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L3m).symm
  have hPairIso : ∀ {L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme},
      Nonempty (L.obj ≅ M.obj) →
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L w =
        _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap M w := by
    intro L M ⟨e⟩
    let zFree := Finsupp.toFreeAddCommGroup
      ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme) w)
    rw [_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq,
        _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing_eq]
    change FreeAddCommGroup.lift _ zFree = FreeAddCommGroup.lift _ zFree
    apply congrArg (fun degree => FreeAddCommGroup.lift degree zFree)
    funext x
    let rep := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative V.structureMap x.1 x.2
    let : (Classical.choose rep).Over (Spec (.of ℂ)) := Classical.choose (Classical.choose_spec rep)
    apply TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ
    simpa only [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] using
      (Scheme.Modules.pullback _).mapIso e
  have hPairDet : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap detT w =
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L3 w :=
    hPairIso ⟨hIso ≪≫ hIsoDual ≪≫ hIso3⟩
  have hsmul : ∀ (g : {x : V.scheme // Order.height x = 1} → ℤ)
      (x : FreeAddCommGroup {x : V.scheme // Order.height x = 1}),
      (3 : ℤ) * FreeAddCommGroup.lift g x = FreeAddCommGroup.lift (fun i => (3 : ℤ) * g i) x := by
    intro g x
    have h2 : ((3 : ℤ) • FreeAddCommGroup.lift g) x =
        FreeAddCommGroup.lift (fun i => (3 : ℤ) * g i) x := by
      refine FreeAddCommGroup.lift_unique _ _ ?_
      intro y
      simp [FreeAddCommGroup.lift_apply_of]
    simpa using h2
  have key : ∀ y : {x : V.scheme // Order.height x = 1},
      _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L3
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single y (1 : ℤ))) =
        3 * _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm (Finsupp.single y (1 : ℤ))) := by
    intro y
    obtain ⟨C, hOver, hCurve, i0, hiCI, hbase, hgen⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative V.structureMap y.1 y.2
    letI : C.Over (Spec (.of ℂ)) := hOver
    letI : C.IsCurveOver ℂ := hCurve
    letI : IsClosedImmersion i0 := hiCI
    rw [HodgeAtoms.oneCyclePairing_single_eq_eulerDegree V.structureMap L3 y.1 y.2 C i0 hbase hgen,
        HodgeAtoms.oneCyclePairing_single_eq_eulerDegree V.structureMap OX y.1 y.2 C i0 hbase hgen]
    let j : Over.mk (C ↘ Spec (.of ℂ)) ⟶ V.over := Over.homMk i0 (by exact hbase)
    have hCurveAdd := («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive» C).2 V.over j 3 (by norm_num) (twist 3) (twist 1) (hInv 3) (hInv 1)
      ((hAdd (2 : ℤ) 1).2.2.2.some.symm ≪≫
        TauCeti.SheafOfModules.tensorProductCongrLeft V.scheme.sheaf
          (hAdd (1 : ℤ) 1).2.2.2.some.symm)
    have hcongr3 : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i0).obj L3 =
        ⟨(Scheme.Modules.pullback i0).obj (L3.obj),
          @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C V.scheme i0 L3.obj
            L3.property⟩ := by
      congr
    have hcongrOX : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i0).obj OX =
        ⟨(Scheme.Modules.pullback i0).obj (OX.obj),
          @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback C V.scheme i0 OX.obj
            OX.property⟩ := by
      congr
    rw [hcongr3, hcongrOX]
    exact hCurveAdd
  have hTwist3 : _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L3 w =
      3 * _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX w := by
    have hfree : ∀ (u : FreeAddCommGroup {x : V.scheme // Order.height x = 1}),
        (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L3
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm (FreeAddCommGroup.toFinsupp u))) =
        3 * (_root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm (FreeAddCommGroup.toFinsupp u))) := by
      intro u
      induction u using FreeAddCommGroup.induction_on with
      | zero => simp
      | of y =>
          simp only [FreeAddCommGroup.toFinsupp_of]
          exact key y
      | neg y ih =>
          simp only [map_neg, mul_neg, FreeAddCommGroup.toFinsupp_of]
          rw [key y]
      | add x y hx hy => simp [map_add, hx, hy, mul_add]
    have hw : w = (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm
        (FreeAddCommGroup.toFinsupp (Finsupp.toFreeAddCommGroup
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme) w))) := by
      simp [FreeAddCommGroup.toFinsupp_toFreeAddCommGroup]
    rw [hw]
    exact hfree _
  calc numericalTangentFirstChernDegree (k := ℂ) (X := V.over.left)
        (TopologicalSpace.dim V.scheme) ⟨QuotientAddGroup.mk w, hw⟩
      = _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap detT w :=
        hA.trans hB
    _ = _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L3 w :=
        hPairDet
    _ = 3 * _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap OX w :=
        hTwist3

end HodgeAtoms
