module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_subsheaf_relation
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.dual_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complexification
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclPullbackMono
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped BigOperators DirectSum

namespace HodgeAtoms

/-- The rational Grothendieck relation on the projective bundle of lines
`P(E) = Proj_Y(Sym(E^∨))` for a finite locally free sheaf `E` of constant rank `r ≥ 1` over a
complex scheme `Y`. -/
@[blueprint "projective_bundle_rational_chern_relation"]
theorem projectiveBundle_rationalChernRelation
    (Y : Over (Spec (CommRingCat.of ℂ)))
    {r : ℕ} (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (hrank : ∀ x : Y.left, ∃ U : Y.left.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.obj ≅
        SheafOfModules.free (ULift.{0} (Fin r))))
    (dP : ℕ)
    [SmoothOfRelativeDimension dP
      (Over.mk ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫
        Y.hom)).hom]
    [T2Space (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    [SecondCountableTopology (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    [CompactSpace (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))] :
    let bundle := projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank
    let PT : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ Y.hom)
    let πOver : PT ⟶ Y := Over.homMk bundle.1.hom rfl
    let TD := TopCat.of (ComplexPoint PT)
    let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom
        (algebraicLineBundleFirstChernClass PT dP bundle.2))
    let pOrd : OrdinaryCohomologyRing (ComplexPoint PT) ℚ :=
      DirectSum.of (fun n =>
        (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2 p
    let hfin : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
    ∑ i : Fin (r + 1),
      (DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (TopCat.ofHom (Point.continuousMap πOver)) n).hom.toAddMonoidHom)
        (algebraicBundleChernClass Y r E ℚ (i.cast (congrArg (· + 1) hfin.symm)))) *
        pOrd ^ (r - i.val) = 0 := by
  classical
  dsimp only
  let Dqc := HodgeAtoms.Stack.dualQuasicoherent ⟨E.obj.obj, E.obj.property⟩
  let bundle := projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank
  let PT : Over (Spec (CommRingCat.of ℂ)) := Over.mk (bundle.1.hom ≫ Y.hom)
  let πOver : PT ⟶ Y := Over.homMk bundle.1.hom rfl
  let TD : TopCat.{0} := TopCat.of (ComplexPoint PT)
  let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
  let πTop : TD ⟶ TY := TopCat.ofHom (Point.continuousMap πOver)
  let p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (integralCoefficientMap TD 2).hom ((cochainModelComparison ℤ TD 2).hom
      (algebraicLineBundleFirstChernClass PT dP bundle.2))
  let pOrd : OrdinaryCohomologyRing (ComplexPoint PT) ℚ :=
    DirectSum.of (fun n =>
      (TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type)) 2 p
  let hfin : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  let c1L : TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    algebraicLineBundleComplexFirstChern PT (HodgeAtoms.Stack.schemeTautologicalLine Dqc)
  let c1LOrd : OrdinaryCohomologyRing (ComplexPoint PT) ℂ :=
    DirectSum.of (fun n =>
      (TD.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 c1L
  have hmapPOrd :
      DirectSum.map (rationalToComplexCohomology TD) pOrd = c1LOrd := by
    show DirectSum.map (rationalToComplexCohomology TD) (DirectSum.of _ 2 p) =
      DirectSum.of _ 2 c1L
    rw [DirectSum.map_of]
    congr 1
    rw [HodgeAtoms.Stack.rationalToComplexCohomology_integralCoefficientMap' TD 2
      (algebraicLineBundleFirstChernClass PT dP bundle.2)]
    rw [complexIntegralClass_algebraicLineBundleFirstChernClass PT dP bundle.2]
    let L : TauCeti.AlgebraicGeometry.InvertibleSheaf PT.left :=
      HodgeAtoms.Stack.schemeTautologicalLine Dqc
    have hb2 : (bundle.2 : TauCeti.AlgebraicGeometry.InvertibleSheaf PT.left) = L.dual := by
      dsimp only [bundle, L, Dqc, projectiveBundleOfLines]
      exact Eq.refl _
    have hdual : algebraicLineBundleComplexFirstChern PT L.dual = -c1L :=
      algebraicLineBundleComplexFirstChern_dual_of_iso PT dP L L (Iso.refl _)
    rw [hb2, hdual, neg_neg]
  have hMapPow : ∀ n : ℕ,
      DirectSum.map (rationalToComplexCohomology TD) (pOrd ^ n) = c1LOrd ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact rationalToComplexMap_one (ComplexPoint PT)
    | succ n ih =>
      rw [pow_succ, pow_succ, rationalToComplexMap_mul (ComplexPoint PT), hmapPOrd, ih]
  have hmapπStar : ∀ x : OrdinaryCohomologyRing (ComplexPoint Y) ℚ,
      DirectSum.map (rationalToComplexCohomology TD)
        (DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) πTop n).hom.toAddMonoidHom) x) =
        ordinaryCohomologyPullback ℂ (Point.continuousMap πOver)
          (DirectSum.map (rationalToComplexCohomology TY) x) := by
    intro x
    apply DirectSum.ext_iff.mpr
    intro n
    rw [DirectSum.map_apply, DirectSum.map_apply]
    change rationalToComplexCohomology TD n ((TopCat.singularCohomologyMap πTop n).hom (x n)) =
      (ordinaryCohomologyPullback ℂ πTop.hom (DirectSum.map (rationalToComplexCohomology TY) x)) n
    rw [HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ πTop, DirectSum.map_apply]
    exact (rationalToComplexCohomology_naturality πTop n (x n)).symm
  obtain ⟨a0⟩ := exists_topologicalVectorBundleOnPointsAtlas Y r E
  have hmapγ : ∀ i : Fin (r + 1),
      DirectSum.map (rationalToComplexCohomology TY)
        (algebraicBundleChernClass Y r E ℚ (i.cast (congrArg (· + 1) hfin.symm))) =
      algebraicBundleChernClass Y r E ℂ (i.cast (congrArg (· + 1) hfin.symm)) := by
    intro i
    rw [algebraicBundleChernClass_eq Y r E a0 ℚ,
      masterNormalChernClass_rationalToComplex,
      ← algebraicBundleChernClass_eq Y r E a0 ℂ]
  have hkey0 : ∑ i : Fin (r + 1),
      ordinaryCohomologyPullback ℂ (Point.continuousMap πOver)
          (algebraicBundleChernClass Y r E ℂ (i.cast (congrArg (· + 1) hfin.symm))) *
        c1LOrd ^ (r - i.val) = 0 := by
    have key0 := algebraicBundleChernClass_relation_of_line_subsheaf PT Y πOver r E
      (HodgeAtoms.Stack.schemeTautologicalLine Dqc)
      (HodgeAtoms.Stack.schemeTautologicalIncl ⟨E.obj.obj, E.obj.property⟩)
      (fun x => HodgeAtoms.Stack.schemeTautologicalIncl_pullback_mono
        ⟨E.obj.obj, E.obj.property⟩ x.left)
    let e : Fin (r + 1) ≃ Fin (Module.finrank ℂ (Fin r → ℂ) + 1) :=
      finCongr (congrArg (· + 1) hfin.symm)
    let g : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) →
        OrdinaryCohomologyRing (ComplexPoint PT) ℂ :=
      fun j => ordinaryCohomologyPullback ℂ (Point.continuousMap πOver)
          (algebraicBundleChernClass Y r E ℂ j) *
        c1LOrd ^ (Module.finrank ℂ (Fin r → ℂ) - j.val)
    have key0' : ∑ j, g j = 0 := key0
    rw [← Equiv.sum_comp e g] at key0'
    have hstep : ∀ i : Fin (r + 1), g (e i) =
        ordinaryCohomologyPullback ℂ (Point.continuousMap πOver)
            (algebraicBundleChernClass Y r E ℂ (i.cast (congrArg (· + 1) hfin.symm))) *
          c1LOrd ^ (r - i.val) := by
      intro i
      simp only [g, e, finCongr_apply, Fin.val_cast, hfin]
    rw [Finset.sum_congr rfl (fun i _ => hstep i)] at key0'
    exact key0'
  have hterm : ∀ i : Fin (r + 1),
      DirectSum.map (rationalToComplexCohomology TD)
        ((DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) πTop n).hom.toAddMonoidHom)
          (algebraicBundleChernClass Y r E ℚ (i.cast (congrArg (· + 1) hfin.symm)))) *
          pOrd ^ (r - i.val)) =
        ordinaryCohomologyPullback ℂ (Point.continuousMap πOver)
            (algebraicBundleChernClass Y r E ℂ (i.cast (congrArg (· + 1) hfin.symm))) *
          c1LOrd ^ (r - i.val) := by
    intro i
    rw [rationalToComplexMap_mul (ComplexPoint PT), hmapπStar, hmapγ, hMapPow]
  have hmain : DirectSum.map (rationalToComplexCohomology TD)
      (∑ i : Fin (r + 1),
        (DirectSum.map (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) πTop n).hom.toAddMonoidHom)
          (algebraicBundleChernClass Y r E ℚ (i.cast (congrArg (· + 1) hfin.symm)))) *
          pOrd ^ (r - i.val)) = 0 := by
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hterm i)]
    exact hkey0
  have hinj : Function.Injective (DirectSum.map (rationalToComplexCohomology TD)) :=
    (DirectSum.map_injective (fun n => rationalToComplexCohomology TD n)).mpr
      (fun n => HodgeAtoms.Stack.rationalToComplexCohomology_injective' TD n)
  exact hinj (hmain.trans (map_zero _).symm)

/-- Parameterized form of `projectiveBundle_rationalChernRelation`, taking the total
hyperplane class, the pullback map and the Chern classes as explicit arguments so that
downstream files do not have to unfold the projective-bundle construction while applying it. -/
theorem projectiveBundle_rationalChernRelation_apply
    (Y : Over (Spec (CommRingCat.of ℂ)))
    {r : ℕ} (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (hrank : ∀ x : Y.left, ∃ U : Y.left.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.obj ≅
        SheafOfModules.free (ULift.{0} (Fin r))))
    (dP : ℕ)
    [SmoothOfRelativeDimension dP
      (Over.mk ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫
        Y.hom)).hom]
    [T2Space (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    [SecondCountableTopology (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    [CompactSpace (ComplexPoint (Over.mk
      ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))]
    (pOrd : OrdinaryCohomologyRing
      (ComplexPoint (Over.mk
        ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom))) ℚ)
    (πStar : OrdinaryCohomologyRing (ComplexPoint Y) ℚ →+
      OrdinaryCohomologyRing
        (ComplexPoint (Over.mk
          ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom))) ℚ)
    (γ : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Y) ℚ)
    (hpOrd : pOrd = DirectSum.of (fun n =>
        (↑((TopCat.of (ComplexPoint (Over.mk
          ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n : Type))) 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint (Over.mk
        ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (Over.mk
          ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)))) 2).hom
          (algebraicLineBundleFirstChernClass (Over.mk
            ((projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom ≫ Y.hom)) dP
            (projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).2))))
    (hπStar : πStar = DirectSum.map (fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap (Over.homMk
          (projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom rfl))) n).hom.toAddMonoidHom))
    (hγ : ∀ i : Fin (r + 1),
      γ i = algebraicBundleChernClass Y r E ℚ
        (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) :
    ∑ i : Fin (r + 1), πStar (γ i) * pOrd ^ (r - i.val) = 0 := by
  classical
  have hbase := @projectiveBundle_rationalChernRelation Y r hr E hrank dP
    inferInstance inferInstance inferInstance inferInstance
  calc
    ∑ i : Fin (r + 1), πStar (γ i) * pOrd ^ (r - i.val) =
        ∑ i : Fin (r + 1),
          (DirectSum.map (fun n =>
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom (Point.continuousMap (Over.homMk
                (projectiveBundleOfLines Y.left E.obj.obj E.obj.property r hr hrank).1.hom rfl))) n).hom.toAddMonoidHom))
            (algebraicBundleChernClass Y r E ℚ
              (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) *
          pOrd ^ (r - i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hγ i, hπStar]
    _ = 0 := by
      rw [hpOrd]
      exact hbase

end HodgeAtoms
