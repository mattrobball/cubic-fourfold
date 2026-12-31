module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.linear_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.form_nondegenerate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.hodge_splitting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.cycle_class_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.divisor_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_hodge_riemann
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.low_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- The cohomological pairing on integral one-cycles descends to numerical classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing"]
theorem numericalPairing
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let C := T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let degree := oneCyclePairing X.hom
    let K := ⨅ L, (degree L).ker
    let mk := QuotientAddGroup.mk' K
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let c₁Q := fun L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left =>
      (show T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
        @rationalAlgebraicLineBundleFirstChernClass X
          (AlgebraicGeometry.SmoothOfRelativeDimension.smooth N X.hom) inferInstance inferInstance
          (⟨by
            have h_eq : Limits.terminal.from X.left =
                X.hom ≫ Limits.terminal.from (Spec (.of ℂ)) :=
              Subsingleton.elim _ _
            rw [h_eq]
            infer_instance⟩ : Scheme.IsSeparated X.left) L)
    let c₁ := fun L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left =>
      rationalToComplexCohomology T 2 (c₁Q L)
    let _ : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    let rationalHomology := fun β : Singular.IntegralSingularHomology 2 T =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
        (IntegralKronecker.homologyComparison T 2 β)
    (∀ Z : oneCycleGroup X.left, (∀ L, degree L Z = 0) →
      ∀ ξ : C, HodgeAtoms.mixedKroneckerPairing ℂ T 2 ξ (cl Z) = 0) ∧
    ∃ p : C →ₗ[ℂ] ((oneCycleGroup X.left ⧸ K) →+ ℂ),
      (∀ (ξ : C) (Z : oneCycleGroup X.left),
        p ξ (mk Z) = mixedKroneckerPairing ℂ T 2 ξ (cl Z)) ∧
      (∀ L (Z : oneCycleGroup X.left), p (c₁ L) (mk Z) = (degree L Z : ℂ)) ∧
      (∀ {n : ℕ} {β : Singular.IntegralSingularHomology 2 T}
          (F : Stack.GenusZeroStableMap X n β (Over.mk (𝟙 (Spec (.of ℂ))))) (ξ : C),
        p ξ ((let G := F.toStableMap.obj.of.obj
              letI : TauCeti.AlgebraicGeometry.PrestableFamily G.curve.toBase :=
                G.curve.prestableFamily
              letI : AlgebraicGeometry.IsNoetherian G.curve.total :=
                { toIsLocallyNoetherian :=
                    @LocallyOfFiniteType.isLocallyNoetherian _ _ G.curve.toBase
                      inferInstance
                      (inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ))))
                  toCompactSpace :=
                    @QuasiCompact.compactSpace_of_compactSpace _ _ G.curve.toBase
                      inferInstance
                      (inferInstanceAs (CompactSpace (Spec (.of ℂ)))) }
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
                X.hom
                (G.map ≫ CategoryTheory.Limits.pullback.fst X.hom (𝟙 (Spec (.of ℂ)))))) =
          mixedKroneckerPairing ℂ T 2 ξ (rationalHomology β)) := by
  intro T C degree K mk chow rationalize cl c₁Q c₁ rationalHomology
  let _ : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  haveI : AlgebraicGeometry.Smooth X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth N X.hom
  have hSep : Scheme.IsSeparated X.left := ⟨by
    have h_eq : Limits.terminal.from X.left =
        X.hom ≫ Limits.terminal.from (Spec (.of ℂ)) :=
      Subsingleton.elim _ _
    rw [h_eq]
    infer_instance⟩
  have h_c1_eq : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left,
      c₁Q L = (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (algebraicLineBundleFirstChernClass X N L)) :=
    fun L => rationalFirstChern_eq_of_constantDimension X N hSep L
  have rationalChowVanishing
      (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 1))
      (ha : ∀ L, mixedKroneckerPairing ℚ T 2 (c₁Q L) (projectiveCycleClass X 1 a) = 0) :
      ∀ ξ : C, mixedKroneckerPairing ℂ T 2 ξ (projectiveCycleClass X 1 a) = 0 := by
    -- Lieberman's argument: hard Lefschetz, Lefschetz (1,1), and Hodge–Riemann.
    have : IsGrothendieckProjective (X.left ↘ Spec (.of ℂ)) :=
      projectiveToGrothendieckProjective X.hom
    obtain ⟨A, hA⟩ := projectiveHasAmpleInvertibleSheaf ℂ X.left
    obtain ⟨hι, hspan, hfin, hkron, hform⟩ := liebermanRationalStructure X N
    let c : Singular.Homology ℚ T 2 := projectiveCycleClass X 1 a
    let ι := rationalToComplexCohomology T 2
    let φ : C →ₗ[ℂ] ℂ :=
      { toFun := fun ξ => mixedKroneckerPairing ℂ T 2 ξ c
        map_add' := fun x y => by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun z x => by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    let φQ : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 →ₗ[ℚ] ℚ :=
      { toFun := fun x => mixedKroneckerPairing ℚ T 2 x c
        map_add' := fun x y => by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun z x => by
          simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    have hφ : ∀ x, φ (ι x) = (φQ x : ℂ) := fun x => hkron x c
    suffices hφ0 : φ = 0 from fun ξ => LinearMap.congr_fun hφ0 ξ
    rcases Nat.lt_or_ge N 2 with hN | hN
    · ext ξ
      obtain ⟨z, rfl⟩ := liebermanLowDimension X N (by omega) A hA ξ
      change φ (z • ι ((integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (algebraicLineBundleFirstChernClass X N A)))) = 0
      rw [← h_c1_eq A]
      rw [map_smul]
      refine (congrArg (fun t => z • t) (hφ (c₁Q A))).trans ?_
      change z • ((mixedKroneckerPairing ℚ T 2 (c₁Q A) c : ℚ) : ℂ) = 0
      rw [ha A, Rat.cast_zero, smul_zero]
    · have := hfin
      obtain ⟨hsup, horth₁, horth₂⟩ := liebermanHodgeSplitting X N hN A hA
      have hhInt : φQ ((integralCoefficientMap T 2).hom
          ((cochainModelComparison ℤ T 2).hom
            (algebraicLineBundleFirstChernClass X N A))) = 0 := by
        rw [← h_c1_eq A]
        exact ha A
      refine liebermanLinearAlgebra ι hι hspan _ _ (hform hN
        ((integralCoefficientMap T 2).hom
          ((cochainModelComparison ℤ T 2).hom
            (algebraicLineBundleFirstChernClass X N A))))
        (liebermanFormNondegenerate X N hN A hA) φQ φ hφ _ _ hsup horth₁ horth₂
        (fun p hp => liebermanCycleClassType X N p hp a)
        ((integralCoefficientMap T 2).hom
          ((cochainModelComparison ℤ T 2).hom
            (algebraicLineBundleFirstChernClass X N A))) hhInt
        ?_ (liebermanRationalHodgeRiemann X N hN A hA)
      intro x hx
      obtain ⟨m, hm, L, hL⟩ := liebermanDivisorLift X N x hx
      have h := congrArg φQ hL
      rw [map_smul] at h
      rw [← h_c1_eq L] at h
      change (m : ℚ) • φQ x = mixedKroneckerPairing ℚ T 2 (c₁Q L) c at h
      rw [ha L, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_left (by exact_mod_cast hm.ne')
  have degree_rational (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
      (Z : oneCycleGroup X.left) :
      mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl Z) = (degree L Z : ℚ) := by
    rw [h_c1_eq L]
    exact numericalPairingDegreeRational X N L Z
  have vanishing (Z : oneCycleGroup X.left) (hZ : ∀ L, degree L Z = 0) :
      ∀ ξ : C, mixedKroneckerPairing ℂ T 2 ξ (cl Z) = 0 := by
    apply rationalChowVanishing (rationalize (chow Z))
    intro L
    rw [show projectiveCycleClass X 1 (rationalize (chow Z)) = cl Z from rfl,
      degree_rational, hZ L, Int.cast_zero]
  let evaluate (ξ : C) : oneCycleGroup X.left →+ ℂ :=
    (mixedKroneckerPairing ℂ T 2 ξ).toAddMonoidHom.comp cl
  have killsKernel (ξ : C) : K ≤ (evaluate ξ).ker := by
    intro Z hZ
    apply AddMonoidHom.mem_ker.mpr
    exact vanishing Z (fun L => AddMonoidHom.mem_ker.mp (AddSubgroup.mem_iInf.mp hZ L)) ξ
  let descend (ξ : C) := QuotientAddGroup.lift K (evaluate ξ) (killsKernel ξ)
  have descends (ξ : C) (Z : oneCycleGroup X.left) :
      descend ξ (mk Z) = mixedKroneckerPairing ℂ T 2 ξ (cl Z) := rfl
  let p : C →ₗ[ℂ] ((oneCycleGroup X.left ⧸ K) →+ ℂ) :=
    { toFun := descend
      map_add' := by
        intro ξ η
        apply AddMonoidHom.ext
        intro d
        obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective K d
        change descend (ξ + η) (mk Z) = descend ξ (mk Z) + descend η (mk Z)
        simp only [descends, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c ξ
        apply AddMonoidHom.ext
        intro d
        obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective K d
        change descend (c • ξ) (mk Z) = c • descend ξ (mk Z)
        simp only [descends, map_smul, LinearMap.smul_apply] }
  refine ⟨vanishing, p, descends, ?_, ?_⟩
  · intro L Z
    rw [show p (c₁ L) (mk Z) = mixedKroneckerPairing ℂ T 2 (c₁ L) (cl Z) from descends _ _]
    obtain ⟨_, _, _, hkron, _⟩ := liebermanRationalStructure X N
    have hkron' : ∀ x (c : Singular.Homology ℚ T 2),
        mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 x) c =
          (mixedKroneckerPairing ℚ T 2 x c : ℂ) := fun x c => hkron x c
    have h : mixedKroneckerPairing ℂ T 2 (c₁ L) (cl Z) =
        (mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl Z) : ℂ) := hkron' (c₁Q L) (cl Z)
    rw [h, degree_rational]
    push_cast
    simp
  · intro n β F ξ
    change descend ξ (mk (markedMapPointImageCycle X.hom F.toStableMap.obj)) = _
    rw [descends]
    apply congrArg (mixedKroneckerPairing ℂ T 2 ξ)
    exact numericalPairingStableMapCycleClass X N F

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
