module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate_public.complexChartCoordinate
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Data.Finsupp.Interval
import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Let `X = V(F)` be a smooth cubic fourfold with inclusion `ι` into `P^5`. Any holomorphic line
bundle core on `X(C)` with base sets `X(C) ∩ {x_j ≠ 0}` and transition functions `x_j / x_k` has
the integral first Chern class of the algebraic line bundle `ι^* O(1)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.serre_core_chern_class"]
theorem serreCore_integralFirstChernClass
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    [IsProjective («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom] :
    letI := cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    haveI : SecondCountableTopology (ComplexPoint X) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
    let i := cubicHypersurfaceInclusion F hF hhom
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let U : Fin 6 → X.left.Opens := fun j => i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let g : Fin 6 → ∀ k : Fin 6, Γ(X.left, U k) := fun j k =>
      i.app _ (Proj.awayToSection 𝒜 (MvPolynomial.X k) (complexChartCoordinate k j))
    ∀ (ι : X ⟶ (standardProjectiveO1 5).1), ι.left = i →
    ∀ (L : VectorBundleCore ℂ (ComplexPoint X) ℂ (Fin 6))
      (hL : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω),
      (∀ j, L.baseSet j = (Point.overOpen (U j) : Set (ComplexPoint X))) →
      (∀ (j k : Fin 6) (z : ComplexPoint X), z ∈ Point.overOpen (U j) →
        z ∈ Point.overOpen (U k) →
        L.coordChange j k z = Point.evaluate (U k) (g j k) z • ContinuousLinearMap.id ℂ ℂ) →
      letI := hL
      integralFirstChernClass 4 (ComplexPoint X) L.Fiber =
        algebraicLineBundleFirstChernClass X 4
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj
            (standardProjectiveO1 5).2) := by
  let : SmoothOfRelativeDimension 4
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  dsimp only
  intro ι hι L hL hbase hcoord
  have : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
  let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  have : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint X)
  let P5 := (standardProjectiveO1 5).1
  let O1 := (standardProjectiveO1 5).2
  let M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ι.left).obj O1
  let LA := generalAnalyticLineBundle X M
  let LB := generalAnalyticLineBundle P5 O1
  have : LA.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X M).1 4
  have : ContMDiffVectorBundle ω ℂ
      ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber)
      𝓘(ℂ, Fin 4 → ℂ) :=
    (algebraicLineBundleCore_isHolomorphic P5 O1).2 X ι 4
  -- Step 1: algebraicLineBundleFirstChernClass X 4 M = integralFirstChernClass 4 (ComplexPoint X) LA.Fiber
  have h_alg : algebraicLineBundleFirstChernClass X 4 M =
      integralFirstChernClass 4 (ComplexPoint X) LA.Fiber := rfl
  -- Step 2: LA.Fiber ≃ (Point.continuousMap ι) *ᵖ LB.Fiber via analytic_pullback_bundle_iso
  have h_pull : integralFirstChernClass 4 (ComplexPoint X) LA.Fiber =
      integralFirstChernClass 4 (ComplexPoint X)
        ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber) := by
    obtain ⟨e_fib, Φ, -, hΦsymm, -, hhol⟩ := analytic_pullback_bundle_iso X P5 ι O1
    have hcont : ContMDiff ((𝓘(ℂ, Fin 4 → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin 4 → ℂ)).prod 𝓘(ℂ)) ω
        (fun q : Bundle.TotalSpace ℂ
            ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber) =>
          (⟨q.proj, (e_fib q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ LA.Fiber)) := by
      have heq : (fun q => (⟨q.proj, (e_fib q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ LA.Fiber)) =
          Φ.symm := funext (fun q => (hΦsymm q).symm)
      rw [heq]
      exact (hhol 4).2
    exact integralFirstChernClass_of_bundleEquiv 4 (ComplexPoint X) LA.Fiber _ e_fib hcont
  -- Step 3: Pullback core Z of LB along ι, and compare (Point.continuousMap ι) *ᵖ LB.Fiber with Z.Fiber
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O1.obj
  let coord {U₀ V₀ : P5.left.Opens}
      (e : SheafOfModules.free (R := P5.left.ringCatSheaf.over U₀) PUnit ≅ O1.obj.over U₀)
      (e' : SheafOfModules.free (R := P5.left.ringCatSheaf.over V₀) PUnit ≅ O1.obj.over V₀) :
      Γ(P5.left, U₀ ⊓ V₀) :=
    Scheme.Modules.trivializationCoordinate O1.obj e' (TopologicalSpace.Opens.infLERight U₀ V₀)
      (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft U₀ V₀).op (Scheme.Modules.trivializationGenerator O1.obj e))
  let Z : VectorBundleCore ℂ (ComplexPoint X) ℂ t.I :=
    { baseSet := fun a => (Point.map ι) ⁻¹' LB.baseSet a
      isOpen_baseSet := fun a => (LB.isOpen_baseSet a).preimage (Point.continuous_map ι)
      indexAt := fun x => LB.indexAt (Point.map ι x)
      mem_baseSet_at := fun x => LB.mem_baseSet_at _
      coordChange := fun a b x => LB.coordChange a b (Point.map ι x)
      coordChange_self := fun a x hx v => LB.coordChange_self a _ hx v
      continuousOn_coordChange := fun a b =>
        (LB.continuousOn_coordChange a b).comp (Point.continuous_map ι).continuousOn (fun _ hx => hx)
      coordChange_comp := fun a b c x hx v => LB.coordChange_comp a b c _ hx v }
  have hZhol : Z.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := by
    refine generalAnalyticLineBundle_holomorphic_gluing X 4 t.I
      (fun a => ι.left ⁻¹ᵁ t.X a)
      (fun a b => ι.left.app (t.X a ⊓ t.X b) (coord (t.iso a) (t.iso b))) Z ?_ ?_
    · intro a
      ext z
      change Point.map ι z ∈ LB.baseSet a ↔ z ∈ Point.overOpen (ι.left ⁻¹ᵁ t.X a)
      simp only [LB, generalAnalyticLineBundle_eq]
      exact Point.mem_overOpen_map_iff ι z (t.X a)
    · intro a b z
      change LB.coordChange a b (Point.map ι z) = _
      rw [generalAnalyticLineBundle_coordChange_eq P5 O1 a b (Point.map ι z)]
      congr 1
      exact Point.evaluate_map ι (t.X a ⊓ t.X b) (coord (t.iso a) (t.iso b)) z
  have : Z.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hZhol
  have h_res : integralFirstChernClass 4 (ComplexPoint X)
        ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber) =
      integralFirstChernClass 4 (ComplexPoint X) Z.Fiber := by
    obtain ⟨e_res, he_res, _⟩ :=
      generalAnalyticLineBundle_restriction_identification X P5 ι 4 t.I LB Z
        (fun _ => rfl) (fun _ _ _ => rfl)
    have he_eq : ∀ p : Bundle.TotalSpace ℂ
        ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber),
        e_res p = (⟨p.proj, p.snd⟩ : Bundle.TotalSpace ℂ Z.Fiber) := by
      intro p
      let a := LB.indexAt (Point.map ι p.proj)
      have hp : Point.map ι p.proj ∈ LB.baseSet a := LB.mem_baseSet_at (Point.map ι p.proj)
      have h := he_res a p hp
      rw [Z.localTriv_apply, Bundle.Trivialization.pullback_apply] at h
      have h1 : (e_res p).proj = p.proj := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hlift : Bundle.Pullback.lift (Point.continuousMap ι) p = ⟨Point.map ι p.proj, p.snd⟩ := rfl
      rw [hlift, LB.localTriv_apply] at h2
      have h2r : LB.coordChange (LB.indexAt (Point.map ι p.proj)) a (Point.map ι p.proj) p.snd =
          p.snd := LB.coordChange_self a (Point.map ι p.proj) hp p.snd
      rw [h2r] at h2
      have hidx : Z.indexAt (e_res p).proj = a := by rw [h1]
      have h2l : Z.coordChange (Z.indexAt (e_res p).proj) a (e_res p).proj (e_res p).snd =
          (e_res p).snd := by
        rw [hidx]
        exact Z.coordChange_self a (e_res p).proj (h1.symm ▸ hp) (e_res p).snd
      exact Bundle.TotalSpace.ext h1 (heq_of_eq (h2l.symm.trans h2))
    have hsymm_eq : (fun q : Bundle.TotalSpace ℂ Z.Fiber =>
        (⟨q.proj, q.snd⟩ : Bundle.TotalSpace ℂ
          ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber))) =
        e_res.symm := by
      funext q
      apply e_res.injective
      change e_res ⟨q.proj, q.snd⟩ = e_res (e_res.symm q)
      rw [e_res.apply_symm_apply, he_eq]
    refine integralFirstChernClass_of_bundleEquiv 4 (ComplexPoint X) _ Z.Fiber
      (fun _ => ContinuousLinearEquiv.refl ℂ ℂ) ?_
    change ContMDiff _ _ _ (fun q : Bundle.TotalSpace ℂ Z.Fiber =>
        (⟨q.proj, q.snd⟩ : Bundle.TotalSpace ℂ
          ((Point.continuousMap ι : ComplexPoint X → ComplexPoint P5) *ᵖ LB.Fiber)))
    rw [hsymm_eq]
    exact e_res.contMDiff_invFun
  -- Step 4: Compare Z.Fiber with L.Fiber via CoordinateHom.toDiffeomorph
  have h_triv : integralFirstChernClass 4 (ComplexPoint X) Z.Fiber =
      integralFirstChernClass 4 (ComplexPoint X) L.Fiber := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    have hx : ∀ j : Fin 6, MvPolynomial.X (R := ℂ) (σ := Fin 6) j ∈ 𝒜 1 :=
      fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X ℂ j)
    let U5 : Fin 6 → P5.left.Opens := fun j => Proj.basicOpen 𝒜 (MvPolynomial.X j)
    let s5 (j : Fin 6) : Γ(O1.obj, U5 j) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X j) (hx j) (U5 j) le_rfl
    have hbaseZ : ∀ a, Z.baseSet a = (Point.map ι) ⁻¹' Point.overOpen (t.X a) := fun _ => by
      simp only [Z, LB, generalAnalyticLineBundle_eq]; rfl
    have hbaseL : ∀ j : Fin 6, L.baseSet j = (Point.map ι) ⁻¹' Point.overOpen (U5 j) := by
      intro j
      rw [hbase j]
      ext z
      change z ∈ Point.overOpen (cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ U5 j) ↔
        Point.map ι z ∈ Point.overOpen (U5 j)
      rw [← hι]
      exact (Point.mem_overOpen_map_iff ι z (U5 j)).symm
    -- Algebraic frame change coefficients between `t.iso a` and `s5 j` on `t.X a ⊓ U5 j`.
    let c_alg (a : t.I) (j : Fin 6) : Γ(P5.left, t.X a ⊓ U5 j) :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X j) (hx j)
        (t.X a ⊓ U5 j) inf_le_right).symm
        (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
          (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)))
    let d_alg (a : t.I) (j : Fin 6) : Γ(P5.left, t.X a ⊓ U5 j) :=
      Scheme.Modules.trivializationCoordinate O1.obj (t.iso a) (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j))
        (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (U5 j)).op (s5 j))
    have hres_gen (j : Fin 6) {V : P5.left.Opens} (iV : V ⟶ U5 j) :
        O1.obj.presheaf.map iV.op (s5 j) =
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X j) (hx j) V iV.le := by
      apply Subtype.ext
      funext x
      have := x.val.isPrime
      change (s5 j).val ⟨x.1, iV.le x.2⟩ = _
      dsimp only [s5]
      erw [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
    have hc_alg (a : t.I) (j : Fin 6) :
        O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
          (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) =
        c_alg a j • O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (U5 j)).op (s5 j) := by
      have h := (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X j) (hx j)
        (t.X a ⊓ U5 j) inf_le_right).apply_symm_apply
        (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
          (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)))
      rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at h
      erw [← hres_gen j (TopologicalSpace.Opens.infLERight (t.X a) (U5 j))] at h
      exact h.symm
    have hd_alg (a : t.I) (j : Fin 6) :
        O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (U5 j)).op (s5 j) =
        d_alg a j • O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
          (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator O1.obj (t.iso a)
        (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)) (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (U5 j)).op (s5 j))
    have hcd (a : t.I) (j : Fin 6) : c_alg a j * d_alg a j = 1 := by
      have h1 : O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) =
          (c_alg a j * d_alg a j) • O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) := by
        nth_rw 1 [hc_alg a j, hd_alg a j, smul_smul]
      have h2 := congrArg
        (Scheme.Modules.trivializationCoordinate O1.obj (t.iso a) (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j))) h1
      simp only [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one] at h2
      exact h2.symm
    -- Transition relation between the standard chart generators `s5 j` and `s5 j'`.
    let g_alg (j j' : Fin 6) : Γ(P5.left, U5 j ⊓ U5 j') :=
      P5.left.presheaf.map (TopologicalSpace.Opens.infLERight (U5 j) (U5 j')).op
        (Proj.awayToSection 𝒜 (MvPolynomial.X j') (complexChartCoordinate j' j))
    have hs_trans (j j' : Fin 6) :
        O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (U5 j) (U5 j')).op (s5 j) =
        g_alg j j' • O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (U5 j) (U5 j')).op (s5 j') := by
      apply Subtype.ext
      funext x
      have := x.val.isPrime
      change (s5 j).val ⟨x.1, x.2.1⟩ =
        ((Proj.awayToSection 𝒜 (MvPolynomial.X j') (complexChartCoordinate j' j)).val
          ⟨x.1, x.2.2⟩).val * (s5 j').val ⟨x.1, x.2.2⟩
      rw [complexChartCoordinate_eq_mk]
      erw [Proj.val_awayToSection_mk_apply]
      dsimp only [s5]
      erw [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
      rw [Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      dsimp only [Submonoid.coe_mul]
      rw [show (1 : ℤ).toNat = 1 from rfl, show (-1 : ℤ).toNat = 0 from rfl]
      ring
    -- Evaluated frame-change scalar on `X(ℂ)`.
    let coeff (a : t.I) (j : Fin 6) (z : ComplexPoint X) : ℂ :=
      Point.evaluate (t.X a ⊓ U5 j) (c_alg a j) (Point.map ι z)
    have hne : ∀ (a : t.I) (j : Fin 6) (z : ComplexPoint X),
        z ∈ Z.baseSet a → z ∈ L.baseSet j → coeff a j z ≠ 0 := by
      intro a j z ha hj
      have hz1 : Point.map ι z ∈ Point.overOpen (t.X a) := by
        simpa only [hbaseZ a, Set.mem_preimage] using ha
      have hz2 : Point.map ι z ∈ Point.overOpen (U5 j) := by
        simpa only [hbaseL j, Set.mem_preimage] using hj
      have hz : Point.map ι z ∈ Point.overOpen (t.X a ⊓ U5 j) := ⟨hz1, hz2⟩
      have hmul : coeff a j z * Point.evaluate (t.X a ⊓ U5 j) (d_alg a j) (Point.map ι z) = 1 := by
        dsimp only [coeff]
        rw [← Point.evaluationHom_apply (t.X a ⊓ U5 j) ⟨Point.map ι z, hz⟩ (c_alg a j),
          ← Point.evaluationHom_apply (t.X a ⊓ U5 j) ⟨Point.map ι z, hz⟩ (d_alg a j),
          ← map_mul, hcd a j, map_one]
      exact left_ne_zero_of_mul_eq_one hmul
    have hsmulOn : ∀ (a : t.I) (j : Fin 6),
        ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun z => coeff a j z • ContinuousLinearMap.id ℂ ℂ)
          (Z.baseSet a ∩ L.baseSet j) := by
      intro a j
      let aMap : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
        TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
      let evMor := exists_pointwiseEvaluationSheafMorphism X 4
      have hφ := Classical.choose_spec evMor
      let W : X.left.Opens := ι.left ⁻¹ᵁ (t.X a ⊓ U5 j)
      let V : TopologicalSpace.Opens (ComplexPoint X) := (TopologicalSpace.Opens.map aMap).obj W
      have hset : Z.baseSet a ∩ L.baseSet j = (V : Set (ComplexPoint X)) := by
        rw [hbaseZ a, hbaseL j]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Point.overOpen, Set.mem_ofPred_eq,
          SetLike.mem_coe]
        rfl
      rw [hset]
      let raw : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (ComplexPoint X)).obj.obj
          (Opposite.op V) :=
        ConcreteCategory.hom ((Classical.choose evMor).hom.app (Opposite.op W))
          (ι.left.app (t.X a ⊓ U5 j) (c_alg a j))
      have hsec : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω (fun z : V => coeff a j z.1) := by
        have hmd : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ) ω
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin 4 → ℂ) (ComplexPoint X)
              (Opposite.op V) raw) :=
          TauCeti.holomorphicStructureSheaf.contMDiff raw
        refine hmd.congr ?_
        intro z
        exact (Point.evaluate_map ι (t.X a ⊓ U5 j) (c_alg a j) z.1).trans
          (hφ W (ι.left.app (t.X a ⊓ U5 j) (c_alg a j)) z.1 z.2).symm
      have hsmul : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun z : V => coeff a j z.1 • ContinuousLinearMap.id ℂ ℂ) :=
        hsec.smul (contMDiff_const (c := ContinuousLinearMap.id ℂ ℂ))
      intro z hz
      apply ContMDiffAt.contMDiffWithinAt
      rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)]
      exact hsmul ⟨z, hz⟩
    have hcompat : ∀ (a a' : t.I) (j j' : Fin 6) (z : ComplexPoint X),
        z ∈ Z.baseSet a → z ∈ Z.baseSet a' → z ∈ L.baseSet j → z ∈ L.baseSet j' → ∀ v : ℂ,
          L.coordChange j j' z ((coeff a j z • ContinuousLinearMap.id ℂ ℂ) v) =
            (coeff a' j' z • ContinuousLinearMap.id ℂ ℂ) (Z.coordChange a a' z v) := by
      intro a a' j j' z ha ha' hj hj' v
      have hza : Point.map ι z ∈ Point.overOpen (t.X a) := by
        simpa only [hbaseZ a, Set.mem_preimage] using ha
      have hza' : Point.map ι z ∈ Point.overOpen (t.X a') := by
        simpa only [hbaseZ a', Set.mem_preimage] using ha'
      have hzj : Point.map ι z ∈ Point.overOpen (U5 j) := by
        simpa only [hbaseL j, Set.mem_preimage] using hj
      have hzj' : Point.map ι z ∈ Point.overOpen (U5 j') := by
        simpa only [hbaseL j', Set.mem_preimage] using hj'
      let W : P5.left.Opens := (t.X a ⊓ t.X a') ⊓ (U5 j ⊓ U5 j')
      have hzW : Point.map ι z ∈ Point.overOpen W := ⟨⟨hza, hza'⟩, ⟨hzj, hzj'⟩⟩
      let hWaa' : W ⟶ t.X a ⊓ t.X a' := TopologicalSpace.Opens.infLELeft _ _
      let hWjj' : W ⟶ U5 j ⊓ U5 j' := TopologicalSpace.Opens.infLERight _ _
      let hWa : W ⟶ t.X a := hWaa' ≫ TopologicalSpace.Opens.infLELeft _ _
      let hWa' : W ⟶ t.X a' := hWaa' ≫ TopologicalSpace.Opens.infLERight _ _
      let hWj : W ⟶ U5 j := hWjj' ≫ TopologicalSpace.Opens.infLELeft _ _
      let hWj' : W ⟶ U5 j' := hWjj' ≫ TopologicalSpace.Opens.infLERight _ _
      let hWaj : W ⟶ t.X a ⊓ U5 j := homOfLE (le_inf hWa.le hWj.le)
      let hWa'j' : W ⟶ t.X a' ⊓ U5 j' := homOfLE (le_inf hWa'.le hWj'.le)
      -- Restriction of `O1.obj` sections is semilinear over `P5.left.presheaf.map`.
      have hmap_smul : ∀ {V₁ V₂ : P5.left.Opens} (f : V₁ ⟶ V₂) (r : Γ(P5.left, V₂))
          (s : Γ(O1.obj, V₂)),
          O1.obj.presheaf.map f.op (r • s) =
            P5.left.presheaf.map f.op r • O1.obj.presheaf.map f.op s := by
        intro V₁ V₂ f r s
        apply Subtype.ext
        funext x
        rfl
      -- Compute `gen_a|_W` two ways in terms of `s5 j'|_W`.
      have hLHS : O1.obj.presheaf.map hWa.op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) =
          (P5.left.presheaf.map hWaj.op (c_alg a j) * P5.left.presheaf.map hWjj'.op (g_alg j j')) •
            O1.obj.presheaf.map hWj'.op (s5 j') := by
        have h1 := congrArg (O1.obj.presheaf.map hWaj.op) (hc_alg a j)
        rw [hmap_smul] at h1
        have h2 := congrArg (O1.obj.presheaf.map hWjj'.op) (hs_trans j j')
        rw [hmap_smul] at h2
        have heq1 : O1.obj.presheaf.map hWaj.op (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (U5 j)).op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a))) =
            O1.obj.presheaf.map hWa.op (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) := by
          rw [← Functor.map_comp_apply]; rfl
        have heq2 : O1.obj.presheaf.map hWaj.op (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (U5 j)).op
            (s5 j)) =
            O1.obj.presheaf.map hWjj'.op (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (U5 j) (U5 j')).op (s5 j)) := by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
        have heq3 : O1.obj.presheaf.map hWjj'.op (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (U5 j) (U5 j')).op
            (s5 j')) = O1.obj.presheaf.map hWj'.op (s5 j') := by
          rw [← Functor.map_comp_apply]; rfl
        rw [heq1, heq2, h2, heq3, smul_smul] at h1
        exact h1
      have hRHS : O1.obj.presheaf.map hWa.op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) =
          (P5.left.presheaf.map hWaa'.op (coord (t.iso a) (t.iso a')) *
            P5.left.presheaf.map hWa'j'.op (c_alg a' j')) •
            O1.obj.presheaf.map hWj'.op (s5 j') := by
        have hcoord_eq := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          O1.obj (t.iso a') (TopologicalSpace.Opens.infLERight (t.X a) (t.X a'))
          (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (t.X a')).op
            (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)))
        have h1 := congrArg (O1.obj.presheaf.map hWaa'.op) hcoord_eq
        rw [hmap_smul] at h1
        have h2 := congrArg (O1.obj.presheaf.map hWa'j'.op) (hc_alg a' j')
        rw [hmap_smul] at h2
        have heq1 : O1.obj.presheaf.map hWaa'.op
            (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a) (t.X a')).op
              (Scheme.Modules.trivializationGenerator O1.obj (t.iso a))) =
            O1.obj.presheaf.map hWa.op (Scheme.Modules.trivializationGenerator O1.obj (t.iso a)) := by
          rw [← Functor.map_comp_apply]; rfl
        have heq2 : O1.obj.presheaf.map hWaa'.op
            (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a) (t.X a')).op
              (Scheme.Modules.trivializationGenerator O1.obj (t.iso a'))) =
            O1.obj.presheaf.map hWa'j'.op (O1.obj.presheaf.map (TopologicalSpace.Opens.infLELeft (t.X a') (U5 j')).op
              (Scheme.Modules.trivializationGenerator O1.obj (t.iso a'))) := by
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
        have heq3 : O1.obj.presheaf.map hWa'j'.op
            (O1.obj.presheaf.map (TopologicalSpace.Opens.infLERight (t.X a') (U5 j')).op (s5 j')) =
            O1.obj.presheaf.map hWj'.op (s5 j') := by
          rw [← Functor.map_comp_apply]; rfl
        rw [heq1, heq2, h2, heq3, smul_smul] at h1
        exact h1
      have hring :
          P5.left.presheaf.map hWaj.op (c_alg a j) * P5.left.presheaf.map hWjj'.op (g_alg j j') =
          P5.left.presheaf.map hWaa'.op (coord (t.iso a) (t.iso a')) *
            P5.left.presheaf.map hWa'j'.op (c_alg a' j') := by
        apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X j') (hx j')
          W hWj'.le).injective
        erw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
          Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
        rw [← hres_gen j' hWj']
        exact hLHS.symm.trans hRHS
      -- Evaluate `hring` at `Point.map ι z`.
      have heval_ring :
          coeff a j z * Point.evaluate (U5 j ⊓ U5 j') (g_alg j j') (Point.map ι z) =
          Point.evaluate (t.X a ⊓ t.X a') (coord (t.iso a) (t.iso a')) (Point.map ι z) *
            coeff a' j' z := by
        have h1 := congrArg (Point.evaluationHom W ⟨Point.map ι z, hzW⟩) hring
        rw [map_mul, map_mul,
          Point.evaluationHom_apply, Point.evaluationHom_apply,
          Point.evaluationHom_apply, Point.evaluationHom_apply] at h1
        erw [← Point.evaluate_res hWaj.le (c_alg a j) (Point.map ι z) hzW,
          ← Point.evaluate_res hWjj'.le (g_alg j j') (Point.map ι z) hzW,
          ← Point.evaluate_res hWaa'.le (coord (t.iso a) (t.iso a')) (Point.map ι z) hzW,
          ← Point.evaluate_res hWa'j'.le (c_alg a' j') (Point.map ι z) hzW] at h1
        exact h1
      -- Identify `L.coordChange j j' z` and `Z.coordChange a a' z`.
      have hL_val : L.coordChange j j' z =
          Point.evaluate (U5 j ⊓ U5 j') (g_alg j j') (Point.map ι z) •
            ContinuousLinearMap.id ℂ ℂ := by
        have hzj_X : z ∈ Point.overOpen (cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ U5 j) := by
          rw [← hι]; exact (Point.mem_overOpen_map_iff ι z (U5 j)).mp hzj
        have hzj'_X : z ∈ Point.overOpen (cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ U5 j') := by
          rw [← hι]; exact (Point.mem_overOpen_map_iff ι z (U5 j')).mp hzj'
        rw [hcoord j j' z hzj_X hzj'_X]
        congr 1
        have hmap_gen : ∀ (f : X.left ⟶ P5.left), ι.left = f →
            Point.evaluate (f ⁻¹ᵁ U5 j')
              (f.app (U5 j')
                (Proj.awayToSection 𝒜 (MvPolynomial.X j') (complexChartCoordinate j' j))) z =
            Point.evaluate (U5 j')
              (Proj.awayToSection 𝒜 (MvPolynomial.X j') (complexChartCoordinate j' j))
              (Point.map ι z) := by
          intro f hf
          subst hf
          exact (Point.evaluate_map ι (U5 j') _ z).symm
        erw [hmap_gen (cubicHypersurfaceInclusion F hF hhom) hι]
        exact Point.evaluate_res (TopologicalSpace.Opens.infLERight (U5 j) (U5 j')).le _ (Point.map ι z) ⟨hzj, hzj'⟩
      have hZ_val : Z.coordChange a a' z =
          Point.evaluate (t.X a ⊓ t.X a') (coord (t.iso a) (t.iso a')) (Point.map ι z) •
            ContinuousLinearMap.id ℂ ℂ :=
        generalAnalyticLineBundle_coordChange_eq P5 O1 a a' (Point.map ι z)
      rw [hL_val, hZ_val]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      calc Point.evaluate (U5 j ⊓ U5 j') (g_alg j j') (Point.map ι z) * (coeff a j z * v)
          = (coeff a j z * Point.evaluate (U5 j ⊓ U5 j') (g_alg j j') (Point.map ι z)) * v := by ring
        _ = (Point.evaluate (t.X a ⊓ t.X a') (coord (t.iso a) (t.iso a')) (Point.map ι z) *
              coeff a' j' z) * v := by rw [heval_ring]
        _ = coeff a' j' z *
              (Point.evaluate (t.X a ⊓ t.X a') (coord (t.iso a) (t.iso a')) (Point.map ι z) * v) := by
            ring
    -- Build the holomorphic bundle diffeomorphism `Z.Fiber ≃ L.Fiber` via `CoordinateHom`.
    let opHom : VectorBundleCore.CoordinateHom Z L :=
      { operator := fun a j =>
          ⟨(Z.baseSet a ∩ L.baseSet j).domRestrict
              (fun z => coeff a j z • ContinuousLinearMap.id ℂ ℂ),
            (hsmulOn a j).continuousOn.domRestrict⟩
        compatible := hcompat }
    have ha_diff : ∀ (a : t.I) (j : Fin 6),
        ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
          (fun x => Z.inChartCoordinates L a j x (opHom.fiberMap x))
          (Z.baseSet a ∩ L.baseSet j) := by
      intro a j
      refine (hsmulOn a j).congr ?_
      intro z hz
      rw [← opHom.operator_eq a j ⟨z, hz⟩]
      rfl
    have hbij : ∀ x, Function.Bijective (opHom.fiberMap x) := by
      intro x
      let a := Z.indexAt x
      let j := L.indexAt x
      have hfm : opHom.fiberMap x = coeff a j x • ContinuousLinearMap.id ℂ ℂ := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      rw [hfm]
      have hne' := hne a j x (Z.mem_baseSet_at x) (L.mem_baseSet_at x)
      have hScale : (⇑(coeff a j x • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
          ⇑(LinearEquiv.smulOfNeZero ℂ ℂ (coeff a j x) hne') := by
        funext v
        simp only [smul_apply, ContinuousLinearMap.id_apply,
          LinearEquiv.smulOfNeZero_apply]
      rw [hScale]
      exact (LinearEquiv.smulOfNeZero ℂ ℂ (coeff a j x) hne').bijective
    let e := opHom.toDiffeomorph ha_diff hbij
    let c (x : ComplexPoint X) : ℂ := coeff (Z.indexAt x) (L.indexAt x) x
    have hc_ne : ∀ x : ComplexPoint X, c x ≠ 0 :=
      fun x => hne (Z.indexAt x) (L.indexAt x) x (Z.mem_baseSet_at x) (L.mem_baseSet_at x)
    have he_formula : ∀ p : Bundle.TotalSpace ℂ Z.Fiber,
        e p = (⟨p.proj, c p.proj • p.snd⟩ : Bundle.TotalSpace ℂ L.Fiber) := by
      intro p
      have he1 : e p = opHom.totalSpaceMap p :=
        congrFun (opHom.coe_toDiffeomorph ha_diff hbij) p
      have hproj : (e p).proj = p.proj :=
        (congrArg Bundle.TotalSpace.proj he1).trans (opHom.totalSpaceMap_proj p)
      have htriv : (L.localTriv (L.indexAt p.proj) (e p)).2 =
          c p.proj • (Z.localTriv (Z.indexAt p.proj) p).2 := by
        refine (congrArg (fun q => (L.localTriv (L.indexAt p.proj) q).2) he1).trans ?_
        refine (opHom.localTriv_fiberMap (Z.indexAt p.proj) (L.indexAt p.proj) p
          (Z.mem_baseSet_at p.proj) (L.mem_baseSet_at p.proj)).trans ?_
        rfl
      rw [L.localTriv_apply, Z.localTriv_apply] at htriv
      have h2r : Z.coordChange (Z.indexAt p.proj) (Z.indexAt p.proj) p.proj p.snd = p.snd :=
        Z.coordChange_self (Z.indexAt p.proj) p.proj (Z.mem_baseSet_at p.proj) p.snd
      rw [h2r] at htriv
      have hidx : L.indexAt (e p).proj = L.indexAt p.proj := by rw [hproj]
      have h2l : L.coordChange (L.indexAt (e p).proj) (L.indexAt p.proj) (e p).proj (e p).snd =
          (e p).snd := by
        rw [hidx]
        exact L.coordChange_self (L.indexAt p.proj) (e p).proj
          (hproj.symm ▸ L.mem_baseSet_at p.proj) (e p).snd
      exact Bundle.TotalSpace.ext hproj (heq_of_eq (h2l.symm.trans htriv))
    let e_fib (x : ComplexPoint X) : Z.Fiber x ≃L[ℂ] L.Fiber x :=
      { toFun := fun v => c x • v
        invFun := fun w => (c x)⁻¹ • w
        map_add' := fun v₁ v₂ => smul_add (c x) v₁ v₂
        map_smul' := fun r v => by
          change c x • (r • v) = r • (c x • v)
          exact smul_comm (c x) r v
        left_inv := fun v => by
          change (c x)⁻¹ • (c x • v) = v
          rw [smul_smul, inv_mul_cancel₀ (hc_ne x), one_smul]
        right_inv := fun w => by
          change c x • ((c x)⁻¹ • w) = w
          rw [smul_smul, mul_inv_cancel₀ (hc_ne x), one_smul]
        continuous_toFun := continuous_const_smul (c x)
        continuous_invFun := continuous_const_smul (c x)⁻¹ }
    have hsymm_eq : (fun q : Bundle.TotalSpace ℂ L.Fiber =>
        (⟨q.proj, (e_fib q.proj).symm q.snd⟩ : Bundle.TotalSpace ℂ Z.Fiber)) = e.symm := by
      funext q
      apply e.injective
      change e ⟨q.proj, (e_fib q.proj).symm q.snd⟩ = e (e.symm q)
      rw [e.apply_symm_apply, he_formula]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq ((e_fib q.proj).apply_symm_apply q.snd))
    refine integralFirstChernClass_of_bundleEquiv 4 (ComplexPoint X) Z.Fiber L.Fiber e_fib ?_
    rw [hsymm_eq]
    exact e.contMDiff_invFun
  rw [h_alg, h_pull, h_res, h_triv]

end HodgeAtoms
