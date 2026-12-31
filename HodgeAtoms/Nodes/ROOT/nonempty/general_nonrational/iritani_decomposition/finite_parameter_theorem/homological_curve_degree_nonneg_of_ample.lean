module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_curve_degree.api
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The homological degree of an effective integral curve class against an
ample line bundle is nonnegative. -/
@[blueprint "homological_curve_degree_nonneg_of_ample"]
theorem homologicalCurveDegree_nonneg_of_ample
    (Y : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hL : HodgeAtoms.IsAmple Y.scheme L)
    (β : ↥(projectiveEffectiveCurveHomology Y.over)) :
    0 ≤ homologicalCurveDegree Y L β := by
  have hgen : ∀ β ∈ {β | IsOrientedProjectiveCurveImage Y.over β},
      0 ≤ NumericalDivisorClass.complexHomologyPairing Y (Quotient.mk _ L) β := by
    intro β hβ
    obtain ⟨C, hConn, hSmooth, hProj, f, c, hc, hβeq⟩ :=
      isOrientedProjectiveCurveImage_iff.mp hβ
    letI : ConnectedSpace C.left := hConn
    letI : SmoothOfRelativeDimension 1 C.hom := hSmooth
    letI : IsProjective C.hom := hProj
    have huniq := integral_complex_fundamental_class 1 C
    have hc_eq : c = Classical.choose huniq.exists :=
      huniq.unique hc (Classical.choose_spec huniq.exists)
    have hnorm := normalizedCurveDegree C
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
    dsimp only at hnorm
    rw [← hc_eq] at hnorm
    -- Euler degree of the pullback is nonnegative.
    have heuler : 0 ≤ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ := by
      letI : C.left.Over (Spec (CommRingCat.of ℂ)) := ⟨C.hom⟩
      haveI : AlgebraicGeometry.SmoothOfRelativeDimension 1 (C.left ↘ Spec ↧ℂ) := hSmooth
      haveI : AlgebraicGeometry.Smooth C.hom :=
        AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := 1) C.hom
      have hRed : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
      have hIrred : IrreducibleSpace C.left :=
        irreducibleSpace_of_smooth_connectedSpace C.hom
      letI : AlgebraicGeometry.IsReduced C.left := hRed
      letI : IrreducibleSpace C.left := hIrred
      haveI : AlgebraicGeometry.IsIntegral C.left :=
        AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced C.left
      haveI : AlgebraicGeometry.IsProper (C.left ↘ Spec ↧ℂ) := inferInstanceAs (AlgebraicGeometry.IsProper C.hom)
      haveI : AlgebraicGeometry.IsNoetherian C.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      letI : C.left.IsCurveOver ℂ := Scheme.IsCurveOver.of_smooth ℂ C.left
      letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C.left ↘ Spec (.of ℂ)) :=
        ⟨fun y ↦ by
          have hy := (Scheme.Hom.fiberHomeo (C.left ↘ Spec (.of ℂ)) y).isHomeomorph.topologicalKrullDim_eq
          rw [hy]
          exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
            (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C.left) ℂ).le⟩
      haveI : Nonempty C.left := inferInstance
      obtain ⟨x⟩ := ‹Nonempty C.left›
      obtain ⟨n, hn, J, hJ, t, htx, -⟩ :=
        hL.exists_isAffineOpen_nonvanishingLocus (f.left x)
      let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj J
      let sPB : Γ(M.obj, ⊤) :=
        ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app J.obj).app
          ⊤ t
      let s : Γ(M.obj, ⊤) := sPB
      have hsPB : sPB ≠ 0 := by
        have hpre : x ∈ f.left ⁻¹ᵁ J.obj.nonvanishingLocus t := by
          simpa using htx
        have hnonvanish := HodgeAtoms.le_nonvanishingLocus_pullback_unit f.left J.obj t hpre
        intro hs0
        change ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app J.obj).app ⊤ t = 0 at hs0
        rw [hs0] at hnonvanish
        change x ∈ M.obj.nonvanishingLocus (0 : Γ(M.obj, ⊤)) at hnonvanish
        rw [Scheme.Modules.nonvanishingLocus_zero] at hnonvanish
        simp at hnonvanish
      have hs : s ≠ 0 := by
        intro hs0
        exact hsPB (by simpa [s] using hs0)
      have hdegJ : 0 ≤ M.eulerDegree ℂ :=
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ M s hs
      have hclass :
          TauCeti.AlgebraicGeometry.LineBundleClass.mk M =
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) ^ n := by
        dsimp [M]
        calc
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj J) =
              TauCeti.AlgebraicGeometry.LineBundleClass.pullback f.left
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk J) := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
          _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback f.left
                ((TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n) :=
            congrArg (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f.left) hJ
          _ = (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f.left
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)) ^ n :=
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow f.left _ n
          _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) ^ n := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      have hpow (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C.left) (m : ℕ) :
          TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              ((TauCeti.AlgebraicGeometry.LineBundleClass.mk N) ^ m) =
            (m : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk N) := by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ,
              TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, ih]
            push_cast
            ring
      have hdegree : M.eulerDegree ℂ =
          (n : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ := by
        calc
          M.eulerDegree ℂ =
              TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) :=
            (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ M).symm
          _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              ((TauCeti.AlgebraicGeometry.LineBundleClass.mk
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) ^ n) := by
            rw [hclass]
          _ = (n : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) :=
            hpow ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L) n
          _ = (n : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ :=
            congrArg ((n : ℤ) * ·)
              (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ
                ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L))
      have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      rw [hdegree] at hdegJ
      nlinarith [hdegJ, hn']
    have hpair : NumericalDivisorClass.complexHomologyPairing Y (Quotient.mk _ L) β =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).eulerDegree ℂ := by
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      letI : SecondCountableTopology (ComplexPoint C) :=
        generalAnalyticLineBundle_finite_type_second_countable C
      have h1 : NumericalDivisorClass.complexHomologyPairing Y (Quotient.mk _ L) β =
          (((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
            (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
              ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
                (algebraicLineBundleFirstChernClass Y.over
                  (TopologicalSpace.dim Y.scheme) L))))
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β)) := by
        rw [← NumericalDivisorClass.mk_def]
        exact NumericalDivisorClass.complexHomologyPairing_mk Y L β
      rw [h1, hβeq, ← IntegralKronecker.pairing_naturality]
      have hcc : IntegralKronecker.homologyComparison (TopCat.of (Point ℂ C)) 2
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c) = c :=
        AddEquiv.apply_symm_apply
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2) c
      rw [hcc,
        algebraicLineBundleFirstChernClass_pullback C Y.over 1
          (TopologicalSpace.dim Y.scheme) f L,
        TopCat.integralKronecker_integralCohomologyEquiv_symm]
      have hlin : ∀ (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) (_ : L₁ = L₂)
          (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _ L₁
            (ModuleCat.of ℤ ℤ) (TopCat.of (Point ℂ C)) 2)
          (b : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _ L₂
            (ModuleCat.of ℤ ℤ) (TopCat.of (Point ℂ C)) 2)
          (_ : HEq a b) (x),
          (@TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
            (TopCat.of (Point ℂ C)) ℤ _ L₁ 2 a).hom x =
          (@TopCat.singularKronecker (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
            (TopCat.of (Point ℂ C)) ℤ _ L₂ 2 b).hom x := by
        rintro L _ rfl a _ rfl x; rfl
      exact (hlin ModuleCat.instLinear Linear.preadditiveIntLinear (Subsingleton.elim _ _)
        ((cochainModelComparison ℤ (TopCat.of (Point ℂ C)) 2).hom
          (algebraicLineBundleFirstChernClass C 1
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))
        ((cochainModelComparison ℤ (TopCat.of (Point ℂ C)) 2).hom
          (algebraicLineBundleFirstChernClass C 1
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)))
        HEq.rfl c).trans hnorm
    rw [hpair]
    exact heuler
  have key : ∀ β ∈ projectiveEffectiveCurveHomology Y.over,
      0 ≤ NumericalDivisorClass.complexHomologyPairing Y (Quotient.mk _ L) β := by
    intro β hβ
    rw [projectiveEffectiveCurveHomology_def] at hβ
    induction hβ using AddSubmonoid.closure_induction with
    | mem β hβ => exact hgen β hβ
    | zero => simp
    | add β₁ β₂ _ _ ih1 ih2 =>
        rw [map_add]
        exact add_nonneg ih1 ih2
  rw [homologicalCurveDegree_apply, NumericalDivisorClass.mk_def]
  exact key β.1 β.2

end HodgeAtoms
