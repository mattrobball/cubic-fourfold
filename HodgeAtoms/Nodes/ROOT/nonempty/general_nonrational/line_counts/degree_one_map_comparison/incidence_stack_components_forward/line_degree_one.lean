module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pullback_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_marked_map_C
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_fibre_degree_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.degree_one_class_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.hyperplane_kronecker_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over `ℂ`, the fibre Euler degree of `O(1)` on the joining line of a normalized line map
to the smooth cubic fourfold is `1`, so its fibre degree class has hyperplane pairing `1`. -/
theorem line_over_C_fibreDegree_degOne
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y := («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left
        isIntegral := inferInstanceAs (AlgebraicGeometry.IsIntegral Y.left)
        structureMap := Y.hom
        smooth := inferInstanceAs (AlgebraicGeometry.Smooth Y.hom)
        projective := inferInstanceAs (IsProjective Y.hom) }
    letI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
    letI : IsProjective V.over.hom := V.projective
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 V.over.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let i : Y ⟶ (standardProjectiveO1 5).1 :=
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
    letI : AlgebraicGeometry.IsClosedImmersion i.left :=
      cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ttop := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let HQ : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    let HC : ℕ → Type _ := fun k ↦
      ↥(Ttop.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
    letI : ∀ k, Module ℚ (HC k) := fun k ↦ Module.compHom _ (algebraMap ℚ ℂ)
    let P : HC 2 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
          (HodgeAtoms.singularCochainULiftIso ℚ Ttop).1).inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) Ttop).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
            ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ Ttop).1).hom).hom
        (hyperplaneClass Y i : HQ 2)
    let degOne (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)) :
        Prop :=
      (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β)) = 1
    let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let iP5 : V.over.left ⟶ P5 := i.left ≫ (standardProjectiveComparison 5).hom
    ∀ (a b : Fin 6 → ℂ) (k l : Fin 6)
    (hai : a k = 1) (haj : a l = 0) (hbi : b k = 0) (hbj : b l = 1)
    (xj yi yj : ℂ) (d : ℂˣ) (hd : (d : ℂ) = yj - xj * yi)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
    (hl : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (v : Fin 2 → B)
      (hv : Ideal.span (Set.range v) = ⊤)
      (hw : Ideal.span (Set.range fun k =>
        v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) = ⊤),
      projectiveCoordinatePoint (R := ℂ) v hv ≫ lV ≫ iP5 =
        projectiveCoordinatePoint (R := ℂ)
          (fun k => v 0 * algebraMap ℂ B (a k) + v 1 * algebraMap ℂ B (b k)) hw),
    degOne (HodgeAtoms.markedMapFibreDegree V.scheme V.structureMap 2
      (p1LineMarkedMapC V lV hlV_base xj yi yj d hd)) := by
  intro Y V iOver Ttop HQ HC P degOne P5 iP5 a b k l hai haj hbi hbj xj yi yj d hd
    lV hlV_base hl
  classical
  let ξ : MarkedMapObject V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))) 2 :=
    p1LineMarkedMapC V lV hlV_base xj yi yj d hd
  let H : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iOver.left).obj
      (standardProjectiveO1 5).2
  let γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over) :=
    markedMapFibreDegree V.scheme V.structureMap 2 ξ
  have hfiber : HodgeAtoms.HilbertGraph.fiberEulerDegree ξ.of.obj.curve.toBase
      (ξ.of.obj.map ≫ pullback.fst V.structureMap (𝟙 (Spec (CommRingCat.of ℂ))))
      H ℂ (𝟙 (Spec (CommRingCat.of ℂ))) = 1 := by
    refine p1LineMarkedMapC_fiberEulerDegree_eq_one V iOver a b k l hai haj hbi hbj
      xj yi yj d hd lV hlV_base ?_
    intro B _ _ v hv hw
    simpa only [iP5, Category.assoc] using hl B v hv hw
  haveI : AlgebraicGeometry.IsIntegral Y.left :=
    (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  haveI : AlgebraicGeometry.IsIntegral V.scheme := V.isIntegral
  haveI : IrreducibleSpace Y.left := inferInstance
  haveI : IrreducibleSpace V.scheme := inferInstance
  haveI : Smooth Y.hom := hSmooth
  haveI : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
  haveI : IsProper Y.hom := inferInstance
  haveI : T2Space (ComplexPoint Y) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    ComplexPoint.secondCountableTopology Y
  haveI : IsClosedImmersion iOver.left :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  haveI : SmoothOfRelativeDimension 4 V.over.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  haveI hDimInst : SmoothOfRelativeDimension (TopologicalSpace.dim Y.left) Y.hom :=
    inferInstance
  have hpair := HodgeAtoms.HilbertGraph.markedMapFibreDegree_chern_pairing_eq_fiberEulerDegree
    V H ξ
  have hpairY : ((TopCat.of (ComplexPoint Y)).singularKronecker ℤ 2
      ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass Y (TopologicalSpace.dim Y.left) H))).hom
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint Y)) 2 γ) = 1 := by
    have h := hpair
    rw [hfiber] at h
    exact h.symm
  have hnum := HodgeAtoms.hyperplaneClass_kronecker_eq_chern_pairing Y
    (TopologicalSpace.dim Y.left) iOver γ
  have hnum' : (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
      (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 γ)) =
      ((((TopCat.of (ComplexPoint Y)).integralKronecker 2
        (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass Y
              (TopologicalSpace.dim Y.left) H))))
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint Y)) 2 γ) : ℤ) : ℂ) := by
    simpa only [Ttop, P, H] using hnum
  have hpair_int : ((TopCat.of (ComplexPoint Y)).integralKronecker 2
      (((TopCat.of (ComplexPoint Y)).integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y
            (TopologicalSpace.dim Y.left) H))))
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint Y)) 2 γ) = 1 := by
    rw [HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker]
    exact hpairY
  show (Ttop.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 P).hom
      (HodgeAtoms.integralToComplexHomology (ComplexPoint Y) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 γ)) = 1
  rw [hnum']
  rw [hpair_int]
  norm_num

end HodgeAtoms
