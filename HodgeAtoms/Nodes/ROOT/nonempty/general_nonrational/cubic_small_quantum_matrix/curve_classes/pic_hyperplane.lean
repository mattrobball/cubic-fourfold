module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.change.«692f59023d3c3189d030da61»
import HodgeAtoms.Nodes.change.df4ceab0842c5437214b96d2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.Data.Finsupp.Weight

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Integral weak Lefschetz in degree two: the canonical first Chern class of the
restricted hyperplane twist is the generator of integral singular cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.second_cohomology"]
theorem cubicFourfoldSecondCohomology
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
    letI : T2Space (ComplexPoint Y) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf
        (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) :=
      ⟨Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1,
        HodgeAtoms.projectiveSpaceTwistInvertible 1⟩
    let OX1 : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)).obj O1
    ∃ e : ℤ ≃ AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (ComplexPoint Y)) 2,
      ∀ k : ℤ, e k = k • HodgeAtoms.algebraicLineBundleFirstChernClass Y 4 OX1 := by
  intro Y O1 OX1
  have hY4 : SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have hYproj : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have hYsecond : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
  have hYT2 : T2Space (ComplexPoint Y) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
  let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P : Over (Spec ↧ℂ) :=
    Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
  obtain ⟨c, hc⟩ := cubicAmbientProjectiveSpaceComparison
  have hPsmooth : SmoothOfRelativeDimension 5 P.hom := by
    have h5 : SmoothOfRelativeDimension 5
        (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) :=
      projective_space_smooth_relative_dimension 5
    change SmoothOfRelativeDimension 5
      (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
    rw [← hc]
    exact (inferInstance : SmoothOfRelativeDimension (0 + 5)
      (c.hom ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))))
  have hPproj : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 5
        immersion := c.hom
        isClosedImmersion := inferInstance
        immersion_toBase := hc }⟩⟩
  have hPT2 : T2Space (ComplexPoint P) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen P (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := P.hom))) z w)
  have hPsecond : SecondCountableTopology (ComplexPoint P) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P)
  let f : Y ⟶ P := Over.homMk (cubicHypersurfaceInclusion F hF hhom)
    ((congrArg (cubicHypersurfaceInclusion F hF hhom ≫ ·) hc).symm.trans
      ((Category.assoc _ _ _).symm.trans
        (cubicHypersurfaceStructureMapFactorization F hF hhom c hc)))
  have hLefschetz : Function.Bijective
      (AlgebraicTopology.Singular.cohomologyMap ℤ 2
        (TopCat.ofHom (Point.continuousMap f))) := by
    have hiso : IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) 2).map (TopCat.ofHom (Point.continuousMap f)).op) := by
      have key : ∀ (g : Proj A ⟶ Spec ↧ℂ) (_ : g = P.hom)
          (w : cubicHypersurfaceInclusion F hF hhom ≫ g = Y.hom),
          IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
            (ModuleCat.of ℤ ℤ) 2).map (TopCat.ofHom (Point.continuousMap
              (Over.homMk (cubicHypersurfaceInclusion F hF hhom) w :
                Y ⟶ Over.mk g))).op) →
          IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
            (ModuleCat.of ℤ ℤ) 2).map (TopCat.ofHom (Point.continuousMap f)).op) := by
        rintro g rfl w h
        exact h
      exact key (Proj.toSpecCoeff A) (Proj.toSpecCoeff_def A) _
        («change.692f59023d3c3189d030da61» F hF hhom hSmooth)
    have hg := ConcreteCategory.bijective_of_isIso
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) 2).map (TopCat.ofHom (Point.continuousMap f)).op)
    have hX := ConcreteCategory.bijective_of_isIso
      (cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
    have hP := ConcreteCategory.bijective_of_isIso
      (cochainModelComparison ℤ (TopCat.of (ComplexPoint P)) 2).hom
    have hcomp : (cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom ∘
        (AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap f))) =
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ) 2).map (TopCat.ofHom (Point.continuousMap f)).op) ∘
          (cochainModelComparison ℤ (TopCat.of (ComplexPoint P)) 2).hom :=
      funext fun a => integralCochainModelComparison_naturality 2
        (TopCat.ofHom (Point.continuousMap f)) a
    refine (Function.Bijective.of_comp_iff' hX _).mp ?_
    rw [hcomp]
    exact hg.comp hP
  have hgen : ∃ e : ℤ ≃+ AlgebraicTopology.Singular.Cohomology ℤ
      (TopCat.of (ComplexPoint P)) 2,
      ∀ k : ℤ, e k = k • HodgeAtoms.algebraicLineBundleFirstChernClass P 5 O1 :=
    «change.df4ceab0842c5437214b96d2»
  have hpull := algebraicLineBundleFirstChernClass_pullback Y P 4 5 f O1
  obtain ⟨e₀, he₀⟩ := hgen
  refine ⟨e₀.toEquiv.trans (Equiv.ofBijective _ hLefschetz), fun k => ?_⟩
  change AlgebraicTopology.Singular.cohomologyMap ℤ 2
    (TopCat.ofHom (Point.continuousMap f)) (e₀ k) = _
  rw [he₀, map_zsmul, hpull]
  rfl

/-- Grothendieck–Lefschetz for a smooth cubic fourfold: restriction of the twists
on projective five-space classifies all invertible sheaves on the hypersurface. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane"]
theorem cubicFourfoldPicardRestriction
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    ∃ e : ℤ ≃ TauCeti.AlgebraicGeometry.LineBundleClass Y.left,
      (∀ k : ℤ, e k = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            (⟨Proj.twistingSheaf
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) k,
              HodgeAtoms.projectiveSpaceTwistInvertible k⟩ :
              TauCeti.AlgebraicGeometry.InvertibleSheaf P))) ∧
      (∀ a b : ℤ, e (a + b) = e a * e b) ∧
      Function.Bijective (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i) ∧
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left,
        ∃! k : ℤ,
          e k = TauCeti.AlgebraicGeometry.LineBundleClass.mk L := by
  intro Y P i
  have hY4 : SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have hYproj : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  have hYsecond : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
  have hYT2 : T2Space (ComplexPoint Y) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.hom))) z w)
  have hVan := HodgeAtoms.cubicHypersurface_structureSheaf_cohomology F hF hhom hSmooth
  have hV1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (X := Y.left)
        (SheafOfModules.unit Y.left.ringCatSheaf) 1) :=
    hVan.2 1 (by decide)
  have hV2 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (X := Y.left)
        (SheafOfModules.unit Y.left.ringCatSheaf) 2) :=
    hVan.2 2 (by decide)
  obtain ⟨eC, hCmul, hCmk⟩ := cubicFourfoldChernClassIsomorphism F hF hhom hSmooth hV1 hV2
  obtain ⟨γ, hγ⟩ := cubicFourfoldSecondCohomology F hF hhom hSmooth
  obtain ⟨eP, hePmk, hePadd⟩ := projectiveSpacePicard
  have hFadd : ∀ a b : ℤ,
      eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP (a + b))) =
        eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP a)) +
          eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP b)) := by
    intro a b
    rw [hePadd, map_mul, hCmul]
  have hF1 : eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 1)) =
      γ 1 := by
    calc eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 1))
        = eC (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
              (⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1,
                HodgeAtoms.projectiveSpaceTwistInvertible 1⟩ :
                TauCeti.AlgebraicGeometry.InvertibleSheaf P))) := by
          rw [hePmk 1, TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_apply,
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      _ = algebraicLineBundleFirstChernClass Y 4
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
              (⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1,
                HodgeAtoms.projectiveSpaceTwistInvertible 1⟩ :
                TauCeti.AlgebraicGeometry.InvertibleSheaf P)) := hCmk _
      _ = γ 1 := by rw [hγ 1, one_smul]
  have hF0 : eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 0)) = 0 := by
    have h := hFadd 0 0
    simp only [add_zero] at h
    have h2 : eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 0)) + 0 =
        eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 0)) +
          eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 0)) := by
      rw [add_zero]; exact h
    exact (add_left_cancel h2).symm
  have hZ : ∀ (g : ℤ →+ AlgebraicTopology.Singular.Cohomology ℤ
        (TopCat.of (ComplexPoint Y)) 2) (k : ℤ),
      g k = k • g 1 := by
    intro g k
    have hk : (k • (1 : ℤ)) = k := by simp
    calc g k = g (k • (1 : ℤ)) := by rw [hk]
      _ = k • g 1 := by rw [map_zsmul]
  let F : ℤ →+ AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2 :=
    { toFun := fun k => eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP k)),
      map_zero' := hF0,
      map_add' := hFadd }
  have hFk : ∀ k : ℤ,
      eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP k)) =
        k • eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 1)) :=
    fun k => hZ F k
  have hdiag : ∀ k : ℤ,
      eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP k)) = γ k := by
    intro k
    calc eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP k))
        = k • eC (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP 1)) := hFk k
      _ = k • γ 1 := by rw [hF1]
      _ = γ k := by rw [hγ k, hγ 1, smul_smul, mul_one]
  have hEq : ∀ t : ℤ, (γ.trans eC.symm) t =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP t) := by
    intro t
    apply eC.injective
    have hL : eC ((γ.trans eC.symm) t) = γ t := by
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hL, hdiag t]
  refine ⟨γ.trans eC.symm, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hEq k, hePmk k]
  · intro a b
    calc (γ.trans eC.symm) (a + b)
        = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP (a + b)) := hEq _
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP a * eP b) := by
          rw [hePadd]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP a) *
            TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i (eP b) := by
          rw [map_mul]
      _ = (γ.trans eC.symm) a * (γ.trans eC.symm) b := by
          rw [← hEq a, ← hEq b]
  · constructor
    · intro a b hab
      obtain ⟨x, hx⟩ := eP.surjective a
      obtain ⟨y, hy⟩ := eP.surjective b
      have ex : (γ.trans eC.symm) x = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i a := by
        rw [hEq x, hx]
      have ey : (γ.trans eC.symm) y = TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom i b := by
        rw [hEq y, hy]
      have hxy : x = y := (γ.trans eC.symm).injective (by rw [ex, ey, hab])
      rw [← hx, ← hy, hxy]
    · intro c
      obtain ⟨k, hk⟩ := (γ.trans eC.symm).surjective c
      refine ⟨eP k, ?_⟩
      rw [← hEq k, hk]
  · intro L
    exact ⟨(γ.trans eC.symm).symm
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L),
        Equiv.apply_symm_apply _ _,
        fun k' hk' => by rw [← hk', Equiv.symm_apply_apply]⟩

end HodgeAtoms

