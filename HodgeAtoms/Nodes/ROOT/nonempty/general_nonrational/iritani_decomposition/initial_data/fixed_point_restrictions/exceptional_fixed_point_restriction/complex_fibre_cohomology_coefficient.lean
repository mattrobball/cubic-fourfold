module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.complex_fibre_generator_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
import TauCeti.CategoryTheory.Linear.Int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_coefficient_transport

public section

namespace HodgeAtoms

open CategoryTheory Module

/-- The cohomology coefficient comparison on the complex fibre: transport to `ℂ` of the
raw integral orientation class (evaluating to `1` on the raw oriented local generator)
is `s` times the inverse sphere generator of Child3, where `s` is the determinant sign
of the chart used in `complexCoeffOrientationThomClass_exists_unique`. This is raw,
prior to any normalization. -/
@[blueprint "complex_fibre_cohomology_coefficient"]
theorem complexFibreCohomologyCoefficient :
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom
      (Complex.finrank_real_complex ▸
        Orientation.localCohomologyClass Complex.basisOneI.orientation
          Complex.finrank_real_complex :
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ ℂ))) =
      (if 0 < Matrix.det (LinearMap.toMatrix Complex.basisOneI
          ((PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift)
          (ContinuousLinearEquiv.ofFinrankEq
            (Complex.finrank_real_complex.trans
              (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)).toLinearEquiv.toLinearMap)
       then (1 : ℂ) else -1) •
        (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
          (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).symm (1 : ℂ) := by
  classical
  -- The raw oriented local generator, transported to complex coefficients, is the
  -- complex-oriented generator in degree `1 + 1`.
  have hT :
      ((((HomologicalComplex.homologyMap
          (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))))) (1 + 1)) ≫
        ((((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularChainComplex
            (ModuleCat.of ℂ ℂ)).sc (1 + 1)).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℂ))).hom)
        (Orientation.localOrientation Complex.basisOneI.orientation
          Complex.finrank_real_complex).val)) =
        (Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
          Complex.finrank_real_complex).inv.hom 1 := by
    exact orientedGeneratorCoefficientTransport
  -- Cast compatibility of the integral pairing, for a general degree `d = 1 + 1`.
  have hpair : ∀ (d : ℕ) (hd : d = 1 + 1),
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker
          (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ d
        (hd ▸ Orientation.localCohomologyClass Complex.basisOneI.orientation
            Complex.finrank_real_complex :
          (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
            (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d)).hom
        (hd ▸ (Orientation.localOrientation Complex.basisOneI.orientation
            Complex.finrank_real_complex).val :
          ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℤ (ULift.{0} ℤ)) d))) = 1 := by
    intro d hd
    cases hd
    simpa using
      (Orientation.kronecker_localCohomologyClass Complex.basisOneI.orientation
        Complex.finrank_real_complex)
  -- Cast compatibility of the transport identification, for a general degree.
  have hTcast : ∀ (d : ℕ) (hd : d = 1 + 1),
      ((((HomologicalComplex.homologyMap
          (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))))) d) ≫
        ((((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularChainComplex
            (ModuleCat.of ℂ ℂ)).sc d).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℂ))).hom)
        (hd ▸ (Orientation.localOrientation Complex.basisOneI.orientation
            Complex.finrank_real_complex).val :
          ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℤ (ULift.{0} ℤ)) d)))) =
        (hd ▸ (Complex.basisOneI.orientation.localHomologyIso (ModuleCat.of ℂ ℂ)
            Complex.finrank_real_complex).inv.hom 1 :
          ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℂ ℂ) d)) := by
    intro d hd
    cases hd
    simpa using hT
  -- Cast compatibility of scalar multiplication in homology.
  have hsmul : ∀ (d : ℕ) (hd : d = 1 + 1) (s : ℂ) (z : ↥((TopPair.ofSubset
        ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology (ModuleCat.of ℂ ℂ) (1 + 1))),
      (hd ▸ (s • z) :
        ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
          (ModuleCat.of ℂ ℂ) d)) =
        s • (hd ▸ z :
          ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℂ ℂ) d)) := by
    intro d hd s z
    cases hd
    rfl
  -- The uniform FinrankIso generator at `finrank` is the cast of the FinrankEq one.
  have hfin :
      (TauCeti.singularHomologyComplSingletonFinrankIso (ModuleCat.of ℂ ℂ)
        (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).inv.hom 1 =
        (Complex.finrank_real_complex ▸
          (TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℂ ℂ)
            (OpenPartialHomeomorph.refl ℂ) (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
            Complex.finrank_real_complex).inv.hom 1 :
          ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))) := by
    rw [singularHomologyComplSingletonFinrankIso_eq_succ (ModuleCat.of ℂ ℂ)
      (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)
      Complex.finrank_real_complex]
    show (eqToHom (congrArg (fun d => (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
        (ModuleCat.of ℂ ℂ) d) Complex.finrank_real_complex).symm).hom
          ((TauCeti.singularHomologyComplSingletonIsoOfFinrankEq (ModuleCat.of ℂ ℂ)
            (OpenPartialHomeomorph.refl ℂ) (OpenPartialHomeomorph.mem_refl_source (0 : ℂ))
            Complex.finrank_real_complex).inv.hom 1) = _
    have hcast : ∀ (d : ℕ) (hd : d = 1 + 1)
        (x : ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
          (ModuleCat.of ℂ ℂ) (1 + 1))),
        (eqToHom (congrArg (fun i => (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℂ ℂ) i) hd).symm).hom x =
          (hd ▸ x : ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
            (ModuleCat.of ℂ ℂ) d)) := by
      intro d hd x
      cases hd
      rfl
    exact hcast _ Complex.finrank_real_complex _
  -- Evaluate both sides by the sphere equivariant self-equivalence.
  apply (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
    (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).injective
  have hE := TauCeti.singularCohomologyComplSingletonFinrankEquivSelf_apply
    (ModuleCat.of ℂ ℂ) (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom
      (Complex.finrank_real_complex ▸
        Orientation.localCohomologyClass Complex.basisOneI.orientation
          Complex.finrank_real_complex :
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ ℂ)))
  refine Eq.trans hE ?_
  simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  show (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker
      (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ (Module.finrank ℝ ℂ)
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom
      (Complex.finrank_real_complex ▸
        Orientation.localCohomologyClass Complex.basisOneI.orientation
          Complex.finrank_real_complex :
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ ℂ)))).hom
    ((TauCeti.singularHomologyComplSingletonFinrankIso (ModuleCat.of ℂ ℂ)
      (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ 0)).inv.hom 1)) = _
  rw [hfin, complexFibreGeneratorSign, hsmul _ Complex.finrank_real_complex,
    ← hTcast _ Complex.finrank_real_complex]
  have hk := singularKronecker_singularRelativeCoefficientChange (Int.castRingHom ℂ)
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))) (Module.finrank ℝ ℂ)
    (Complex.finrank_real_complex ▸
      Orientation.localCohomologyClass Complex.basisOneI.orientation
        Complex.finrank_real_complex :
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Module.finrank ℝ ℂ))
    (Complex.finrank_real_complex ▸
      (Orientation.localOrientation Complex.basisOneI.orientation
        Complex.finrank_real_complex).val :
      ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ)))
  have hsmulK : ∀ (c : ℂ) (z : ↥((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularHomology
        (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))),
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ (Module.finrank ℝ ℂ) (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom
      (Complex.finrank_real_complex ▸
        Orientation.localCohomologyClass Complex.basisOneI.orientation
          Complex.finrank_real_complex :
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ ℂ))))).hom (c • z) = c • (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ (Module.finrank ℝ ℂ) (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom
      (Complex.finrank_real_complex ▸
        Orientation.localCohomologyClass Complex.basisOneI.orientation
          Complex.finrank_real_complex :
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
          (Module.finrank ℝ ℂ))))).hom z :=
    fun c z => map_smul _ _ _
  erw [hsmulK, hk]
  have h1 := hpair _ Complex.finrank_real_complex
  convert (congrArg (fun w : ULift.{0} ℤ =>
    (if 0 < Matrix.det (LinearMap.toMatrix Complex.basisOneI
        ((PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift)
        (ContinuousLinearEquiv.ofFinrankEq
          (Complex.finrank_real_complex.trans
            (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)).toLinearEquiv.toLinearMap)
     then (1 : ℂ) else -1) • (Int.castRingHom ℂ) w.down) h1) using 2
  · congr
    exact Subsingleton.elim _ _
  · simp

end HodgeAtoms
