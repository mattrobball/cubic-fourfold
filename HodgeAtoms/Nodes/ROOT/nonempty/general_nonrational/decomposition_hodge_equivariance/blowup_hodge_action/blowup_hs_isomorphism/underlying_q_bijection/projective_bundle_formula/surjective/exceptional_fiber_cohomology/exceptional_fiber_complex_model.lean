module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.local_generators_restrict_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.exceptional_hyperplane_smooth
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_public.projectiveBundleOverProjectiveComplexScheme
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_points_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_free_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_free_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The normal sheaf of the closed immersion, dual to its conormal sheaf, is finite
locally free of rank `r`: it has a finite locally free witness, and every point of `Z`
has an open neighborhood on which its restriction is free of rank `r`. -/
theorem exceptionalFiberComplexModelNormalFrames
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z) :
    Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj) ∧
      ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj
            (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)) := by
  haveI : QuasiCompact fZ := by
    rw [← hcomp]
    infer_instance
  obtain ⟨_hC, _qC, _hqC, _hqCrank, hD, qD, hqDfree, hqDidx, _hfib⟩ :=
    normal_rank X Z i n r fX fZ hcomp hr hXdim hZdim
  refine ⟨hD, ?_⟩
  haveI := hqDfree
  exact localGeneratorsData_restrict_free _ (Fin r) qD hqDidx

/-- Transport of a degree-two class along a homeomorphism onto a fibre: two sign changes cancel. -/
private theorem exceptionalFiberModel_class_transport {C U D : Type} [TopologicalSpace C]
    [TopologicalSpace U] [TopologicalSpace D] (q : D → Prop) (κ : C ≃ₜ C) (u : C ≃ₜ U)
    (b : U ≃ₜ {x : D // q x}) (g : C(U, D)) (hb : ∀ x, (b x).val = g x)
    (p : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (l : (TopCat.of U).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (h : (TopCat.of C).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (h1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom g) 2).hom p = l)
    (h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom u.toContinuousMap) 2).hom l = -h)
    (h3 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom κ.toContinuousMap) 2).hom h = -h) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨κ.trans (u.trans b), (κ.trans (u.trans b)).continuous⟩) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p) = h := by
  have hc : (TopCat.ofHom ⟨κ.trans (u.trans b), (κ.trans (u.trans b)).continuous⟩) ≫
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) =
      TopCat.ofHom κ.toContinuousMap ≫ TopCat.ofHom u.toContinuousMap ≫ TopCat.ofHom g := by
    ext x
    exact hb _
  rw [← TopCat.singularCohomologyMap_comp_apply, hc, TopCat.singularCohomologyMap_comp_apply,
    TopCat.singularCohomologyMap_comp_apply, h1, h2, map_neg, h3, neg_neg]

/-- The structure map of the bundle of lines of the normal bundle is smooth of relative
dimension one less than the rank. -/
private theorem exceptionalFiberModelBundle_smooth
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) :
    SmoothOfRelativeDimension (r - 1) (projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom := by
  let E : Z.Modules := SheafOfModules.dual i.conormal.obj
  let Dd := HodgeAtoms.Stack.dualQuasicoherent (⟨E, hN⟩ :
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
  letI F : Scheme.Modules _ := Dd.obj
  letI : F.IsQuasicoherent := Dd.property
  have hDualRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj F ≅
        SheafOfModules.free (ULift (Fin r))) := by
    intro z
    obtain ⟨U, hzU, hIso⟩ := hRank z
    obtain ⟨hIso⟩ := hIso
    refine ⟨U, hzU, ?_⟩
    refine ⟨?_⟩
    let Efl : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨E, hN⟩
    let alphaE := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app E
    let alphaF := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F
    have hF : F = Efl.dual.obj := by rfl
    have hRight : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl).dual.obj =
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) := by
      rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
      exact congrArg (fun M => SheafOfModules.dual M)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj U.ι Efl)
    have hPullDualMid : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj ≅
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) :=
      (asIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso U.ι Efl).hom.hom).trans
        (eqToIso hRight)
    have hPullDualFirst : (Scheme.Modules.pullback U.ι).obj F ≅
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback U.ι).obj Efl.dual).obj :=
      eqToIso (congrArg (fun M : Z.Modules => (Scheme.Modules.pullback U.ι).obj M) hF) ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          U.ι Efl.dual).symm
    have hPullDual : (Scheme.Modules.pullback U.ι).obj F ≅
        SheafOfModules.dual ((Scheme.Modules.pullback U.ι).obj E) :=
      hPullDualFirst.trans hPullDualMid
    exact (alphaF ≪≫ hPullDual ≪≫
      (SheafOfModules.dualIso alphaE.symm) ≪≫
      (SheafOfModules.dualIso hIso) ≪≫
      (TauCeti.SheafOfModules.dualFreeIso (I := Fin r)) ≪≫
      (SheafOfModules.freeCongr Equiv.ulift.symm))
  have hBundle' : SmoothOfRelativeDimension (r - 1) F.projectiveBundleπ :=
    HodgeAtoms.projectiveBundle_smoothOfRelativeDimension F r (by omega) hDualRank
  dsimp [projectiveBundleOfLines]
  exact hBundle'

/-- The bundle of lines of the normal bundle is projective over the base field. -/
private theorem exceptionalFiberModelBundle_projective
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r))) :
    IsProjective ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ) := by
  have hbaseProjective : IsProjective fZ := by
    rw [← hcomp]
    obtain ⟨P⟩ := ‹IsProjective fX›.nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := i ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase] }⟩⟩
  let Dd := HodgeAtoms.Stack.dualQuasicoherent
    (⟨SheafOfModules.dual i.conormal.obj, hN⟩ :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
  letI F : Scheme.Modules _ := Dd.obj
  letI : F.IsQuasicoherent := Dd.property
  haveI : (SheafOfModules.dual i.conormal.obj).IsLocallyFree := hN.1
  haveI : (SheafOfModules.dual i.conormal.obj).IsFinitePresentation := hN.2
  have hFfinite : Scheme.Modules.isFiniteLocallyFree Z F :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit (SheafOfModules.dual i.conormal.obj)
  have hprojF : IsProjective (F.projectiveBundleπ ≫ fZ) := by
    letI : IsProjective fZ := hbaseProjective
    have hft : SheafOfModules.IsFiniteType F :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ _ hFfinite.2
    letI : IsGrothendieckProjective F.projectiveBundleπ :=
      ⟨F, inferInstance, hft, 𝟙 _, inferInstance, by simp⟩
    exact HodgeAtoms.projectiveBundleOverProjectiveComplexScheme fZ F.projectiveBundleπ
  dsimp [projectiveBundleOfLines]
  exact hprojF

/-- The transport of a degree-two class along a continuous bijection onto a fibre, starting from a
compact space. -/
private theorem exceptionalFiberModel_exists_homeomorph {C U D : Type} [TopologicalSpace C]
    [TopologicalSpace U] [TopologicalSpace D] [CompactSpace C] [T2Space D] (q : D → Prop)
    (κ : C ≃ₜ C) (u : C ≃ₜ U) (b : U ≃ {x : D // q x}) (hbc : Continuous b) (g : C(U, D))
    (hb : ∀ x, (b x).val = g x)
    (p : (TopCat.of D).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (l : (TopCat.of U).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (h : (TopCat.of C).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (h1 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom g) 2).hom p = l)
    (h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom u.toContinuousMap) 2).hom l = -h)
    (h3 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom κ.toContinuousMap) 2).hom h = -h) :
    ∃ e : C ≃ₜ {x : D // q x},
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨e, e.continuous⟩) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p) = h := by
  have : CompactSpace U := u.compactSpace
  exact ⟨κ.trans (u.trans (Continuous.homeoOfEquivCompactToT2 (f := b) hbc)),
    exceptionalFiberModel_class_transport q κ u _ g hb p l h h1 h2 h3⟩

/-- Complex conjugation is a homeomorphism of complex projective space changing the sign of the
hyperplane class. -/
private theorem exceptionalFiberModel_conjugation (k : ℕ) :
    ∃ κ : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ TauCeti.ComplexProjectiveSpace (k + 1),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom κ.toContinuousMap) 2).hom (projectiveSpaceRationalHyperplane (k + 1)) =
      -projectiveSpaceRationalHyperplane (k + 1) :=
  ⟨{ toFun := TauCeti.ComplexProjectiveSpace.conjugation (k + 1)
     invFun := TauCeti.ComplexProjectiveSpace.conjugation (k + 1)
     left_inv := TauCeti.ComplexProjectiveSpace.conjugation_involutive
     right_inv := TauCeti.ComplexProjectiveSpace.conjugation_involutive
     continuous_toFun :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous
     continuous_invFun :=
      (TauCeti.ComplexProjectiveSpace.contMDiff_conjugation (r := 0)).continuous },
    exceptionalFiberConjugationPullback k⟩

/-- Over free data: along a map of analytic spaces, the hyperplane class of the double dual of a
line bundle restricts to a hyperplane class as soon as the line bundle itself does. -/
private theorem exceptionalFiberModel_hyperplane {D P : Over (Spec (CommRingCat.of ℂ))} (m m' : ℕ)
    [SmoothOfRelativeDimension m D.hom] [T2Space (ComplexPoint D)]
    [SecondCountableTopology (ComplexPoint D)]
    [SmoothOfRelativeDimension m' P.hom] [T2Space (ComplexPoint P)]
    [SecondCountableTopology (ComplexPoint P)] (j : P ⟶ D)
    (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf D.left)
    (Lz : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left) (hL : L' = L.dual.dual)
    (h : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap j)) 2).hom
        ((integralCoefficientMap (TopCat.of (ComplexPoint D)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint D)) 2).hom
            (algebraicLineBundleFirstChernClass D m L))) =
      (integralCoefficientMap (TopCat.of (ComplexPoint P)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint P)) 2).hom
          (algebraicLineBundleFirstChernClass P m' Lz))) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap j)) 2).hom
      (invertibleSheafRationalHyperplane D m L') = invertibleSheafRationalHyperplane P m' Lz := by
  subst hL
  rw [invertibleSheafRationalHyperplane_eq, invertibleSheafRationalHyperplane_eq,
    algebraicLineBundleFirstChernClass_dual, algebraicLineBundleFirstChernClass_dual, neg_neg]
  exact h

/-- Over free data: the fibre of a projective bundle over a point is a complex projective space,
compatibly with a degree-two class restricting to the hyperplane class of the fibre. -/
private theorem exceptionalFiberModel_point {T : Over (Spec (CommRingCat.of ℂ))}
    (F : T.left.Modules) [F.IsQuasicoherent]
    (z : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T) (k : ℕ)
    (Nz : (Spec (CommRingCat.of ℂ)).Modules)
    (hNz : Scheme.Modules.isFiniteLocallyFree _ Nz)
    (hfree : Nonempty (Nz ≅ SheafOfModules.free (Fin (k + 2))))
    [hqc : SheafOfModules.IsQuasicoherent (SheafOfModules.dual Nz)]
    (θ : @Scheme.Modules.projectiveBundle _ (SheafOfModules.dual Nz) hqc ≅
      Limits.pullback F.projectiveBundleπ z.left)
    (hθ : θ.hom ≫ Limits.pullback.snd F.projectiveBundleπ z.left =
      @Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc)
    [SmoothOfRelativeDimension (k + 1)
      (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc)).hom]
    [T2Space (ComplexPoint
      (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc)))]
    [SecondCountableTopology (ComplexPoint
      (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc)))]
    [T2Space (ComplexPoint (Over.mk (F.projectiveBundleπ ≫ T.hom)))]
    (p : (TopCat.of (ComplexPoint (Over.mk (F.projectiveBundleπ ≫ T.hom)))).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (j : Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc) ⟶
      Over.mk (F.projectiveBundleπ ≫ T.hom))
    (hj : j.left = θ.hom ≫ Limits.pullback.fst F.projectiveBundleπ z.left)
    (hQ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap j)) 2).hom p =
      invertibleSheafRationalHyperplane
        (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqc)) (k + 1)
        (HodgeAtoms.Stack.schemeTautologicalO1
          (HodgeAtoms.Stack.dualQuasicoherent
            (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
              (Spec (CommRingCat.of ℂ)))))) :
    ∃ e : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ
        {x : ComplexPoint (Over.mk (F.projectiveBundleπ ≫ T.hom)) //
          Point.continuousMap (Over.homMk F.projectiveBundleπ rfl) x = z},
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨e, e.continuous⟩) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p) =
        projectiveSpaceRationalHyperplane (k + 1) := by
  have := hNz.1
  have : SheafOfModules.IsQuasicoherent Nz := inferInstance
  obtain ⟨eNz⟩ := hfree
  obtain ⟨j', hj', b, hbcont, hbval⟩ :=
    exceptionalFiberPointsEquiv F z (SheafOfModules.dual Nz) θ hθ
  obtain rfl : j' = j := Over.OverMorphism.ext (hj'.trans hj.symm)
  obtain ⟨φ, hφπ, hφO1⟩ := exceptionalFiberFreeIso (k + 1) Nz hNz eNz
  obtain ⟨u, hu⟩ := exceptionalFiberFreeHomeomorph k Nz hNz φ hφπ
  have hChernU := exceptionalFiberFreeChern k Nz hNz φ hφπ hφO1 u hu
  obtain ⟨κ, hκ⟩ := exceptionalFiberModel_conjugation k
  exact exceptionalFiberModel_exists_homeomorph
    (fun x => Point.continuousMap (Over.homMk F.projectiveBundleπ rfl) x = z) κ u b hbcont
    (Point.continuousMap j') hbval p _ _ hQ hChernU hκ

/-- Over free data: a class of the bundle of lines that restricts to a given class does so in the
written form of `projectiveBundleOfLines` as well. -/
private theorem exceptionalFiberModel_linesBundle {Z : Scheme.{0}}
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ)) (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N) (r : ℕ) (hr : 1 ≤ r)
    (hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅
        SheafOfModules.free (ULift.{0} (Fin r))))
    [hqc : SheafOfModules.IsQuasicoherent (SheafOfModules.dual N)] (m m' m'' : ℕ) (hm : m' = m)
    [h1 : SmoothOfRelativeDimension m
      (Over.mk ((projectiveBundleOfLines Z N hN r hr hrank).1.hom ≫ fZ)).hom]
    [h2 : T2Space (ComplexPoint
      (Over.mk ((projectiveBundleOfLines Z N hN r hr hrank).1.hom ≫ fZ)))]
    [h3 : SecondCountableTopology (ComplexPoint
      (Over.mk ((projectiveBundleOfLines Z N hN r hr hrank).1.hom ≫ fZ)))]
    [h4 : SmoothOfRelativeDimension m'
      (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)).hom]
    [h5 : T2Space (ComplexPoint
      (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))]
    [h6 : SecondCountableTopology (ComplexPoint
      (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))]
    {P : Over (Spec (CommRingCat.of ℂ))}
    [SmoothOfRelativeDimension m'' P.hom] [T2Space (ComplexPoint P)]
    [SecondCountableTopology (ComplexPoint P)]
    (j : P ⟶ Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ))
    (Lz : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left)
    (h : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap j)) 2).hom
        ((integralCoefficientMap (TopCat.of (ComplexPoint (Over.mk
            (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (Over.mk
            (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))) 2).hom
            (algebraicLineBundleFirstChernClass (Over.mk
              (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)) m'
              (HodgeAtoms.Stack.schemeTautologicalO1 (HodgeAtoms.Stack.dualQuasicoherent
                (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)))))) =
      (integralCoefficientMap (TopCat.of (ComplexPoint P)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint P)) 2).hom
          (algebraicLineBundleFirstChernClass P m'' Lz))) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        (TopCat.ofHom (Point.continuousMap j)) 2).hom
      (invertibleSheafRationalHyperplane
        (Over.mk ((projectiveBundleOfLines Z N hN r hr hrank).1.hom ≫ fZ)) m
        (projectiveBundleOfLines Z N hN r hr hrank).2) =
      invertibleSheafRationalHyperplane P m'' Lz := by
  subst hm
  have h7 := exceptionalFiberModel_hyperplane m' m'' j _ _ Lz rfl h
  exact h7

/-- Over free data: the fibre of the bundle of lines over a point is a complex projective space,
compatibly with the hyperplane classes. -/
private theorem exceptionalFiberModel_linesPoint {Z : Scheme.{0}}
    (fZ : Z ⟶ Spec (CommRingCat.of ℂ)) (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N) (n k : ℕ) (hr : 1 ≤ k + 2)
    (hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅
        SheafOfModules.free (ULift.{0} (Fin (k + 2)))))
    [hqc : SheafOfModules.IsQuasicoherent (SheafOfModules.dual N)]
    (h1 : SmoothOfRelativeDimension (n + (k + 2) - 1)
      (Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ)).hom)
    (h2 : T2Space (ComplexPoint
      (Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ))))
    (h3 : SecondCountableTopology (ComplexPoint
      (Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ))))
    (h4 : SmoothOfRelativeDimension (n + (k + 2 - 1)) (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)).hom)
    (h5 : T2Space (ComplexPoint (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ))))
    (h6 : SecondCountableTopology (ComplexPoint (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ))))
    (z : ComplexPoint (Over.mk fZ))
    (Nz : (Spec (CommRingCat.of ℂ)).Modules)
    (hNz : Scheme.Modules.isFiniteLocallyFree _ Nz)
    (hfree : Nonempty (Nz ≅ SheafOfModules.free (Fin (k + 2))))
    [hqcz : SheafOfModules.IsQuasicoherent (SheafOfModules.dual Nz)]
    (θ : @Scheme.Modules.projectiveBundle _ (SheafOfModules.dual Nz) hqcz ≅
      Limits.pullback (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N)) z.left)
    (hθ : θ.hom ≫ Limits.pullback.snd (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N)) z.left =
      @Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)
    (h7 : SmoothOfRelativeDimension (k + 2 - 1) (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)).hom)
    (h8 : T2Space (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz))))
    (h9 : SecondCountableTopology (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz))))
    (j : (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)) ⟶ (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))
    (hj : j.left = θ.hom ≫ Limits.pullback.fst (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N)) z.left)
    (h : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom (Point.continuousMap j)) 2).hom
        ((integralCoefficientMap (TopCat.of (ComplexPoint (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)))) 2).hom
            (algebraicLineBundleFirstChernClass (Over.mk (Scheme.Modules.projectiveBundleπ (SheafOfModules.dual N) ≫ fZ)) (n + (k + 2 - 1))
              (HodgeAtoms.Stack.schemeTautologicalO1 (HodgeAtoms.Stack.dualQuasicoherent
                (⟨N, hN⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)))))) =
      (integralCoefficientMap (TopCat.of (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)))) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)))) 2).hom
          (algebraicLineBundleFirstChernClass (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)) (k + 2 - 1)
            (HodgeAtoms.Stack.schemeTautologicalO1
              (HodgeAtoms.Stack.dualQuasicoherent
                (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
                  (Spec (CommRingCat.of ℂ)))))))) :
    ∃ e : TauCeti.ComplexProjectiveSpace (k + 2 - 1) ≃ₜ
        {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk (projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom rfl) x = z},
      let Dz : TopCat.{0} := TopCat.of {x : ComplexPoint (Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ)) // Point.continuousMap (Over.homMk (projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom rfl) x = z}
      let YDunpack : Over (Spec (CommRingCat.of ℂ)) := Over.mk ((projectiveBundleOfLines Z N hN (k + 2) hr hrank).1.hom ≫ fZ)
      let p := invertibleSheafRationalHyperplane YDunpack (n + (k + 2) - 1) (projectiveBundleOfLines Z N hN (k + 2) hr hrank).2
      let pz : Dz.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) 2).hom p
      let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (k + 2 - 1))
      let hcp := projectiveSpaceRationalHyperplane (k + 2 - 1)
      let eTop : Xcp ⟶ Dz := TopCat.ofHom ⟨e, e.continuous⟩
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        eTop 2).hom pz = hcp := by
  have : SmoothOfRelativeDimension (k + 1)
      (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) hqcz)).hom := h7
  have h10 := exceptionalFiberModel_linesBundle fZ N hN (k + 2) hr hrank (n + (k + 2) - 1)
    (n + (k + 2 - 1)) (k + 1) (by omega) j _ h
  exact @exceptionalFiberModel_point (Over.mk fZ) (SheafOfModules.dual N) hqc z k Nz hNz hfree
    hqcz θ hθ h7 h8 h9 h5 _ j hj h10

/-- A fibre chart carrying the relative hyperplane class to the standard one. -/
theorem linesFiberModel {Z : Scheme.{0}} (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    [Smooth fZ] [IsProjective fZ] (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N) (n r : ℕ)
    [SmoothOfRelativeDimension n fZ] (hr : 2 ≤ r)
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (Fin r)))
    (hrank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty
      ((Scheme.Modules.restrictFunctor U.ι).obj N ≅ SheafOfModules.free (ULift.{0} (Fin r))))
    (hconst : ∀ x : Z, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨N, hN⟩ x = r)
    (z : ComplexPoint (Over.mk fZ)) :
    let B := projectiveBundleOfLines Z N hN r (by omega) hrank
    let D := Over.mk (B.1.hom ≫ fZ)
    ∀ [habs : SmoothOfRelativeDimension (n + (r - 1)) D.hom]
      [ht2 : T2Space (ComplexPoint D)] [hsc : SecondCountableTopology (ComplexPoint D)],
    let π : D ⟶ Over.mk fZ := Over.homMk B.1.hom rfl
    let P := {x : ComplexPoint D // Point.continuousMap π x = z}
    let p := invertibleSheafRationalHyperplane D (n + (r - 1)) B.2
    ∃ e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ P,
      let i : TopCat.of P ⟶ TopCat.of (ComplexPoint D) :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      let eTop : TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1)) ⟶ TopCat.of P :=
        TopCat.ofHom ⟨e, e.continuous⟩
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
        eTop 2).hom ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) i 2).hom p) = projectiveSpaceRationalHyperplane (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  intro B D habs ht2 hsc
  let V : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z := ⟨N, hN⟩
  have hfree : Nonempty ((Scheme.Modules.pullback z.left).obj N ≅
      SheafOfModules.free (Fin (k + 2))) := by
    have : Finite (MaximalSpectrum (CommRingCat.of ℂ)) := by
      refine Finite.of_equiv Unit
        { toFun := fun _ => ⟨⊥, Ideal.bot_isMaximal⟩
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun P => MaximalSpectrum.ext ?_ }
      exact (Ideal.eq_bot_of_prime (I := P.asIdeal) (h := P.isMaximal.isPrime)).symm
    let Vz := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback z.left).obj V
    have hrz : ∀ x, Vz.rank x = k + 2 := fun x =>
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply z.left V x).trans
        (hconst _)
    obtain ⟨e⟩ := Vz.nonempty_iso_free_of_finite_maximalSpectrum hrz
    have he := (Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ))).ι.mapIso e
    have hp := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackCompιIso z.left).app V
    exact ⟨hp.symm ≪≫ he ≪≫ eqToIso
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free_obj
        (X := Spec (CommRingCat.of ℂ)) (I := ULift.{0} (Fin (k + 2)))) ≪≫
        SheafOfModules.freeCongr Equiv.ulift⟩
  obtain ⟨hθ, hsmD, hsmP, ht2D, hscD, ht2P, hscP, _, hQ⟩ :=
    linesFiberIdentification Z n (k + 2) fZ (by omega) N hN hRank z
  have hqc : SheafOfModules.IsQuasicoherent
      (SheafOfModules.dual N) :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨N, hN⟩ :
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)).property
  have hNz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ))
      ((Scheme.Modules.pullback z.left).obj N) :=
    ⟨@Scheme.Modules.isLocallyFree_pullback _ _ z.left N hN.1,
      @Scheme.Modules.isFinitePresentation_pullback _ _ z.left
        N hN.2⟩
  have hqcz : SheafOfModules.IsQuasicoherent (SheafOfModules.dual
      ((Scheme.Modules.pullback z.left).obj N)) :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨_, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
        (Spec (CommRingCat.of ℂ)))).property
  exact @exceptionalFiberModel_linesPoint Z fZ N hN n k
    (by omega) hrank
    hqc habs ht2 hsc hsmD ht2D hscD z
    ((Scheme.Modules.pullback z.left).obj N) hNz hfree hqcz
    _ hθ hsmP ht2P hscP _ rfl hQ

/-- Every fibre of the bundle of lines is a complex projective space, compatibly with the
hyperplane class. -/
private theorem exceptionalFiberModelFiber_holds
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z)
    (hN : Scheme.Modules.isFiniteLocallyFree Z (SheafOfModules.dual i.conormal.obj)) (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj (SheafOfModules.dual i.conormal.obj) ≅ SheafOfModules.free (Fin r)))
    (hrel : SmoothOfRelativeDimension (r - 1) ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom))
    (habs : SmoothOfRelativeDimension (n + r - 1) ((Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom))
    (ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))))
    (hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)))) :
    ExceptionalFiberModelFiber X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel habs ht2 hsc := by
  refine exceptionalFiberModelFiber_of_forall X Z i n r fX fZ hcomp hr hXdim hZdim
    hN hRank hrel habs ht2 hsc ?_
  intro z
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  haveI : QuasiCompact fZ := by
    rw [← hcomp]
    infer_instance
  obtain ⟨_, _, hfree, hθ, hsmD, hsmP, ht2D, hscD, ht2P, hscP, _, hQ⟩ :=
    fiber_identification X Z i n (k + 2) fX fZ hcomp (by omega) hXdim hZdim z
  have hqc : SheafOfModules.IsQuasicoherent
      (SheafOfModules.dual (SheafOfModules.dual i.conormal.obj)) :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨SheafOfModules.dual i.conormal.obj, hN⟩ :
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)).property
  have hNz : Scheme.Modules.isFiniteLocallyFree (Spec (CommRingCat.of ℂ))
      ((Scheme.Modules.pullback z.left).obj (SheafOfModules.dual i.conormal.obj)) :=
    ⟨@Scheme.Modules.isLocallyFree_pullback _ _ z.left (SheafOfModules.dual i.conormal.obj) hN.1,
      @Scheme.Modules.isFinitePresentation_pullback _ _ z.left
        (SheafOfModules.dual i.conormal.obj) hN.2⟩
  have hqcz : SheafOfModules.IsQuasicoherent (SheafOfModules.dual
      ((Scheme.Modules.pullback z.left).obj (SheafOfModules.dual i.conormal.obj))) :=
    (HodgeAtoms.Stack.dualQuasicoherent
      (⟨_, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
        (Spec (CommRingCat.of ℂ)))).property
  exact @exceptionalFiberModel_linesPoint Z fZ (SheafOfModules.dual i.conormal.obj) hN n k
    (by omega) (fun w => by
      obtain ⟨U, hzU, hIso⟩ := hRank w
      exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
    hqc habs ht2 hsc hsmD ht2D hscD z
    ((Scheme.Modules.pullback z.left).obj (SheafOfModules.dual i.conormal.obj)) hNz hfree hqcz
    _ hθ hsmP ht2P hscP _ rfl hQ

/-- The analytic exceptional projective bundle satisfies the standard complex-projective-space
model condition on each fiber, compatibly with the relative hyperplane class. -/
@[blueprint "exceptional_fiber_complex_model"]
theorem exceptionalFiberComplexModel
    (X Z : Scheme.{0}) (i : Z ⟶ X) (n r : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of ℂ)) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (hcomp : i ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth fX] [IsProjective fX]
    [Smooth fZ] [IsClosedImmersion i]
    (hr : 2 ≤ r) (hXdim : TauCeti.IsPureDimensional (n + r) X)
    (hZdim : TauCeti.IsPureDimensional n Z) :
    ExceptionalFiberComplexModelSpec X Z i n r fX fZ hcomp hr hXdim hZdim := by
  obtain ⟨hN, hRank⟩ :=
    exceptionalFiberComplexModelNormalFrames X Z i n r fX fZ hcomp hr hXdim hZdim
  have hrel := exceptionalFiberModelBundle_smooth X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank
  have habs : SmoothOfRelativeDimension (n + r - 1) (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom :=
    exceptional_hyperplane_smooth X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank
  have hproj := exceptionalFiberModelBundle_projective X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank
  have ht2 : T2Space (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))) := by
    haveI : IsProjective ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ) := hproj
    haveI : IsSeparated (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom :=
      inferInstanceAs (IsSeparated ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))
    exact separated_analytic_points_t2 (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))
  have hsc : SecondCountableTopology (ComplexPoint (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ))) := by
    letI : IsProjective (Over.mk ((projectiveBundleOfLines Z (SheafOfModules.dual i.conormal.obj) hN r (by omega) (fun w => by obtain ⟨U, hzU, hIso⟩ := hRank w; exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom ≫ fZ)).hom := hproj
    exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable _
  refine exceptionalFiberComplexModelSpec_of_rest X Z i n r fX fZ hcomp hr hXdim hZdim
    hN hRank ?_
  refine exceptionalFiberModelRest_of_data X Z i n r fX fZ hcomp hr hXdim hZdim
    hN hRank hrel habs ht2 hsc ?_
  exact exceptionalFiberModelFiber_holds X Z i n r fX fZ hcomp hr hXdim hZdim hN hRank hrel
    habs ht2 hsc

end HodgeAtoms
