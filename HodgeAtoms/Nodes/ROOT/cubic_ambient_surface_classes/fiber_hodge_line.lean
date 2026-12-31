module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_embedding
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_hodge_of_hodge_piece
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.line_criterion

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff TensorProduct MonoidalCategory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option maxRecDepth 4096 in
open scoped Classical in
/-- If every rational degree-four Hodge class of the cubic hypersurface of `F` is a multiple of
the hyperplane square, then the same holds on the fiber of the universal family over `[F]`. -/
@[blueprint "cubic_fiber_hodge_line"]
theorem cubicFiber_mem_span_of_hodgeLine
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι))
    (hline : cubicHodgeClassesInHyperplaneSquareLine F hF hhom hsmooth) :
    let X := cubicFiberX b
    let geometry := cubicFiberGeometry b
    letI : IsClosedImmersion (cubicFiberEmbedding b).left :=
      (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
    letI : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
    letI : IsLocallyNoetherian X.left := geometry.2.2.2.1
    letI : IsProjective X.hom := geometry.2.2.2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
    letI : Smooth X.hom := geometry.2.2.2.2.2.2.1
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
      openParacompactSpace X
    let T := TopCat.of (ComplexPoint X)
    ∀ (c : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4),
      fieldToDeRhamCohomologyLinear ℚ X 4
          ((rationalCohomologyLinearEquivSingularCohomology X 4).symm
            ((cochainModelComparison ℚ T 4).inv c)) ∈ hodgePiece X 2 2 4 →
        c ∈ Submodule.span ℚ
          {(singularCohomologyCupPower T (hyperplaneClass X (cubicFiberEmbedding b))).1 2} := by
  intro X geometry T c hc
  -- instances on the fiber
  have : IsClosedImmersion (cubicFiberEmbedding b).left :=
    (cubicFiberEmbedding_left b).symm ▸ geometry.2.1
  have : AlgebraicGeometry.IsIntegral X.left := geometry.2.2.1
  have : IsLocallyNoetherian X.left := geometry.2.2.2.1
  have : IsProjective X.hom := geometry.2.2.2.2.1
  have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := geometry.2.2.2.2.2.1
  have : Smooth X.hom := geometry.2.2.2.2.2.2.1
  have : SmoothOfRelativeDimension 4 X.hom := geometry.2.2.2.2.2.2.2
  have : ∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U :=
    openParacompactSpace X
  have hXgeo := analytic_manifold_orientation_fundamental_class 4 X
  have : CompactSpace (ComplexPoint X) := hXgeo.1.1
  have : T2Space (ComplexPoint X) := separated_analytic_points_t2 X
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint X) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X))
  -- instances on the hypersurface
  let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  have : Smooth Y.hom := hsmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  have hYgeo := analytic_manifold_orientation_fundamental_class 4 Y
  have : CompactSpace (ComplexPoint Y) := hYgeo.1.1
  have : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars_of_ne_zero ∞ (by simp)
      (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint Y))
  -- the isomorphism between the fiber and the hypersurface
  obtain ⟨e, φ, η, ψ, ψ₀, hd, -, hφι, -, -, -, -, -, -, -, hrest⟩ :=
    cubicFourfold_analytic_transport F hF hhom hsmooth b hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hhyp, -⟩ := hrest
  let r : T ⟶ TopCat.of (ComplexPoint Y) := TopCat.ofHom (Point.continuousMap φ.hom)
  let s : TopCat.of (ComplexPoint Y) ⟶ T := TopCat.ofHom (Point.continuousMap φ.inv)
  have hrs : r ≫ s = 𝟙 _ := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply Over.OverMorphism.ext
    show (x.left ≫ φ.hom.left) ≫ φ.inv.left = x.left
    exact (Category.assoc _ _ _).trans
      ((congrArg (x.left ≫ ·) (congrArg Over.Hom.left φ.hom_inv_id)).trans (Category.comp_id _))
  let c' := (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
    (M := ModuleCat.of ℚ ℚ) s 4).hom c
  have hback : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) r 4).hom c' = c := by
    have h := congrArg (fun q => q.hom c) (TopCat.singularCohomologyMap_comp
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) r s 4)
    rw [hrs, TopCat.singularCohomologyMap_id] at h
    exact h.symm
  have hX := rationalToComplexCohomology_mem_of_mem_hodgePiece X c hc
  have hY : rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 4 c' ∈
      (deRhamClass (E := Fin 4 → ℂ) (ComplexPoint Y)).2 2 2 := by
    rw [← rationalToComplexCohomology_naturality]
    exact holomorphic_pullback_mem_deRhamHodge Y X 4 4 φ.inv 2 2 _ hX
  let iY : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom)
      (cubicHypersurfaceInclusion_comp_structure F hF hhom)
  have : IsClosedImmersion iY.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let P := hyperplaneClass Y iY
  have hspan : c' ∈ Submodule.span ℚ
      {(singularCohomologyCupPower (TopCat.of (ComplexPoint Y)) P).1 2} := by
    rw [rationalToComplexCohomology_apply] at hY
    exact hline hY
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hspan
  rw [← hback, ← ht, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [one_smul, singularCohomologyCupPower_two, singularCohomologyCupPower_two, ← hhyp]
  exact TopCat.singularCup_naturality r ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl _ _

end HodgeAtoms
