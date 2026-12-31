module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace HodgeAtoms

open AlgebraicGeometry.ComplexProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency.types false in

/-- For the standard analytic manifold structure on projectivization, an equivalence that agrees with
the canonical homogeneous-coordinate map has holomorphic inverse. -/
@[blueprint "projectivization_to_complex_point_inverse_holomorphic"]
theorem projectivizationToComplexPointInverseHolomorphic (n : ℕ)
    [chart : ChartedSpace (Fin n → ℂ) (Projectivization ℂ (ComplexProjectiveSpace.CoordinateSpace n))]
    (hchart : chart = Projectivization.instChartedSpace (𝕜 := ℂ) (n := n))
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω
      (Projectivization ℂ (ComplexProjectiveSpace.CoordinateSpace n))]
    [SmoothOfRelativeDimension n
      (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))).hom]
    (e : Projectivization ℂ (ComplexProjectiveSpace.CoordinateSpace n) ≃
      ComplexPoint (Over.mk
        (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
    (he : ∀ x, e x = ComplexProjectiveSpace.projectivizationToComplexPoint x) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω e.symm := by
  subst chart
  let X := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
  let p : X.left ⟶ Proj (UniversalGrading n) :=
    Limits.pullback.snd (Limits.terminal.from (Spec ↧ℂ))
      (Limits.terminal.from (Proj (UniversalGrading n)))
  intro x
  have hx : p (Point.underlying x) ∈ (⊤ : (Proj (UniversalGrading n)).Opens) := trivial
  rw [← iSup_coordinateBasicOpen_eq_top n, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  let U := Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i)
  let V := p ⁻¹ᵁ U
  let W := Point.overOpen (X := X) V
  have hxW : x ∈ W := hi
  let S := Proj.awayToSection (UniversalGrading n) (MvPolynomial.X i)
  let F : ComplexPoint X → CoordinateSpace n := fun y j =>
    Point.evaluate V (p.app U (S (chartCoordinate i j))) y
  apply Projectivization.contMDiffAt_of_eventually_eq_mk (F := F)
  · rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let c := ComplexPoint.localChart X n x
    have hxc : x ∈ c.source := ComplexPoint.mem_localChart_source X n x
    have hxc' : c.symm (c x) ∈ W := by rwa [c.left_inv hxc]
    exact (AnalyticAt.pi fun j => ComplexPoint.analyticAt_localChart_symm_evaluate
      X n x (c.map_source hxc) V (p.app U (S (chartCoordinate i j))) hxc').contDiffAt
  filter_upwards [(Point.isOpen_overOpen (X := X) V).mem_nhds hxW] with y hy
  let a := Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  letI : IsOpenImmersion a := Proj.instIsOpenImmersionAwayι (UniversalGrading n)
    (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  let q : Spec ↧ℂ ⟶ Proj (UniversalGrading n) := y.left ≫ p
  have hq : Set.range q ⊆ Set.range a := by
    change Set.range q ⊆ a.opensRange
    dsimp only [a]
    rw [Proj.opensRange_awayι]
    rintro _ ⟨z, rfl⟩
    obtain rfl := Subsingleton.elim z (IsLocalRing.closedPoint ℂ)
    exact hy
  let l := IsOpenImmersion.lift a q hq
  let φ := (Spec.preimage l).hom
  have hl : l ≫ a = q := IsOpenImmersion.lift_fac a q hq
  have hF : F y = vectorOfAwayRingHom i φ := by
    funext j
    rw [vectorOfAwayRingHom_apply]
    change Point.evaluate V (p.app U (S (chartCoordinate i j))) y =
      (Spec.preimage l).hom (chartCoordinate i j)
    have ht : ⊤ ≤ y.left ⁻¹ᵁ V :=
      (Scheme.preimage_eq_top_of_closedPoint_mem y.left hy).ge
    have ha : ⊤ ≤ a ⁻¹ᵁ U :=
      Proj.top_le_awayι_preimage_basicOpen
        (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one
    have hsec : S ≫ p.app U ≫ y.left.appLE V ⊤ ht =
        (Scheme.ΓSpecIso _).inv ≫ l.appTop := by
      have heq := Scheme.Hom.appLE_comp_appLE l a U ⊤ ⊤ ha le_top
      have hl' : p.app U ≫ y.left.appLE V ⊤ ht = a.appLE U ⊤ ha ≫ l.appTop := by
        rw [← Scheme.Hom.comp_appLE y.left p U ⊤ ht]
        have hcongr (f g : Spec ↧ℂ ⟶ Proj (UniversalGrading n)) (h : f = g)
            (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
            f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
          subst g
          rfl
        refine (hcongr q (l ≫ a) hl.symm ht _).trans (heq.symm.trans ?_)
        exact congrArg (a.appLE U ⊤ ha ≫ ·) (Scheme.Hom.appLE_eq_app l (U := ⊤))
      rw [hl', ← Category.assoc]
      exact congrArg (· ≫ l.appTop) (Proj.awayToSection_comp_awayι_appLE
        (𝒜 := UniversalGrading n) (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one)
    have hEval : Point.evaluationHom (X := X) V ⟨y, hy⟩ =
        y.left.appLE V ⊤ ht ≫ (Scheme.ΓSpecIso ↧ℂ).hom := by
      have h := Scheme.germ_stalkClosedPointTo (R := ↧ℂ) (X := X.left) y.left V hy
      rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        Scheme.Hom.app_eq_appLE y.left] at h
      exact h.trans (congrArg (· ≫ (Scheme.ΓSpecIso ↧ℂ).hom)
        (Scheme.Hom.appLE_map (X := Spec ↧ℂ) y.left (U := V) le_rfl
          (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem y.left hy).symm).op.hom))
    rw [specPreimage_apply, ← Point.evaluationHom_apply (X := X) V ⟨y, hy⟩, hEval]
    exact congrArg (Scheme.ΓSpecIso ↧ℂ).hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hsec) (chartCoordinate i j))
  have hn : F y ≠ 0 := hF.trans_ne (vectorOfAwayRingHom_ne_zero i φ)
  refine ⟨hn, (e.symm_apply_eq).mpr ?_⟩
  rw [he, projectivizationToComplexPoint_mk, vectorToComplexPoint.eq_def]
  apply Over.OverMorphism.ext
  change y.left = vectorToProjectiveSpace (F y) hn
  apply Limits.pullback.hom_ext
  · change y.left ≫ X.hom = vectorToProjectiveSpace (F y) hn ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ)
    rw [vectorToProjectiveSpace_toBase]
    exact Over.w y
  · refine Eq.trans ?_ (vectorToProjectiveSpace_toProj (F y) hn).symm
    suffices ∀ v (hv : v ≠ (0 : CoordinateSpace n)), v = vectorOfAwayRingHom i φ →
        q = chartIntegralProj v hv from this (F y) hn hF
    rintro _ hv rfl
    rw [chartIntegralProj_eq_chartIntegralProjAt _ _ i
        ((vectorOfAwayRingHom_self i φ).trans_ne one_ne_zero)]
    rw [chartIntegralProjAt.eq_def, awayCoordinateEvaluation_vectorOfAwayRingHom]
    exact hl.symm.trans (congrArg (· ≫ a) (Spec.map_preimage l).symm)

end HodgeAtoms
