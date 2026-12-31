module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open scoped ENat

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the comparison along the identifications of both evaluation
products and the marked orientation of the larger stage. -/
theorem IsPrimaryCartesianComparison.of_chart_maps
    {Y Y' B₀ B₁ : TopCat.{0}}
    {s t n : ℕ}
    (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B₀)
    (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) Y' B₁)
    (i : B₀ ⟶ B₁) (g : Y ⟶ Y')
    (B B' P P' : Over S)
    [AlgebraicGeometry.IsIntegral B.left] [IsLocallyNoetherian B.left] [IsProjective B.hom]
    [LocallyOfFiniteType (B.left ↘ S)] [SmoothOfRelativeDimension s B.hom]
    [AlgebraicGeometry.IsIntegral B'.left] [IsLocallyNoetherian B'.left] [IsProjective B'.hom]
    [LocallyOfFiniteType (B'.left ↘ S)] [SmoothOfRelativeDimension t B'.hom]
    (j : B ⟶ B') [IsClosedImmersion j.left] (f : P ⟶ P') (p : P ⟶ B) (p' : P' ⟶ B')
    (sq : IsPullback f p p' j) (e m m' : ℕ) [SmoothOfRelativeDimension e p'.left]
    [SmoothOfRelativeDimension m P.hom] [SmoothOfRelativeDimension m' P'.hom]
    (hm : s + e = m) (hm' : t + e = m')
    (E : ComplexPoint B ≃ₜ B₀) (E' : ComplexPoint B' ≃ₜ B₁)
    (hj : ∀ y, E' (Point.map j y) = i (E y))
    (hP : A.P = P) (hP' : A'.P = P')
    (hp : HEq A.p (TopCat.ofHom (Point.continuousMap p) ≫ TopCat.ofHom ⟨E, E.continuous⟩))
    (hp' : HEq A'.p (TopCat.ofHom (Point.continuousMap p') ≫ TopCat.ofHom ⟨E', E'.continuous⟩))
    (pr : Fin n → (TopCat.of (ComplexPoint P) ⟶ Y))
    (pr' : Fin n → (TopCat.of (ComplexPoint P') ⟶ Y'))
    (hpr : HEq A.pr pr) (hpr' : HEq A'.pr pr')
    (hsq : ∀ l, TopCat.ofHom (Point.continuousMap f) ≫ pr' l = pr l ≫ g)
    (h : T2Space B₁) (c : CompactSpace B₁) (b : ChartedSpace (Fin (2*t) → ℝ) B₁)
    (o : @TauCeti.HomologicalOrientation B₁ (Fin (2*t) → ℝ) _ h _ _ _ b (2*t))
    (hb : A'.charts = b) (ho : HEq A'.orientation o) :
    let k := fun _ : Fin n => (0 : ℕ)
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    homologyMap ℂ (2 * s) (TopCat.ofHom ⟨E, E.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass s B)) =
      coefficientFundamentalClass ℂ (2 * s) B₀ A.orientation →
    homologyMap ℂ (2 * t) (TopCat.ofHom ⟨E', E'.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass t B')) =
      @coefficientFundamentalClass ℂ _ (2 * t) B₁ _ h b c o →
    (∀ f : A.P ⟶ A'.P,
      TopCat.ofHom (Point.continuousMap f) ≫ A'.p = A.p ≫ i →
      (∀ l, TopCat.ofHom (Point.continuousMap f) ≫ A'.pr l = A.pr l ≫ g) →
      ∀ (sm : SmoothOfRelativeDimension m A.P.hom) (sm' : SmoothOfRelativeDimension m' A'.P.hom),
    (∀ (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
      (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
      (hr' : (stageCappedCycle A' PUnit.unit k).1 = (r' : ℤ)),
      ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
        stageEvaluationCycle A PUnit.unit k r hr =
          ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * c)).hom u)).hom
            (rationalFundamentalClass m A.P) ∧
        stageEvaluationCycle A' PUnit.unit k r' hr' =
          ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
            (rationalFundamentalClass m' A'.P))) → IsPrimaryCartesianComparison A A' i g := by
  intro k h₁ h₂ dual
  subst P P' b
  have ho' := eq_of_heq ho
  subst o
  have hp₁ := eq_of_heq hp
  have hp₂ := eq_of_heq hp'
  rw [← eq_of_heq hpr, ← eq_of_heq hpr'] at hsq
  have hbase : TopCat.ofHom (Point.continuousMap f) ≫ A'.p = A.p ≫ i := by
    rw [hp₁,hp₂]
    ext x
    change E' (Point.map p' (Point.map f x)) = i (E (Point.map p x))
    rw [← Point.map_comp_apply, sq.w, Point.map_comp_apply, hj]
  unfold IsPrimaryCartesianComparison
  exact ⟨B,B',inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    j,inferInstance,f,p,p',sq,e,m,m',inferInstance,inferInstance,inferInstance,hm,hm',
    E,E',hj,hp₁,hp₂,hsq,h₁,h₂,dual f hbase hsq inferInstance inferInstance⟩

end HodgeAtoms
