module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.pushforward_base_change
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_chart_smul
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.external_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.psi_zero.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.zero_class.api

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms
local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "H_ℚ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)
local notation "capℚ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℚ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℚ (Iso.inv (λ_ (ModuleCat.of ℚ ℚ))) (Iso.hom (λ_ (ModuleCat.of ℚ ℚ))) p q n h u)

/-- Restriction of a single evaluation integral for arbitrary base and
insertion maps with compatible classes, including simultaneous vanishing. -/
theorem stageEvaluationCycle_restrict_of_classes_map
    {Y Y' : TopCat.{0}}
    {B B' : TopCat.{0}} {C C' : Type*} {s t n : ℕ}
    (A : FiniteBorelDescendantStage C n s (2 * s) Y B)
    (A' : FiniteBorelDescendantStage C' n t (2 * t) Y' B')
    (a : C) (a' : C') (k : Fin n → ℕ) (r r' : ℕ)
    (hr : (stageCappedCycle A a k).1 = (r : ℤ)) (hr' : (stageCappedCycle A' a' k).1 = (r' : ℤ))
    (f : TopCat.of (ComplexPoint A.P) ⟶ TopCat.of (ComplexPoint A'.P))
    (i : B ⟶ B') (hinj : ∀ l, Function.Injective (homologyMap ℂ l i))
    (hc : f ≫ A'.p = A.p ≫ i)
    (g : Y ⟶ Y') (hsq : ∀ i, f ≫ A'.pr i = A.pr i ≫ g)
    (x : Fin n → OrdinaryCohomologyRing Y' ℂ) (y : Fin n → OrdinaryCohomologyRing Y ℂ)
    (hy : ∀ j, ordinaryCohomologyPullback ℂ g.hom (x j) = y j) (q : ℕ) :
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (MonoidalCategory.tensorLeft (𝟙_ (ModuleCat ℂ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (MonoidalCategory.leftUnitorNatIso (ModuleCat ℂ)).symm
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (MonoidalCategory.tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (MonoidalCategory.leftUnitorNatIso (ModuleCat ℚ)).symm
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    let z := stageEvaluationCycle A a k r hr
    let z' := stageEvaluationCycle A' a' k r' hr'
    (z = 0 ∧ z' = 0 ∨
      ∃ (m m' d : ℕ) (hm : 2 * d + 2 * m = 2 * m') (hb : 2 * d + 2 * s = 2 * t)
        (fP : Homology ℚ (TopCat.of (ComplexPoint A.P)) (2 * m))
        (fP' : Homology ℚ (TopCat.of (ComplexPoint A'.P)) (2 * m'))
        (w : H_ℂ[2 * d](B'))
        (c : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
        (u : H_ℚ[2 * c](TopCat.of (ComplexPoint A'.P))),
        capℂ _ _ _ _ hb w (coefficientFundamentalClass ℂ (2 * t) B' A'.orientation) =
          homologyMap ℂ (2 * s) i (coefficientFundamentalClass ℂ (2 * s) B A.orientation) ∧
        capℂ _ _ _ _ hm (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (2 * d)).map A'.p.op).hom w) (qToCHomology _ _ fP') =
          homologyMap ℂ (2 * m) f (qToCHomology _ _ fP) ∧
        z = capℚ _ _ _ _ h (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (2 * c)).map f.op).hom u) fP ∧
        z' = capℚ _ _ _ _ h' u fP') →
    cohomologyMap ℂ q i (virtualBorelPushforward ℂ (2 * t) (2 * r') A'.orientation A'.p
      (qToCHomology _ _ z') (externalCupProduct ℂ n A'.pr x) q) =
    virtualBorelPushforward ℂ (2 * s) (2 * r) A.orientation A.p (qToCHomology _ _ z)
      (externalCupProduct ℂ n A.pr y) q := by
  let := A.hausdorff
  let := A.charts
  let := A.compact
  let := A'.hausdorff
  let := A'.charts
  let := A'.compact
  intro z z' hz
  rcases hz with ⟨ha, ha'⟩ | ⟨m, m', d, hm, hb, P, P', w, c, h, h', u, hw, hw', ha, ha'⟩
  · erw [ha, ha', qToCHomology_zero, qToCHomology_zero, virtualBorelPushforward_zero_class,
      virtualBorelPushforward_zero_class, DirectSum.zero_apply, map_zero, DirectSum.zero_apply]
  rw [ha, ha', virtualBorelPushforward_restrict_of_classes m m' _ _ d A.orientation A'.orientation
    f i A.p A'.p hc hm hb P P' w hw hw' hinj c r r' h h' u]
  rw [externalCupProduct_restrict_of_square f (fun _ => g) A.pr A'.pr hsq y x hy]

/-- Restriction of one evaluation integral, allowing a fixed translation in the
insertion square and simultaneous vanishing above the dimension of the powers. -/
theorem stageEvaluationCycle_restrict_of_classes
    {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    {B B' : TopCat.{0}} {C C' : Type*} {s t n : ℕ} (hst : s ≤ t)
    (A : FiniteBorelDescendantStage C n s (2 * s) (borelApproximation Z s) B)
    (A' : FiniteBorelDescendantStage C' n t (2 * t) (borelApproximation Z t) B')
    (a : C) (a' : C') (k : Fin n → ℕ) (r r' : ℕ)
    (hr : (stageCappedCycle A a k).1 = (r : ℤ)) (hr' : (stageCappedCycle A' a' k).1 = (r' : ℤ))
    (f : TopCat.of (ComplexPoint A.P) ⟶ TopCat.of (ComplexPoint A'.P))
    (i : B ⟶ B') (hinj : ∀ l, Function.Injective (homologyMap ℂ l i))
    (hc : f ≫ A'.p = A.p ≫ i)
    (g : ℂˣ) (hsq : ∀ i, f ≫ A'.pr i = A.pr i ≫ borelApproximationSmul Z s g ≫ finiteModelInclusion Z s t hst)
    (x : Fin n → OrdinaryCohomologyRing (borelApproximation Z t) ℂ) (q : ℕ) :
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (MonoidalCategory.tensorLeft (𝟙_ (ModuleCat ℂ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (MonoidalCategory.leftUnitorNatIso (ModuleCat ℂ)).symm
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (MonoidalCategory.tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (MonoidalCategory.leftUnitorNatIso (ModuleCat ℚ)).symm
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    let z := stageEvaluationCycle A a k r hr
    let z' := stageEvaluationCycle A' a' k r' hr'
    (z = 0 ∧ z' = 0 ∨
      ∃ (m m' d : ℕ) (hm : 2 * d + 2 * m = 2 * m') (hb : 2 * d + 2 * s = 2 * t)
        (fP : Homology ℚ (TopCat.of (ComplexPoint A.P)) (2 * m))
        (fP' : Homology ℚ (TopCat.of (ComplexPoint A'.P)) (2 * m'))
        (w : H_ℂ[2 * d](B'))
        (c : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
        (u : H_ℚ[2 * c](TopCat.of (ComplexPoint A'.P))),
        capℂ _ _ _ _ hb w (coefficientFundamentalClass ℂ (2 * t) B' A'.orientation) =
          homologyMap ℂ (2 * s) i (coefficientFundamentalClass ℂ (2 * s) B A.orientation) ∧
        capℂ _ _ _ _ hm (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (2 * d)).map A'.p.op).hom w) (qToCHomology _ _ fP') =
          homologyMap ℂ (2 * m) f (qToCHomology _ _ fP) ∧
        z = capℚ _ _ _ _ h (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) (2 * c)).map f.op).hom u) fP ∧
        z' = capℚ _ _ _ _ h' u fP') →
    cohomologyMap ℂ q i (virtualBorelPushforward ℂ (2 * t) (2 * r') A'.orientation A'.p
      (qToCHomology _ _ z') (externalCupProduct ℂ n A'.pr x) q) =
    virtualBorelPushforward ℂ (2 * s) (2 * r) A.orientation A.p (qToCHomology _ _ z)
      (externalCupProduct ℂ n A.pr (fun j => ordinaryCohomologyPullback ℂ
        (finiteModelInclusion Z s t hst).hom (x j))) q := by
  exact stageEvaluationCycle_restrict_of_classes_map A A' a a' k r r' hr hr' f i hinj hc
    (borelApproximationSmul Z s g ≫ finiteModelInclusion Z s t hst) hsq x _
    (fun j => by rw [ordinaryCohomologyPullback_comp_stage,
      borelApproximationSmul_ordinaryCohomologyPullback]) q

end HodgeAtoms
