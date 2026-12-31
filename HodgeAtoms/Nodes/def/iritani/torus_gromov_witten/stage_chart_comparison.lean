module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.change.borel_approximation_perm.homotopic_id
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular

attribute [local instance high] SubMulAction.mulAction

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- When two coordinate charts on `U` differ by a coordinate permutation `σ`, the corresponding
base homeomorphisms `eB₁, eB₂` differ by `borelApproximationPerm PUnit s σ`. -/
theorem borelAssociatedBundleChart_eB_comp_perm {s : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (b : ComplexPoint B) :
    eB₂ b = borelApproximationPerm PUnit.{1} s σ (eB₁ b) := by
  have hrep : ∃ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p : PUnit.{1}),
      eB₁ b = TauCeti.BalancedProduct.mk ℂˣ v p :=
    TauCeti.BalancedProduct.ind (fun v p => ⟨v, p, rfl⟩) (eB₁ b)
  obtain ⟨v, p, hv⟩ := hrep
  cases p
  let u := coordinates₁.symm v
  have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₁).2 u
  have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₂).2 u
  have hb : Point.map π u = b := by
    apply eB₁.injective
    rw [h1.1, hv, show coordinates₁ u = v from coordinates₁.apply_symm_apply v]
  rw [← hb, h1.1, h2.1, borelApproximationPerm_mk]
  congr 1
  exact Subtype.ext (funext fun j => hσ u j)

/-- When two algebraic associated bundles are intertwined by `φ : Y₁ ⟶ Y₂` over `B` and their
coordinate charts on `U` differ by a permutation `σ`, the bundle homeomorphisms `eY₁, eY₂` differ
by `borelApproximationPerm (ComplexPoint X) s σ`. -/
theorem borelAssociatedBundleChart_eY_comp_perm {s : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (φ : Y₁ ⟶ Y₂) (hφ : cover₁ ≫ (Over.map B.hom).map φ = cover₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (y : ComplexPoint ((Over.map B.hom).obj Y₁)) :
    eY₂ (Point.map ((Over.map B.hom).map φ) y) =
      borelApproximationPerm (ComplexPoint X) s σ (eY₁ y) := by
  obtain ⟨u, x, rfl⟩ := BorelAssociatedBundleChart.cover_surjective h₁ y
  have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₁).2 u
  have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp h₂).2 u
  rw [← Point.map_comp_apply cover₁ ((Over.map B.hom).map φ), hφ, h1.2 x, h2.2 x,
    borelApproximationPerm_mk]
  congr 1
  exact Subtype.ext (funext fun j => hσ u j)

/-- Under a morphism `φ : Y₁ ⟶ Y₂` of associated bundles over `B` whose coordinate charts differ by
a permutation `σ`, the analytic base projection intertwines via `borelApproximationPerm PUnit s σ`. -/
theorem geometricBorelEvaluationProjections_fst_comp_perm {s n : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (φ : Y₁ ⟶ Y₂) (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j)) :
    complexAnalytification.map ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ)) ≫
        (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1 =
      (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1 ≫
        borelApproximationPerm PUnit s σ := by
  ext x
  let x' : ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)) := x
  change (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1
      (Point.map ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ)) x') =
    borelApproximationPerm PUnit s σ
      ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1 x')
  rw [geometricBorelEvaluationProjections_fst_apply,
    geometricBorelEvaluationProjections_fst_apply,
    borelAssociatedBundleChart_eB_comp_perm h₁ h₂ σ hσ]
  congr 1
  have hB : (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ) ≫
      (Over.homMk (∏ᶜ fun _ : Fin n => Y₂).hom rfl :
        (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂) ⟶ B) =
      Over.homMk (∏ᶜ fun _ : Fin n => Y₁).hom rfl := by
    apply Over.OverMorphism.ext
    exact Over.w (Limits.Pi.map fun _ : Fin n => φ)
  rw [← Point.map_comp_apply, hB]

/-- Under a morphism `φ : Y₁ ⟶ Y₂` of associated bundles over `B` whose coordinate charts differ by
a permutation `σ`, each marked evaluation projection intertwines via
`borelApproximationPerm (ComplexPoint X) s σ`. -/
theorem geometricBorelEvaluationProjections_snd_comp_perm {s n : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (φ : Y₁ ⟶ Y₂) (hφ : cover₁ ≫ (Over.map B.hom).map φ = cover₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    (i : Fin n) :
    complexAnalytification.map ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ)) ≫
        (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i =
      (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i ≫
        borelApproximationPerm (ComplexPoint X) s σ := by
  ext x
  let x' : ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)) := x
  change (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i
      (Point.map ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ)) x') =
    borelApproximationPerm (ComplexPoint X) s σ
      ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i x')
  rw [geometricBorelEvaluationProjections_snd_apply,
    geometricBorelEvaluationProjections_snd_apply]
  have hπ : (Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ) ≫
      (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y₂) i) =
      (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y₁) i) ≫ (Over.map B.hom).map φ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Limits.Pi.map_π]
  rw [← Point.map_comp_apply, hπ, Point.map_comp_apply]
  exact borelAssociatedBundleChart_eY_comp_perm h₁ h₂ φ hφ σ hσ _

/-- Pushing forward a homology class along an intertwining morphism `φ : Y₁ ⟶ Y₂` of associated
bundles preserves the virtual Borel pushforward of any product of pulled-back insertions, even when
the coordinate charts differ by a permutation `σ` and the manifold charts/orientations differ. -/
theorem virtualBorelPushforward_associatedBundle_eq {s n v : ℕ} {U X B : Over S}
    [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    {Y₁ Y₂ : Over B.left} {π : U ⟶ B}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (h₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (h₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (φ : Y₁ ⟶ Y₂) (hφ : cover₁ ≫ (Over.map B.hom).map φ = cover₂)
    (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ (u : ComplexPoint U) (j : Fin (s + 1)),
      (coordinates₂ u).val j = (coordinates₁ u).val (σ j))
    [T2Space (borelApproximation PUnit s)] [CompactSpace (borelApproximation PUnit s)]
    (chart₁ chart₂ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s))
    (o₁ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₁ (2 * s))
    (o₂ : @TauCeti.HomologicalOrientation (borelApproximation PUnit s) (Fin (2 * s) → ℝ)
      _ _ _ _ _ chart₂ (2 * s))
    (ho₁ : @BorelStageComplexOrientation s _ _ chart₁ o₁)
    (ho₂ : @BorelStageComplexOrientation s _ _ chart₂ o₂)
    (z : Homology ℂ
      (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁)))) v)
    (gamma : Fin n → OrdinaryCohomologyRing (borelApproximation (ComplexPoint X) s) ℂ) :
    let φP : TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁))) ⟶
        TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂))) :=
      complexAnalytification.map
        ((Over.map B.hom).map (Limits.Pi.map fun _ : Fin n => φ))
    @virtualBorelPushforward ℂ _
        (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₂))))
        (borelApproximation PUnit s) _ _ (2 * s) v chart₂ _ o₂
        (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1
        (homologyMap ℂ v φP z)
        ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod) =
      @virtualBorelPushforward ℂ _
        (TopCat.of (ComplexPoint ((Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y₁))))
        (borelApproximation PUnit s) _ _ (2 * s) v chart₁ _ o₁
        (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1
        z
        ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod) := by
  intro φP
  let _ : ChartedSpace (Fin (2 * s) → ℝ) (borelApproximation PUnit s) := chart₂
  rw [virtualBorelPushforward_homologyMap (2 * s) v o₂
    φP (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1 z]
  have hIns : ordinaryCohomologyPullback ℂ φP.hom
      ((List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)).prod) =
      (List.ofFn fun i => ordinaryCohomologyPullback ℂ
        ((geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i).hom (gamma i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    change ordinaryCohomologyPullback ℂ φP.hom
        (ordinaryCohomologyPullback ℂ
          ((geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i).hom (gamma i)) = _
    have hSnd : φP ≫ (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).2 i =
        (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).2 i ≫
          borelApproximationPerm (ComplexPoint X) s σ :=
      geometricBorelEvaluationProjections_snd_comp_perm h₁ h₂ φ hφ σ hσ i
    rw [← ordinaryCohomologyPullback_comp_stage, hSnd,
      ordinaryCohomologyPullback_comp_stage,
      borelApproximationPerm_ordinaryCohomologyPullback]
  have hFst : φP ≫ (geometricBorelEvaluationProjections s n B Y₂ eB₂ eY₂).1 =
      (geometricBorelEvaluationProjections s n B Y₁ eB₁ eY₁).1 ≫
        borelApproximationPerm PUnit s σ :=
    geometricBorelEvaluationProjections_fst_comp_perm h₁ h₂ φ σ hσ
  rw [hIns, hFst, virtualBorelPushforward_comp_borelApproximationPerm ℂ s v o₂]
  exact (virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s v chart₁ chart₂ o₁ o₂
    ho₁ ho₂ _ z _).symm

end HodgeAtoms
