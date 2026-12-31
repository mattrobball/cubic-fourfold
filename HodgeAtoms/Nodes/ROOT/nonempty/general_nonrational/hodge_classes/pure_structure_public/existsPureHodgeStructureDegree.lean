module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Triangulated.Functor

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct ContDiff Manifold

namespace HodgeAtoms


/-- For a smooth connected projective variety, its rational Betti cohomology in degree `2 * p`
admits a unique pure rational Hodge structure whose pieces correspond to the geometric
Hodge components under rational-to-complex coefficient comparison. -/
@[blueprint "pure_hodge_structure_degree"]
theorem existsPureHodgeStructureDegree
    (Y : SmoothProjectiveComplexVariety) (p : ℕ) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HQ : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let component : ∀ r s : ℕ, Submodule ℂ (HC (r + s)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    let W : ℕ → ℕ → Submodule ℂ (HC (2 * p)) := fun a b =>
      if h : a + b = 2 * p then h ▸ component a b else ⊥
    let j : HQ (2 * p) →ₗ[ℚ] HC (2 * p) := (complexCoefficients Y.analyticPoint (2 * p)).1.1
    let hasGeometricPieces (H : HodgeStructure.Pure (HQ (2 * p)) (2 * p)) : Prop :=
      ∀ a b, H.piece a b = (W a b).comap (j.liftBaseChange ℂ)
    ∃ H, hasGeometricPieces H ∧ ∀ Q, hasGeometricPieces Q → Q = H := by
  intro d
  let hsm : SmoothOfRelativeDimension d Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  intro T HQ HC
  let hQ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let hman : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  intro component W j hasGeometricPieces
  have hproj := complexPoint_projective_embedding Y.over d
  obtain ⟨hint, -, hsym⟩ :=
    hodgeDecomposition (E := Fin d → ℂ) Y.analyticPoint (2 * p) hproj
  have hT2 : T2Space Y.analyticPoint :=
    hproj.choose_spec.choose_spec.2.2.toIsEmbedding.t2Space
  have hfinite : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y.analyticPoint)).homology n) := fun n =>
    finiteDimensional_singularHomology_of_compactManifold 𝓘(ℝ, Fin d → ℂ) n Y.analyticPoint
  obtain ⟨⟨e, he⟩, -, -⟩ := (complexCoefficients Y.analyticPoint (2 * p)).2.2.2.1 hfinite
  let N : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
      (Opposite.op (TopCat.of Y.analyticPoint))
  let cochainIso := (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1
  let ψ : ∀ n, N n ≃ₗ[ℂ] HC n := fun n =>
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      cochainIso).symm.toLinearEquiv
  let D : ∀ a b, Submodule ℂ (N (a + b)) := (deRhamClass (E := Fin d → ℂ) Y.analyticPoint).2
  have hcomp : ∀ a b k (h : a + b = k), (h ▸ component a b : Submodule ℂ (HC k)) =
      (h ▸ D a b : Submodule ℂ (N k)).map (ψ k).toLinearMap := by
    intro a b k h
    subst h
    rfl
  have hoff : ∀ a b, a + b ≠ 2 * p → W a b = ⊥ := fun a b h => dite_eq_right h
  have hW : (fun i : ↥(Finset.antidiagonal (2 * p)) => W i.1.1 i.1.2) = fun i : ↥(Finset.antidiagonal (2 * p)) =>
      ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2 : Submodule ℂ (N (2 * p))).map
        (ψ (2 * p)).toLinearMap := by
    funext i
    exact (dite_eq_left (Finset.mem_antidiagonal.mp i.2)).trans (hcomp _ _ _ _)
  have hintW : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal (2 * p)) => W i.1.1 i.1.2) := by
    rw [hW, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have h0 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
    let o : Submodule ℂ (N (2 * p)) ≃o Submodule ℂ (HC (2 * p)) :=
      Submodule.orderIsoMapComap (ψ (2 * p))
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr h0.1, ?_⟩
    have h1 := o.map_iSup (fun i : ↥(Finset.antidiagonal (2 * p)) =>
      ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2 : Submodule ℂ (N (2 * p))))
    rw [h0.2, o.map_top] at h1
    exact h1.symm
  have hconjk : ∀ a b k (h : a + b = k) (h' : b + a = k),
      (h ▸ component a b : Submodule ℂ (HC k)).map
          (complexConjugation (TopCat.of Y.analyticPoint) hfinite k).1 =
        (h' ▸ component b a : Submodule ℂ (HC k)) := by
    intro a b k h h'
    subst h
    have e2 := hcomp b a (a + b) h'
    change Submodule.map _ (component a b) = _
    rw [e2]
    exact hsym a b
  let c := (complexConjugation (TopCat.of Y.analyticPoint) hfinite (2 * p)).1
  have hconj : ∀ a b, (W a b).map c = W b a := by
    intro a b
    by_cases h : a + b = 2 * p
    · have h' : b + a = 2 * p := by omega
      have wa : W a b = h ▸ component a b := dite_eq_left h
      have wb : W b a = h' ▸ component b a := dite_eq_left h'
      rw [wa, wb]
      exact hconjk a b _ h h'
    · have h' : b + a ≠ 2 * p := by omega
      rw [hoff a b h, hoff b a h', Submodule.map_bot]
  have hc : ∀ t, c (e t) = e (HodgeStructure.conjugate (HQ (2 * p)) t) := fun t => by
    have h1 := LinearMap.congr_fun he t
    have h2 := LinearMap.congr_fun he (HodgeStructure.conjugate (HQ (2 * p)) t)
    exact (congrArg c h1).trans
      (((complexConjugation (TopCat.of Y.analyticPoint) hfinite (2 * p)).2.1 t).trans h2.symm)
  obtain ⟨P, hP⟩ := existsPure_of_isInternal (2 * p) e c hc W hoff hintW hconj
  have hej : e.toLinearMap = j.liftBaseChange ℂ := he
  have hp : ∀ a b, P.piece a b = (W a b).comap (j.liftBaseChange ℂ) := by
    simpa only [hej] using hP
  refine ⟨P, hp, ?_⟩
  intro Q hq
  have hpieces : Q.piece = P.piece := funext fun a => funext fun b =>
    (hq a b).trans (hp a b).symm
  cases Q
  cases P
  rw [HodgeStructure.Pure.mk.injEq]
  exact hpieces



end HodgeAtoms
