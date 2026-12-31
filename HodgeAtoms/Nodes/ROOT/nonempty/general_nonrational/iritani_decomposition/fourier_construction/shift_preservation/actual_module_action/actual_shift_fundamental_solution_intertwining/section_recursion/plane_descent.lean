module
import TauCeti.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_on_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_coordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import Mathlib.Analysis.Complex.Polynomial.Basic
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

open Scheme.Modules TopologicalSpace
attribute [local instance high] SubMulAction.mulAction

/-- A map on the punctured plane inducing projectivization on points
is smooth, surjective and quasi-compact. -/
theorem seidelPlaneProjection_smooth {k : ℤ} (E₀ : SeidelVariety k pointVariety)
    (c : P₁ ⟶ E₀.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property) :
    Smooth π.left ∧ Surjective π.left ∧ QuasiCompact π.left ∧ Smooth (P).hom := by
  obtain ⟨r, hrs, hrj, hr⟩ := E₀.exists_planeProjection
  have := seidelPoint_section_isIso k E₀ c hc
  have : Smooth E₀.variety.over.hom := E₀.variety.smooth
  have : Smooth (P).hom := by rw [← r.w]; infer_instance
  have := puncturedPlane_isIntegral
  have h : π ≫ c = r := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro u
    rw [← Category.assoc, hπ, hr]
    exact hc _
  have h' : π.left = r.left ≫ (inv c).left := congrArg Over.Hom.left
    (show π = r ≫ inv c by rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  have hn : IsNoetherian (𝔸(ULift.{0} (Fin 2); S)) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝔸(ULift.{0} (Fin 2); S) ↘ S)
  have : NoetherianSpace (P).left :=
    inferInstanceAs (NoetherianSpace (puncturedPlaneOpen : Set (𝔸(ULift.{0} (Fin 2); S))))
  refine ⟨?_, ?_, inferInstance, inferInstance⟩ <;> rw [h'] <;> infer_instance

/-- A comparison of bundles trivialized over nonzero vectors descends
if its value is unchanged by scalar multiplication of the vector. -/
theorem seidelDescendWeightComparison {k : ℤ} (E₀ : SeidelVariety k pointVariety)
    (c : P₁ ⟶ E₀.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    (M N : (P₁).left.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : (pullback π.left).obj M ≅ (pullback π.left).obj N)
    (L : (P).left.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P).left L]
    {J : Type} [Fintype J] (i : J → (L ⟶ (pullback π.left).obj N))
    (r : J → ((pullback π.left).obj N ⟶ L)) (hs : ∑ j, r j ≫ i j = 𝟙 _)
    (h : ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
      (x : S ⟶ (P₁).left) (hu : u.left ≫ π.left = x) (hv : v.left ≫ π.left = x),
      (pointedFrameValue e u.left hu hu).hom = (pointedFrameValue e v.left hv hv).hom) :
    Nonempty (M ≅ N) := by
  obtain ⟨hsm, hsur, hqc, hsmp⟩ := seidelPlaneProjection_smooth E₀ c hc π hπ
  have : Smooth (Limits.pullback.fst π.left π.left ≫ (P).hom) := inferInstance
  have : IsReduced (Limits.pullback π.left π.left) :=
    Scheme.Hom.isReduced_of_smooth (Limits.pullback.fst π.left π.left ≫ (P).hom)
  apply descentOfPointwiseFrame π M N e L i r hs
  intro u v x hu hv
  have heq : u ≫ π = v ≫ π := Over.OverMorphism.ext (hu.trans hv.symm)
  rw [hπ, hπ] at heq
  obtain ⟨s, hs, he⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq _ _ heq
  exact h u v (Units.mk0 s hs) (Subtype.ext he) x hu hv

end HodgeAtoms
