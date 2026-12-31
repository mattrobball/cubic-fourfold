module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_line.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_spine_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.borel_independent.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeAtoms
open IntegralKronecker
attribute [local instance high] SubMulAction.mulAction
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Pt)
set_option quotPrecheck false in
local notation "H₂" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

private theorem seidelLinePush (Y : Over Pt) (s : Pline ⟶ Y) :
    letI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (Pline).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (Pline).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (Pline).left := projective_line_connected
    homologyComparison _ 2 (stableMapHomologyClass Y Unit (fun _ => Point.continuousMap s)) =
      ((H₂).map (TopCat.ofHom (Point.continuousMap s))).hom
        (Classical.choose (integral_complex_fundamental_class 1 Pline)) := by
  let : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
  let : IsProjective (Pline).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (Pline).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  let : ConnectedSpace (Pline).left := projective_line_connected
  let c := Classical.choose (integral_complex_fundamental_class 1 Pline)
  let z := (homologyComparison (TopCat.of (ComplexPoint Pline)) 2).symm c
  let t := TopCat.ofHom (Point.continuousMap s)
  have he : stableMapHomologyClass Y Unit (fun _ => Point.continuousMap s) =
      integralHomologyMap 2 t z := by
    unfold stableMapHomologyClass
    simp only [Fintype.sum_unique]
    exact (integralHomologyMap_apply 2 t z).symm
  rw [he, homologyComparison_naturality]
  exact congrArg (homologyMap ℤ 2 t) ((homologyComparison _ 2).apply_symm_apply c)

/-- The fixed line retains both endpoints. Its projection has degree one and
its full Borel image is induced by the inclusion of the fixed point. -/
@[blueprint "HodgeAtoms.seidelSpineComparison"]
theorem seidelSpineComparison {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] {k : ℤ}
    (E : SeidelVariety k Y) (w : ComplexPoint Y.over) (hw : ∀ t : ℂˣ, t • w = w)
    (s : Pline ⟶ E.variety.over)
    (hs : ∀ v : SeidelVector, Point.map s (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v w))
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (t : ℂˣ) (v : SeidelVector), (φ (t • v)).val = ((t ^ k : ℂˣ) : ℂ) • (φ v).val) :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    letI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (Pline).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (Pline).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (Pline).left := projective_line_connected
    let r : C(Projectivization ℂ (Fin 2 → ℂ), ComplexPoint Pline) :=
      ⟨projectivizationToComplexPoint (n := 1), continuous_projectivizationToComplexPoint⟩
    let π := r.comp ((seidelProjection k (ComplexPoint Y.over)).comp E.points.symm.toContinuousMap)
    let c := Classical.choose (integral_complex_fundamental_class 1 Pline)
    let z := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap s)
    ∀ b : TopCat.of (ComplexPoint Pline) ⟶ borelApproximation PUnit.{1} 2,
      (∀ v : SeidelVector, b (r (Projectivization.mk' ℂ v)) =
        TauCeti.BalancedProduct.mk ℂˣ (φ v) PUnit.unit) →
      ∃ f : Stack.GenusZeroStableMap E.variety.over 2 z pt₀,
        f.toStableMap.obj.of.obj.ev 0 ≫ Limits.pullback.fst E.variety.structureMap (𝟙 Pt) =
          (E.points (seidelFibreZero k (ComplexPoint Y.over) w)).left ∧
        f.toStableMap.obj.of.obj.ev 1 ≫ Limits.pullback.fst E.variety.structureMap (𝟙 Pt) =
          (E.points (seidelFibreInfinity k (ComplexPoint Y.over) w)).left ∧
        homologyMap ℤ 2 (TopCat.ofHom π) (homologyComparison _ 2 z) = c ∧
        homologyMap ℤ 2 (E.toBorel φ hφ) (homologyComparison _ 2 z) =
          ((H₂).map (borelApproximationMap (ContinuousMap.const PUnit.{1} w)
            (fun t _ => (hw t).symm) 2)).hom (((H₂).map b).hom c) := by
  let : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  intro r π c z b hb
  let q (v : SeidelVector) := r (Projectivization.mk' ℂ v)
  have hq (v : SeidelVector) : q v ≫ s = E.points (seidelMk k v w) := by
    change projectivizationToComplexPoint (n := 1) (Projectivization.mk ℂ v.val v.property) ≫ s = _
    rw [projectivizationToComplexPoint_mk]
    exact hs v
  have h₀ : q seidelZeroVector ≫ s = E.points (seidelFibreZero k (ComplexPoint Y.over) w) :=
    (hq _).trans (congrArg E.points (seidelFibreZero_apply _ _ _).symm)
  have h₁ : q seidelInfinityVector ≫ s = E.points (seidelFibreInfinity k (ComplexPoint Y.over) w) :=
    (hq _).trans (congrArg E.points (seidelFibreInfinity_apply _ _ _).symm)
  obtain ⟨f, hf, hf'⟩ := seidelStableLine E.variety.over s (q seidelZeroVector)
    (q seidelInfinityVector) (fun h => seidelFibreZero_ne_seidelFibreInfinity k _ w w
      (E.points.injective (h₀.symm.trans (h.trans h₁))))
  refine ⟨f, hf.trans (congrArg Over.Hom.left h₀), hf'.trans (congrArg Over.Hom.left h₁), ?_⟩
  have hsurj : Function.Surjective q := by
    obtain ⟨e, he⟩ := projectiveLineCoordinateHomeomorph 1
    intro x
    obtain ⟨v, hv⟩ := (Projectivization.isQuotientMap_mk' (K := ℂ)
      (V := Fin 2 → ℂ)).surjective (e.symm x)
    refine ⟨v, ?_⟩
    change projectivizationToComplexPoint (n := 1) (Projectivization.mk' ℂ v) = x
    rw [← he, hv, e.apply_symm_apply]
  let t := TopCat.ofHom (Point.continuousMap s)
  let j := borelApproximationMap (ContinuousMap.const PUnit.{1} w) (fun u _ => (hw u).symm) 2
  have hp : t ≫ TopCat.ofHom π = 𝟙 _ := by
    apply TopCat.ext
    intro x
    obtain ⟨v, rfl⟩ := hsurj x
    change r (seidelProjection k (ComplexPoint Y.over) (E.points.symm (q v ≫ s))) = q v
    rw [hq, E.points.symm_apply_apply, seidelProjection_mk]
  have ht : t ≫ E.toBorel φ hφ = b ≫ j := by
    apply TopCat.ext
    intro x
    obtain ⟨v, rfl⟩ := hsurj x
    change E.toBorel φ hφ (q v ≫ s) = j (b (r (Projectivization.mk' ℂ v)))
    rw [hq, E.toBorel_apply_seidelMk, hb]
    exact (borelApproximationMap_mk (ContinuousMap.const PUnit.{1} w)
      (fun u _ => (hw u).symm) 2 (φ v) PUnit.unit).symm
  have hz : homologyComparison _ 2 z = ((H₂).map t).hom c := seidelLinePush E.variety.over s
  rw [hz]
  constructor
  · have h := congrArg (fun l => ((H₂).map l).hom c) hp
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  · have h := congrArg (fun l => ((H₂).map l).hom c) ht
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

end HodgeAtoms
