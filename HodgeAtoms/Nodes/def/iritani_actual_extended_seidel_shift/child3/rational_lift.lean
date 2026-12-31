module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.puncturedPlaneCoordinate_surjective

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A rational curve with image in a single Seidel fibre lifts to the original
variety. More generally, the source may be any smooth integral complex scheme. -/
theorem seidelRationalFibreLift {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    {X : Over S} [IsIntegral X.left] [Smooth X.hom] (f : X ⟶ E.variety.over)
    (v : SeidelVector) (h : ∀ x, ∃ y, E.points (seidelMk k v y) = Point.map f x) :
    ∃ (i : Y.over ⟶ E.variety.over) (g : X ⟶ Y.over),
      (∀ y, Point.map i y = E.points (seidelMk k v y)) ∧ g ≫ i = f := by
  obtain ⟨u,hu⟩ := puncturedPlaneCoordinate_surjective v
  let t : Y.over ⟶ Over.mk (𝟙 S) := Over.homMk Y.over.hom (Category.comp_id _)
  let j := lift (t ≫ u) (𝟙 Y.over)
  let i := j ≫ E.quotient
  have hi (y : ComplexPoint Y.over) : Point.map i y = E.points (seidelMk k v y) := by
    have ht : y ≫ t = 𝟙 _ := Over.OverMorphism.ext y.w
    have hj : y ≫ j = lift u y := by
      apply CartesianMonoidalCategory.hom_ext
      · unfold j
        rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, ht, Category.id_comp]
      · unfold j
        rw [Category.assoc, lift_snd, lift_snd, Category.comp_id]
    change y ≫ j ≫ E.quotient = _
    rw [← Category.assoc, hj]
    exact E.quotient_points u y v hu
  haveI : IsProper (i.left ≫ E.variety.over.hom) := by rw [i.w]; infer_instance
  haveI : IsProper i.left := IsProper.of_comp i.left E.variety.over.hom
  have hinj : Function.Injective (Point.map i) := by
    intro y z e
    rw [hi,hi] at e
    exact seidelMk_right_injective k _ v.property (E.points.injective e)
  obtain ⟨g,hg⟩ := seidelReducedGraphLift f i hinj (by
    intro x
    obtain ⟨y,hy⟩ := h x
    exact ⟨y,(hi y).trans hy⟩)
  exact ⟨i,g,hi,hg⟩

end HodgeAtoms
