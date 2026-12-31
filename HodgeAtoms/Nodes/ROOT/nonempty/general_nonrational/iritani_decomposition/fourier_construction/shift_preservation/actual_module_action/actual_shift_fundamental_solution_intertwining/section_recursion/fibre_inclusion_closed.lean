module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_mixed_blowup.product_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.closed_immersion_of_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.orbit_line
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorOneStepReduction

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits (pullback)
open scoped MonObj

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

/-- A morphism from the fibre to the Seidel variety which is, on complex points, the inclusion of
the fibre over the class of a vector is a closed immersion. -/
@[blueprint "HodgeAtoms.seidelFibreInclusion_isClosedImmersion"]
theorem seidelFibreInclusion_isClosedImmersion {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (v : SeidelVector)
    (f : Y.over ⟶ E.variety.over)
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y)) :
    IsClosedImmersion f.left := by
  let q := E.quotient
  let V := puncturedPlane ⊗ Y.over
  have : Smooth q.left := E.smooth
  have : Surjective q.left := E.surjective
  have : IsProper f.left := by
    have : IsProper (f.left ≫ E.variety.over.hom) := by rw [f.w]; infer_instance
    exact IsProper.of_comp f.left E.variety.over.hom
  obtain ⟨G, c, hG, hGs, hc, hcp⟩ := exists_orbit_closedImmersion v
  let j : G ⊗ Y.over ⟶ V := c ⊗ₘ 𝟙 Y.over
  have : IsClosedImmersion (𝟙 Y.over : Y.over ⟶ Y.over).left :=
    inferInstanceAs (IsClosedImmersion (𝟙 Y.over.left))
  have : IsClosedImmersion j.left := isClosedImmersion_tensorHom_left c (𝟙 Y.over)
  have : IsIntegral Y.over.left := inferInstanceAs (IsIntegral Y.scheme)
  have : IsIntegral (G ⊗ Y.over).left :=
    Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed G.hom Y.over.hom
  have : Smooth (G ⊗ Y.over).hom :=
    inferInstanceAs (Smooth (pullback.fst G.hom Y.over.hom ≫ G.hom))
  have : LocallyOfFiniteType V.hom := by
    rw [← q.w]
    infer_instance
  let W : Over (Spec (CommRingCat.of ℂ)) := Over.mk (pullback.snd f.left q.left ≫ V.hom)
  let g : W ⟶ V := Over.homMk (pullback.snd f.left q.left) rfl
  have hw : pullback.fst f.left q.left ≫ Y.over.hom = W.hom := by
    change _ = pullback.snd f.left q.left ≫ V.hom
    rw [← f.w, ← q.w, ← Category.assoc, ← Category.assoc, pullback.condition]
  let e : W ⟶ Y.over := Over.homMk (pullback.fst f.left q.left) hw
  have heq : e ≫ f = g ≫ q := Over.OverMorphism.ext pullback.condition
  have : IsReduced W.left :=
    Stacks.SectionsVanishingOnSubscheme.isReduced_of_smooth_over_field ℂ (X := pullback f.left q.left)
      (pullback.fst f.left q.left ≫ Y.over.hom)
  have : IsProper g.left := inferInstanceAs (IsProper (pullback.snd f.left q.left))
  have hq (u : ComplexPoint puncturedPlane) (y : ComplexPoint Y.over) (w : SeidelVector)
      (hw : ∀ i, w.val i = puncturedPlaneCoordinate u i) :
      lift u y ≫ q = E.points (seidelMk k w y) := E.quotient_points u y w hw
  have hfi : Function.Injective (Point.map f) := by
    intro y z h
    rw [hf, hf] at h
    exact seidelMk_right_injective k _ v.property (E.points.injective h)
  have hgi : Function.Injective (Point.map g) := by
    intro x y h
    change x ≫ g = y ≫ g at h
    have he : x ≫ e = y ≫ e := by
      apply hfi
      change (x ≫ e) ≫ f = (y ≫ e) ≫ f
      rw [Category.assoc, Category.assoc, heq, ← Category.assoc, ← Category.assoc, h]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun m : ComplexPoint Y.over => m.left) he
    · exact congrArg (fun m : ComplexPoint V => m.left) h
  have hj (t : ComplexPoint G) (y : ComplexPoint Y.over) : lift t y ≫ j = lift (t ≫ c) y := by
    rw [lift_map, Category.comp_id]
  have hsplit {B : Over (Spec (CommRingCat.of ℂ))} (x : ComplexPoint (B ⊗ Y.over)) :
      x = lift (x ≫ fst B Y.over) (x ≫ snd B Y.over) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd]
  have : IsClosedImmersion g.left := by
    refine isClosedImmersion_of_complexPoints g j hgi (fun x => ?_) (fun x => ?_)
    · rw [hsplit x]
      generalize x ≫ fst G Y.over = t
      generalize x ≫ snd G Y.over = y'
      obtain ⟨s, hs⟩ := (hcp (t ≫ c)).mp ⟨t, rfl⟩
      let y : ComplexPoint Y.over := (s ^ k : ℂˣ)⁻¹ • y'
      have h1 : y ≫ f = lift (t ≫ c) y' ≫ q := by
        rw [hq (t ≫ c) y' (s • v) (fun i => by rw [seidelVector_smul_val, hs])]
        refine (hf y).trans (congrArg E.points ?_)
        exact ((seidelMk_eq_seidelMk_iff k _).mpr ⟨s, rfl, smul_inv_smul _ _⟩).symm
      let l : ComplexPoint W := Over.homMk (pullback.lift y.left (lift (t ≫ c) y').left
        (congrArg (fun m : ComplexPoint E.variety.over => m.left) h1)) (by
          change _ ≫ pullback.snd f.left q.left ≫ V.hom = _
          rw [← Category.assoc, pullback.lift_snd]
          exact (lift (t ≫ c) y').w)
      refine ⟨l, ?_⟩
      change l ≫ g = lift t y' ≫ j
      rw [hj]
      exact Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    · have hx := hsplit (x ≫ g)
      generalize (x ≫ g) ≫ fst puncturedPlane Y.over = u at hx
      generalize (x ≫ g) ≫ snd puncturedPlane Y.over = y' at hx
      let w : SeidelVector := ⟨fun i => puncturedPlaneCoordinate u i,
        puncturedPlaneCoordinate_ne_zero u⟩
      have h1 : seidelMk k w y' = seidelMk k v (x ≫ e) := by
        apply E.points.injective
        rw [← hq u y' w (fun _ => rfl), ← hx, Category.assoc, ← heq, ← Category.assoc]
        exact hf (x ≫ e)
      obtain ⟨s, hs, -⟩ := (seidelMk_eq_seidelMk_iff k _).mp h1
      obtain ⟨t, ht⟩ := (hcp u).mpr ⟨s, fun i => by
        rw [← seidelVector_smul_val, hs]⟩
      refine ⟨lift t y', ?_⟩
      change lift t y' ≫ j = x ≫ g
      rw [hj, hx]
      exact congrArg (fun m => lift m y') ht
  have := Stacks.Descent.isClosedImmersion_descendsAlong_fppf
  exact MorphismProperty.DescendsAlong.of_isPullback
    (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (IsPullback.of_hasPullback f.left q.left).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (inferInstanceAs (IsClosedImmersion g.left))

end HodgeAtoms
