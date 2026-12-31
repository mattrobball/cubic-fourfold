module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.iso_of_smooth_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_descent_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.etale_product_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.orbit_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.puncturedPlaneCoordinate_surjective
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

public noncomputable section


open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ

attribute [local instance] pointVarietyAction

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]

/-- The vector of coordinates of a complex point of the punctured plane. -/
def puncturedPlaneVector (u : ComplexPoint puncturedPlane) : SeidelVector :=
  ⟨fun i => puncturedPlaneCoordinate u i, puncturedPlaneCoordinate_ne_zero u⟩

theorem puncturedPlaneVector_surjective : Function.Surjective puncturedPlaneVector := fun v => by
  obtain ⟨u, hu⟩ := puncturedPlaneCoordinate_surjective v
  exact ⟨u, Subtype.ext (funext fun i => (hu i).symm)⟩

/-- The quotient morphism on points, in terms of the vector of coordinates. -/
theorem SeidelVariety.lift_quotient (E : SeidelVariety k Y) (u : ComplexPoint puncturedPlane)
    (y : ComplexPoint Y.over) :
    lift u y ≫ E.quotient = E.points (seidelMk k (puncturedPlaneVector u) y) :=
  E.quotient_points u y _ fun _ => rfl

/-- The punctured plane is integral. -/
theorem puncturedPlane_isIntegral : IsIntegral puncturedPlane.left := by
  have : IsIntegral (𝔸(ULift.{0} (Fin 2); S)) :=
    isIntegral_of_isOpenImmersion (AffineSpace.SpecIso (ULift.{0} (Fin 2)) (CommRingCat.of ℂ)).hom
  obtain ⟨u, -⟩ := puncturedPlaneVector_surjective seidelZeroVector
  have : Nonempty puncturedPlaneOpen.toScheme := ⟨u.left (IsLocalRing.closedPoint ℂ)⟩
  have h : IsIntegral puncturedPlaneOpen.toScheme :=
    isIntegral_of_isOpenImmersion puncturedPlaneOpen.ι
  exact h

/-- The projection of the punctured plane to the Seidel variety of the point. -/
theorem SeidelVariety.exists_planeProjection
    (E₀ : letI := pointVarietyAction; SeidelVariety k pointVariety) :
    letI := pointVarietyAction
    ∃ r : puncturedPlane ⟶ E₀.variety.over, Smooth r.left ∧ Surjective r.left ∧
      ∀ u : ComplexPoint puncturedPlane,
        u ≫ r = E₀.points (seidelMk k (puncturedPlaneVector u) pointVarietyPoint) := by
  letI := pointVarietyAction
  have : IsIso pointVariety.structureMap := pointVariety_isIso_structureMap
  have hpt := pointVariety_complexPoint_subsingleton
  let c : puncturedPlane ⟶ pointVariety.over :=
    Over.homMk (puncturedPlane.hom ≫ inv pointVariety.structureMap) (by
      change (_ ≫ _) ≫ pointVariety.structureMap = _
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  let s : puncturedPlane ⟶ puncturedPlane ⊗ pointVariety.over := lift (𝟙 _) c
  have h1 : IsIso (fst puncturedPlane pointVariety.over).left :=
    inferInstanceAs (IsIso (Limits.pullback.fst puncturedPlane.hom pointVariety.structureMap))
  have h2 : s.left ≫ (fst puncturedPlane pointVariety.over).left = 𝟙 _ :=
    congrArg (fun m : puncturedPlane ⟶ puncturedPlane => m.left) (lift_fst (𝟙 _) c)
  have h3 : IsIso s.left := by
    have : IsIso (s.left ≫ (fst puncturedPlane pointVariety.over).left) := by
      rw [h2]; infer_instance
    exact IsIso.of_isIso_comp_right s.left (fst puncturedPlane pointVariety.over).left
  have h4 : Smooth E₀.quotient.left := E₀.smooth
  have h5 : Surjective E₀.quotient.left := E₀.surjective
  refine ⟨s ≫ E₀.quotient, inferInstanceAs (Smooth (s.left ≫ E₀.quotient.left)),
    inferInstanceAs (Surjective (s.left ≫ E₀.quotient.left)), fun u => ?_⟩
  have h6 : u ≫ s = lift u pointVarietyPoint := by
    rw [comp_lift, Category.comp_id]
    exact congrArg (lift u) (Subsingleton.elim _ _)
  rw [← Category.assoc, h6]
  exact E₀.lift_quotient u _

omit [MulAction ℂˣ (ComplexPoint Y.over)] in
/-- Every complex point of the product of the punctured plane with `Y` is a pair. -/
theorem exists_eq_lift_puncturedPlane (x : ComplexPoint (puncturedPlane ⊗ Y.over)) :
    ∃ u y, x = lift u y :=
  ⟨x ≫ fst _ _, x ≫ snd _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd]⟩

/-- A projection of the Seidel variety to that of the point becomes the product with `Y` after base
change to the punctured plane. -/
theorem SeidelVariety.isPullback_planeProjection (E : SeidelVariety k Y)
    (E₀ : SeidelVariety k pointVariety)
    (r : puncturedPlane ⟶ E₀.variety.over) [Smooth r.left]
    (hr : ∀ u : ComplexPoint puncturedPlane,
        u ≫ r = E₀.points (seidelMk k (puncturedPlaneVector u) pointVarietyPoint))
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : E.quotient ≫ f = fst puncturedPlane Y.over ≫ r) :
    IsPullback E.quotient.left (fst puncturedPlane Y.over).left f.left r.left := by
  have hE : Smooth E.variety.over.hom := E.variety.smooth
  have hcomm : E.quotient.left ≫ f.left = (fst puncturedPlane Y.over).left ≫ r.left :=
    congrArg (fun m : puncturedPlane ⊗ Y.over ⟶ E₀.variety.over => m.left) hf
  let R : Over S := Over.mk (Limits.pullback.fst f.left r.left ≫ E.variety.over.hom)
  let a : R ⟶ E.variety.over := Over.homMk (Limits.pullback.fst f.left r.left) rfl
  let b : R ⟶ puncturedPlane := Over.homMk (Limits.pullback.snd f.left r.left) (by
    change _ = Limits.pullback.fst f.left r.left ≫ E.variety.over.hom
    rw [← f.w, ← r.w, ← Category.assoc, ← Category.assoc, Limits.pullback.condition])
  have hab : a ≫ f = b ≫ r := Over.OverMorphism.ext Limits.pullback.condition
  have hsm : Smooth R.hom :=
    inferInstanceAs (Smooth (Limits.pullback.fst f.left r.left ≫ E.variety.over.hom))
  let φ : puncturedPlane ⊗ Y.over ⟶ R := Over.homMk
    (Limits.pullback.lift E.quotient.left (fst puncturedPlane Y.over).left hcomm) (by
      change _ ≫ Limits.pullback.fst f.left r.left ≫ E.variety.over.hom = _
      rw [← Category.assoc, Limits.pullback.lift_fst]
      exact E.quotient.w)
  have hφa : φ ≫ a = E.quotient := Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
  have hφb : φ ≫ b = fst puncturedPlane Y.over :=
    Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _)
  have hext : ∀ x y : ComplexPoint R, x ≫ a = y ≫ a → x ≫ b = y ≫ b → x = y := by
    intro x y h1 h2
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact congrArg (fun m : ComplexPoint E.variety.over => m.left) h1
    · exact congrArg (fun m : ComplexPoint puncturedPlane => m.left) h2
  have hfs : IsSeparated f.left := by
    have : IsSeparated (f.left ≫ E₀.variety.over.hom) := by rw [f.w]; infer_instance
    exact IsSeparated.of_comp f.left E₀.variety.over.hom
  have hp : IsProper φ.left := by
    have h1 : φ.left ≫ Limits.pullback.snd f.left r.left = (fst puncturedPlane Y.over).left :=
      Limits.pullback.lift_snd _ _ _
    have : IsProper (φ.left ≫ Limits.pullback.snd f.left r.left) := by
      rw [h1]
      exact inferInstanceAs (IsProper (Limits.pullback.fst puncturedPlane.hom Y.over.hom))
    exact IsProper.of_comp φ.left (Limits.pullback.snd f.left r.left)
  have hU := puncturedPlane_isIntegral
  have hY : IsIntegral Y.over.left := inferInstanceAs (IsIntegral Y.scheme)
  have hint : IsIntegral (puncturedPlane ⊗ Y.over).left :=
    Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed
      puncturedPlane.hom Y.over.hom
  have hiso : IsIso φ.left := by
    refine isIso_of_proper_bijective_points φ ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨u, y₁, rfl⟩ := exists_eq_lift_puncturedPlane x
      obtain ⟨u', y₂, rfl⟩ := exists_eq_lift_puncturedPlane y
      have hxy : lift u y₁ ≫ φ = lift u' y₂ ≫ φ := hxy
      have h1 : u = u' := by
        have := congrArg (· ≫ b) hxy
        simpa only [Category.assoc, hφb, lift_fst] using this
      subst h1
      have h2 : lift u y₁ ≫ E.quotient = lift u y₂ ≫ E.quotient := by
        have := congrArg (· ≫ a) hxy
        simpa only [Category.assoc, hφa] using this
      rw [E.lift_quotient, E.lift_quotient] at h2
      rw [seidelMk_right_injective k _ (puncturedPlaneVector u).property (E.points.injective h2)]
    · obtain ⟨z, hz⟩ := E.points.surjective (x ≫ a)
      obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep z
      have hz : E.points (seidelMk k v y) = x ≫ a := hz
      obtain ⟨w, rfl⟩ := puncturedPlaneVector_surjective v
      have h1 : E₀.points (seidelMk k (puncturedPlaneVector w) pointVarietyPoint) =
          E₀.points (seidelMk k (puncturedPlaneVector (x ≫ b)) pointVarietyPoint) := by
        rw [← hr, ← hr, Category.assoc, ← hab, ← Category.assoc, ← hz, ← E.lift_quotient,
          Category.assoc, hf, ← Category.assoc, lift_fst]
      obtain ⟨t, ht, -⟩ := (seidelMk_eq_seidelMk_iff k _).mp (E₀.points.injective h1)
      refine ⟨lift (x ≫ b) ((t ^ k : ℂˣ)⁻¹ • y), hext _ _ ?_ ?_⟩
      · change (_ ≫ φ) ≫ a = _
        rw [Category.assoc, hφa, E.lift_quotient, ← hz]
        exact congrArg E.points
          ((seidelMk_eq_seidelMk_iff k _).mpr ⟨t, ht, smul_inv_smul _ _⟩).symm
      · change (_ ≫ φ) ≫ b = _
        rw [Category.assoc, hφb, lift_fst]
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso φ.left) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_snd _ _ _)

/-- The projection of a Seidel variety to the Seidel variety of the point is algebraic and
smooth. -/
@[blueprint "HodgeAtoms.SeidelVariety.exists_pointProjection"]
theorem SeidelVariety.exists_pointProjection (E : SeidelVariety k Y)
    (E₀ : letI := pointVarietyAction; SeidelVariety k pointVariety) :
    letI := pointVarietyAction
    ∃ f : E.variety.over ⟶ E₀.variety.over, Smooth f.left ∧
      IsEtaleLocallyProduct f.left E₀.variety.structureMap ∧
      ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint) := by
  letI := pointVarietyAction
  obtain ⟨r, hrs, hrj, hr⟩ := E₀.exists_planeProjection
  have h1 : Smooth E.quotient.left := E.smooth
  have h2 : Surjective E.quotient.left := E.surjective
  have h3 : Smooth E.variety.over.hom := E.variety.smooth
  have h4 : Smooth (puncturedPlane ⊗ Y.over).hom := by
    rw [← E.quotient.w]
    infer_instance
  have hrv : ∀ u u' : ComplexPoint puncturedPlane, (∃ s : ℂˣ,
      s • puncturedPlaneVector u' = puncturedPlaneVector u) → u ≫ r = u' ≫ r := by
    rintro u u' ⟨s, hs⟩
    rw [hr, hr]
    exact congrArg E₀.points ((seidelMk_eq_seidelMk_iff k _).mpr ⟨s, hs, rfl⟩)
  obtain ⟨f, hf⟩ := exists_desc_of_smooth_surjective_points E.quotient
    (fst puncturedPlane Y.over ≫ r) (fun x x' hx => by
      obtain ⟨u, y, rfl⟩ := exists_eq_lift_puncturedPlane x
      obtain ⟨u', y', rfl⟩ := exists_eq_lift_puncturedPlane x'
      have hx : lift u y ≫ E.quotient = lift u' y' ≫ E.quotient := hx
      rw [E.lift_quotient, E.lift_quotient] at hx
      obtain ⟨s, hs, -⟩ := (seidelMk_eq_seidelMk_iff k _).mp (E.points.injective hx)
      change lift u y ≫ fst _ _ ≫ r = lift u' y' ≫ fst _ _ ≫ r
      rw [← Category.assoc, ← Category.assoc, lift_fst, lift_fst]
      exact hrv u u' ⟨s, hs⟩)
  have hsq := E.isPullback_planeProjection E₀ r hr f hf
  have hprod : IsPullback (snd puncturedPlane Y.over).left (fst puncturedPlane Y.over).left
      Y.over.hom (r.left ≫ E₀.variety.structureMap) := by
    have h5 : r.left ≫ E₀.variety.structureMap = puncturedPlane.hom := r.w
    rw [h5]
    exact (IsPullback.of_hasPullback puncturedPlane.hom Y.over.hom).flip
  refine ⟨f, ?_, isEtaleLocallyProduct_of_smooth_surjective f.left E₀.variety.structureMap r.left
    Y.over.hom _ _ _ hprod hsq, fun v y => ?_⟩
  · have h6 : E.quotient.left ≫ f.left = (fst puncturedPlane Y.over).left ≫ r.left := hsq.w
    have h7 : Smooth (fst puncturedPlane Y.over).left :=
      inferInstanceAs (Smooth (Limits.pullback.fst puncturedPlane.hom Y.over.hom))
    have : Smooth (E.quotient.left ≫ f.left) := by rw [h6]; infer_instance
    exact Stacks.Smooth.smooth_of_comp_surjective_smooth E.quotient.left f.left
  · obtain ⟨u, rfl⟩ := puncturedPlaneVector_surjective v
    rw [← E.lift_quotient, ← hr]
    change (lift u y ≫ E.quotient) ≫ f = _
    rw [Category.assoc, hf, ← Category.assoc, lift_fst]

end HodgeAtoms
