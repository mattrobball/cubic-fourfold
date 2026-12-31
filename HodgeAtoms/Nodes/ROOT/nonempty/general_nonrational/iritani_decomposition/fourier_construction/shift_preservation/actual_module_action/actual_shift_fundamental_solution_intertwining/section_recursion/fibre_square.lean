module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.iso_of_smooth_points
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points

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

/-- A closed subvariety with the same complex points as a fibre of a smooth morphism is that
fibre. -/
@[blueprint "HodgeAtoms.isPullback_of_smooth_fibre_points"]
theorem isPullback_of_smooth_fibre_points (E F C : SmoothProjectiveComplexVariety)
    (f : E.over ⟶ C.over) [Smooth f.left] (j : F.over ⟶ E.over) [IsClosedImmersion j.left]
    (o : ComplexPoint C.over) (h : ∀ x, Point.map f x = o ↔ ∃ y, Point.map j y = x) :
    IsPullback j.left F.structureMap f.left o.left := by
  have hjp (y : ComplexPoint F.over) : y ≫ j ≫ f = o := (Category.assoc _ _ _).symm.trans
    ((h _).mpr ⟨y, rfl⟩)
  let R : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Limits.pullback.snd f.left o.left)
  have hsm : Smooth R.hom := inferInstanceAs (Smooth (Limits.pullback.snd f.left o.left))
  let e : R ⟶ E.over := Over.homMk (Limits.pullback.fst f.left o.left) (by
    change _ ≫ E.over.hom = Limits.pullback.snd f.left o.left
    have ho : o.left ≫ C.over.hom = 𝟙 _ := o.w.trans rfl
    rw [← f.w, ← Category.assoc, Limits.pullback.condition, Category.assoc, ho, Category.comp_id])
  have hcomm : j.left ≫ f.left = F.structureMap ≫ o.left := by
    let c : F.over ⟶ C.over := Over.homMk (F.structureMap ≫ o.left) (by
      have ho : o.left ≫ C.over.hom = 𝟙 _ := o.w.trans rfl
      rw [Category.assoc, ho]
      exact Category.comp_id F.structureMap)
    have hsF : Smooth F.over.hom := F.smooth
    have hc : j ≫ f = c := SeidelVarietyHelpers.hom_ext_points _ _ fun y => by
      rw [hjp y]
      apply Over.OverMorphism.ext
      have hy : y.left ≫ F.over.hom = 𝟙 _ := y.w.trans rfl
      change o.left = y.left ≫ F.over.hom ≫ o.left
      rw [← Category.assoc, hy, Category.id_comp]
    exact congrArg (fun m : F.over ⟶ C.over => m.left) hc
  let φ : F.over ⟶ R := Over.homMk (Limits.pullback.lift j.left F.structureMap hcomm)
    (Limits.pullback.lift_snd _ _ _)
  have hφe : φ ≫ e = j := Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
  have hpr : IsProper φ.left := by
    have : IsProper (φ.left ≫ R.hom) := by rw [φ.w]; exact inferInstanceAs (IsProper F.over.hom)
    have hfs : IsSeparated f.left := by
      have : IsSeparated (f.left ≫ C.over.hom) := by rw [f.w]; infer_instance
      exact IsSeparated.of_comp f.left C.over.hom
    have : IsSeparated R.hom := inferInstanceAs (IsSeparated (Limits.pullback.snd f.left o.left))
    exact IsProper.of_comp φ.left R.hom
  have hint : IsIntegral F.over.left := inferInstanceAs (IsIntegral F.scheme)
  have hRe : ∀ x y : ComplexPoint R, x ≫ e = y ≫ e → x = y := fun x y hxy => by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact congrArg (fun m : ComplexPoint E.over => m.left) hxy
    · exact x.w.trans y.w.symm
  have hiso : IsIso φ.left := by
    refine isIso_of_proper_bijective_points φ ⟨fun x y hxy => ?_, fun x => ?_⟩
    · have h1 : x ≫ j = y ≫ j := by
        rw [← hφe, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ e) hxy
      apply Over.OverMorphism.ext
      rw [← cancel_mono j.left]
      exact congrArg (fun m : ComplexPoint E.over => m.left) h1
    · obtain ⟨y, hy⟩ := (h (x ≫ e)).mp (by
        apply Over.OverMorphism.ext
        have hx : x.left ≫ Limits.pullback.snd f.left o.left = 𝟙 _ := x.w.trans rfl
        change (x.left ≫ Limits.pullback.fst f.left o.left) ≫ f.left = o.left
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hx, Category.id_comp])
      refine ⟨y, hRe _ _ ?_⟩
      change (y ≫ φ) ≫ e = x ≫ e
      rw [Category.assoc, hφe]
      exact hy
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso φ.left) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_snd _ _ _)

end HodgeAtoms
