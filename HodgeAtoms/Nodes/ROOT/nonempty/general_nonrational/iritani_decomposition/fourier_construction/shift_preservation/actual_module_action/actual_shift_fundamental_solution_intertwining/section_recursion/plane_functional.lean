module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.functional_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.plane_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.frame_comparison
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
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


set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "U" => 𝟙_ (S).Modules

/-- Express the point value of a frame for iterated pullbacks in terms
of the corresponding frame for the composite maps. -/
theorem seidelFunctionalFrame {A B C D : Scheme.{0}} {π : A ⟶ B} {y : A ⟶ S}
    {c : B ⟶ C} {p : S ⟶ D} {M : C.Modules} {N : D.Modules}
    (e : (pullback (π ≫ c)).obj M ≅ (pullback (y ≫ p)).obj N)
    (u : S ⟶ A) {x : S ⟶ B} (hu : u ≫ π = x) (hy : u ≫ y = 𝟙 S)
    (hx : u ≫ π ≫ c = x ≫ c) (hp : u ≫ y ≫ p = p) :
    let F := (pullbackComp π c).app M ≪≫ e ≪≫ ((pullbackComp y p).app N).symm
    (pointedFrameValue F u hu hy).hom ≫ (pullbackId S).hom.app ((pullback p).obj N) =
      ((pullbackComp x c).app M).hom ≫ (pointedFrameValue e u hx hp).hom := by
  intro F
  have h1 := pointedFrameValue_pullbackComp u hu c M hx rfl
  have h2 := pointedFrameValue_pullbackComp u hy p N hp (Category.id_comp _)
  have a : (pointedFrameValue ((pullbackComp π c).app M) u hu hx).hom =
      ((pullbackComp x c).app M).hom := by
    rw [h1]
    simp [pullbackCongr]
  have b : (pointedFrameValue ((pullbackComp y p).app N) u hy hp).hom =
      (pullbackId S).hom.app ((pullback p).obj N) := by
    rw [h2]
    exact Stacks.Modules.pullbackComp_id_left_hom_app p N
  unfold F
  rw [pointedFrameValue_trans _ u hu hx, pointedFrameValue_trans e u hx hp,
    pointedFrameValue_symm, ← b]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, a]

/-- A functional on the fibre with a compensating homogeneous coefficient
gives a global functional with prescribed values along the entire section. -/
theorem seidelPlaneFunctional {k : ℤ} (E₀ : SeidelVariety k pointVariety)
    (c : P₁ ⟶ E₀.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    {C D : Scheme.{0}} (b : (P₁).left ⟶ C) (p : S ⟶ D)
    (M : C.Modules) (N : D.Modules) [(pullback b |>.obj M).IsQuasicoherent]
    (e : (pullback (π.left ≫ b)).obj M ≅ (pullback ((P).hom ≫ p)).obj N)
    {J : Type} [Fintype J] (i : J → (U ⟶ (pullback p).obj N))
    (q : J → ((pullback p).obj N ⟶ U)) (hs : ∑ j, q j ≫ i j = 𝟙 _)
    (φ : (pullback p).obj N ⟶ U) (r : Γ((P).left, ⊤))
    (h : ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
      (z : S ⟶ C) (hu : u.left ≫ π.left ≫ b = z) (hv : v.left ≫ π.left ≫ b = z)
      (pu : u.left ≫ (P).hom ≫ p = p) (pv : v.left ≫ (P).hom ≫ p = p),
      (pointedFrameValue e u.left hu pu).hom ≫ φ ≫ globalSectionsSmul U (u.left.appTop r) =
      (pointedFrameValue e v.left hv pv).hom ≫ φ ≫ globalSectionsSmul U (v.left.appTop r)) :
    ∃ y : (pullback b).obj M ⟶ 𝟙_ (P₁).left.Modules,
      ∀ (u : ComplexPoint P) (x : S ⟶ (P₁).left) (_ : u.left ≫ π.left = x)
        (xu : u.left ≫ π.left ≫ b = x ≫ b) (pu : u.left ≫ (P).hom ≫ p = p),
      (pullback x).map y ≫ (pullbackObjUnitIso x).hom =
        ((pullbackComp x b).app M).hom ≫ (pointedFrameValue e u.left xu pu).hom ≫
          φ ≫ globalSectionsSmul U (u.left.appTop r) := by
  obtain ⟨hsm, hsur, hqc, hsmp⟩ := seidelPlaneProjection_smooth E₀ c hc π hπ
  have : Smooth (Limits.pullback.fst π.left π.left ≫ (P).hom) := inferInstance
  have : IsReduced (Limits.pullback π.left π.left) :=
    Scheme.Hom.isReduced_of_smooth (Limits.pullback.fst π.left π.left ≫ (P).hom)
  let F := (pullbackComp π.left b).app M ≪≫ e ≪≫ ((pullbackComp (P).hom p).app N).symm
  refine (seidelFunctionalDescent π _ _ F φ r i q hs ?_).elim ?_
  · intro u v x hu hv
    have heq : u ≫ π = v ≫ π := Over.OverMorphism.ext (hu.trans hv.symm)
    rw [hπ, hπ] at heq
    obtain ⟨s, sn, he⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq _ _ heq
    have xu : u.left ≫ π.left ≫ b = x ≫ b := by rw [← Category.assoc, hu]
    have xv : v.left ≫ π.left ≫ b = x ≫ b := by rw [← Category.assoc, hv]
    have pu : u.left ≫ (P).hom ≫ p = p := by rw [← Category.assoc, u.w]; exact Category.id_comp _
    have pv : v.left ≫ (P).hom ≫ p = p := by rw [← Category.assoc, v.w]; exact Category.id_comp _
    rw [← Category.assoc, ← Category.assoc (pointedFrameValue F v.left hv v.w).hom, seidelFunctionalFrame e u.left hu u.w xu pu,
      seidelFunctionalFrame e v.left hv v.w xv pv, Category.assoc, Category.assoc]
    exact congrArg (fun k => ((pullbackComp x b).app M).hom ≫ k)
      (h u v (Units.mk0 s sn) (Subtype.ext he) _ xu xv pu pv)
  · intro y hy
    refine ⟨y, fun u x hu xu pu => ?_⟩
    refine (hy u x hu).trans ?_
    rw [← Category.assoc, seidelFunctionalFrame e u.left hu u.w xu pu, Category.assoc]
    rfl

end HodgeAtoms
