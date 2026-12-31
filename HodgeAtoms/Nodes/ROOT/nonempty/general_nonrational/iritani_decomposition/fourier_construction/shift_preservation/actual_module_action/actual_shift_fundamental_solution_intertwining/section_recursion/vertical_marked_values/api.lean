module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_functional
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "U" => 𝟙_ (S).Modules
attribute [local instance high] SubMulAction.mulAction


/-- A constant coefficient or a single affine coordinate has the required
scaling law and takes the prescribed values at the coordinate vectors. -/
theorem seidelVerticalCoefficient (d : ℤ) (hd : d = 0 ∨ d = 1) (n : Fin 2) :
    ∃ r : Γ((P).left, ⊤),
      (∀ (u v : ComplexPoint P) (s : ℂˣ), puncturedPlaneVector v = s • puncturedPlaneVector u →
        (show Γ(S, ⊤) from v.left.appTop r) = (show Γ(S, ⊤) from u.left.appTop r) * (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ d)) ∧
      ∀ (u : ComplexPoint P) (m : Fin 2), (puncturedPlaneVector u).val = Pi.single m 1 →
        (show Γ(S, ⊤) from u.left.appTop r) = if d = 0 ∨ m = n then 1 else 0 := by
  rcases hd with rfl | rfl
  · refine ⟨1, fun u v _ _ => ?_, fun u _ _ => ?_⟩
    · rw [map_one, map_one, zpow_zero, map_one, one_mul]
    · rw [map_one, ite_eq_left (Or.inl rfl)]
  let r := puncturedPlaneOpen.ι.appTop (AffineSpace.coord S (⟨n⟩ : ULift.{0} (Fin 2)))
  have hr (u : ComplexPoint P) : u.left.appTop r =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((puncturedPlaneVector u).val n) := by
    change _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (puncturedPlaneCoordinate u n)
    rw [puncturedPlaneCoordinate_def, Iso.hom_inv_id_apply]
    rfl
  refine ⟨r, ?_, ?_⟩
  · intro u v s h
    rw [hr, hr, h, zpow_one, ← map_mul, mul_comm]
    rfl
  · intro u m h
    rw [hr, h]
    by_cases he : m = n
    · subst m
      simp
    · simp [he]

/-- A fixed functional has the same values in both fibre charts. A functional
of degree one can be prescribed in either chart and made zero in the other. -/
theorem seidelVerticalMarkedValues (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    let B := (pullback p.left).obj (relativeDifferentials Y.over.hom)
    ∀ {J : Type} [Fintype J] (ι : J → (U ⟶ B)) (q : J → (B ⟶ U)),
      (∑ j, q j ≫ ι j = 𝟙 _) →
    ∀ (φ : B ⟶ U) (d : ℤ), d = 0 ∨ d = 1 →
    (∀ s : ℂˣ, ∃ (t : Y.over ⟶ Y.over)
        (_ : ∀ y : ComplexPoint Y.over, Point.map t y = (s ^ k : ℂˣ) • y)
        (ht : p.left ≫ t.left = p.left),
        pointedRelativeDifferential p.left p.left t.left Y.over.hom Y.over.hom (𝟙 S)
          (t.w.trans (Category.comp_id _).symm) ht ≫ φ =
          φ ≫ globalSectionsSmul U ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ d))) →
    ∀ n : Fin 2,
    ∃ y : (pullback c.left).obj (relativeDifferentials f.left) ⟶ 𝟙_ (P₁).left.Modules,
      ∀ (m : Fin 2) (v : SeidelVector) (_ : v.val = Pi.single m 1)
        (x : ComplexPoint P₁) (_ : vectorToComplexPoint (n := 1) v.val v.property = x)
        (j : Y.over ⟶ E.variety.over)
        (_ : ∀ z : ComplexPoint Y.over, Point.map j z = E.points (seidelMk k v z)),
        ∃ (i : S ⟶ E₀.variety.scheme) (hi : j.left ≫ f.left = Y.over.hom ≫ i)
          (hd : p.left ≫ j.left = x.left ≫ c.left),
        (pullback x.left).map y ≫ (pullbackObjUnitIso x.left).hom =
          ((pullbackComp x.left c.left).app (relativeDifferentials f.left)).hom ≫
            pointedRelativeDifferential p.left _ j.left Y.over.hom f.left i hi hd ≫
              (if d = 0 ∨ m = n then φ else 0) := by
  intro B J _ ι q hq φ d hd ha n
  obtain ⟨r, hr, hm⟩ := seidelVerticalCoefficient d hd n
  refine (seidelVerticalFunctional E E₀ f hf p c hc ι q hq φ r ?_).elim ?_
  · intro u v s hs
    obtain ⟨t, ht, hp, he⟩ := ha s
    refine ⟨t, ht, hp, ?_⟩
    rw [← Category.assoc, he, Category.assoc, ← globalSectionsSmul_mul]
    exact congrArg (fun z => φ ≫ globalSectionsSmul U z) (hr u v s hs).symm
  · intro y hy
    refine ⟨y, ?_⟩
    intro m v hv x hx j hj
    obtain ⟨u, rfl⟩ := puncturedPlaneVector_surjective v
    obtain ⟨i, hi, h, eq⟩ := hy u x hx j hj
    refine ⟨i, hi, h, ?_⟩
    rw [eq]
    apply congrArg (fun t => ((pullbackComp x.left c.left).app (relativeDifferentials f.left)).hom ≫
      pointedRelativeDifferential p.left _ j.left Y.over.hom f.left i hi h ≫ t)
    refine (congrArg (fun z => φ ≫ globalSectionsSmul U z) (hm u m hv)).trans ?_
    split <;> simp only [globalSectionsSmul_zero, globalSectionsSmul_one, Category.comp_id,
      Limits.comp_zero]

end HodgeAtoms
