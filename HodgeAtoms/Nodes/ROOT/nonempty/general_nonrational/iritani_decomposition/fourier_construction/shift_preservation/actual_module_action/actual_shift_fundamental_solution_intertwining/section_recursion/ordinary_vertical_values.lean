module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.vertical_marked_values.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_differential.api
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


/-- Realize a cotangent functional in the ordinary differential model,
with simultaneous values at the two fibre inclusions. -/
theorem seidelOrdinaryVerticalValues (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    let B := (pullback p.left).obj (relativeDifferentials Y.over.hom)
    ∀ {J : Type} [Fintype J] (ι : J → (U ⟶ B)) (q : J → (B ⟶ U)),
      (∑ j, q j ≫ ι j = 𝟙 _) →
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
    let Ω := E.variety.scheme.relativeDifferentials ℂ
    ∀ (φ : (pullback p.left).obj (Y.scheme.relativeDifferentials ℂ) ⟶ U)
      (d : ℤ), d = 0 ∨ d = 1 →
    (∀ s : ℂˣ, ∃ (t : Y.over ⟶ Y.over)
        (_ : ∀ y : ComplexPoint Y.over, Point.map t y = (s ^ k : ℂˣ) • y)
        (ht : p.left ≫ t.left = p.left),
        letI : t.left.IsOver S := ⟨t.w⟩
        pointedCotangentMap p.left p.left t.left ht ≫ φ =
          φ ≫ globalSectionsSmul U ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (s.val ^ d))) →
    ∀ n : Fin 2,
    ∃ y : (pullback c.left).obj Ω ⟶ 𝟙_ (P₁).left.Modules,
      ∀ (m : Fin 2) (v : SeidelVector) (_ : v.val = Pi.single m 1)
        (x : ComplexPoint P₁) (_ : vectorToComplexPoint (n := 1) v.val v.property = x)
        (j : Y.over ⟶ E.variety.over)
        (_ : ∀ z : ComplexPoint Y.over, Point.map j z = E.points (seidelMk k v z)),
        letI : j.left.IsOver S := ⟨j.w⟩
        ∀ hd : p.left ≫ j.left = x.left ≫ c.left,
        (pullback x.left).map y ≫ (pullbackObjUnitIso x.left).hom =
          (pullbackComp x.left c.left).hom.app Ω ≫
            pointedCotangentMap p.left _ j.left hd ≫ (if d = 0 ∨ m = n then φ else 0) := by
  intro B J _ ι q hq
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
  intro Ω φ d hd ha n
  obtain ⟨f, _, _, hf⟩ := E.exists_pointProjection E₀
  let a := (seidelCotangentComparisonOverSpec (R := ℂ) Y.scheme).choose
  let b := (seidelCotangentComparisonOverSpec (R := ℂ) E.variety.scheme).choose
  have hp : 𝟙 E.variety.scheme ≫ (E.variety.scheme ↘ S) = f.left ≫ E₀.variety.structureMap :=
    (Category.id_comp _).trans f.w.symm
  let L := b.inv ≫ (pullbackId E.variety.scheme).inv.app (relativeDifferentials (E.variety.scheme ↘ S)) ≫
    relativeDifferentialsMap (𝟙 E.variety.scheme) _ f.left _ hp
  refine (seidelVerticalMarkedValues E E₀ f hf p c hc ι q hq
    ((pullback p.left).map a.hom ≫ φ) d hd ?_ n).elim ?_
  · intro s
    obtain ⟨t, ht, hpt, eq⟩ := ha s
    let : t.left.IsOver S := ⟨t.w⟩
    refine ⟨t, ht, hpt, ?_⟩
    have H := pointedCotangentMap_compare p.left p.left t.left
      (t.w.trans (Category.comp_id _).symm) hpt
    change _ ≫ (pullback p.left).map a.hom = (pullback p.left).map a.hom ≫ _ at H
    erw [← Category.assoc, H, Category.assoc, eq, Category.assoc]
  · intro y hy
    refine ⟨(pullback c.left).map L ≫ y, ?_⟩
    intro m v hv x hx j hj
    let : j.left.IsOver S := ⟨j.w⟩
    intro he
    obtain ⟨i, hi, _, h⟩ := hy m v hv x hx j hj
    have H := pointedRelativeDifferential_changeBase f.left E₀.variety.structureMap hp
      p.left (x.left ≫ c.left) j.left i hi he
    change (pullback (x.left ≫ c.left)).map L ≫ _ =
      pointedCotangentMap p.left _ j.left he ≫ (pullback p.left).map a.inv at H
    rw [Functor.map_comp, Category.assoc, h, Iso.app_hom]
    have hn := (pullbackComp x.left c.left).hom.naturality L
    simp only [Functor.comp_map] at hn
    rw [← Category.assoc, hn, Category.assoc]
    erw [← Category.assoc ((pullback (x.left ≫ c.left)).map L), H, Category.assoc (pointedCotangentMap p.left _ j.left he)]
    split
    · erw [← Category.assoc ((pullback p.left).map a.inv), ← Functor.map_comp, a.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    · erw [Limits.comp_zero]

end HodgeAtoms
