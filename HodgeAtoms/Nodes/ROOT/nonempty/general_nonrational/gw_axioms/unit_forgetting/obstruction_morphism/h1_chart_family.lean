module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- A unique comparison of two chart models over a fixed presheaf
gives a unique arrow of the corresponding objects of the marked curve stack. -/
theorem forgettingChartFamilyHom {n : ℕ} {T : Scheme.{u}}
    {X Y : Family n T} {A B : MarkedCurveFamily T n}
    (a : familyOf X ≅ A) (b : familyOf Y ≅ B)
    {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
    (r : A.space.left.obj ⟶ Z) (c : B.space.left.obj ⟶ Z)
    (h : ∃! e : A ≅ B, e.hom.1.left.hom ≫ c = r) :
    ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ b.hom.1.left.hom ≫ c =
      a.hom.1.left.hom ≫ r := by
  let E := ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T⟩)
  let φ (m : X ⟶ Y) : familyOf X ≅ familyOf Y := (E.map m).hom.iso
  have hinj : Function.Injective φ := by
    intro m m' he
    exact (equivShrink _).symm.injective
      (ObjectProperty.hom_ext _ (Core.hom_ext (congrArg Iso.hom he)))
  obtain ⟨e, he, hu⟩ := h
  let ψ := a ≪≫ e ≪≫ b.symm
  let χ : E.obj X ⟶ E.obj Y := ObjectProperty.homMk (Core.isoMk ψ).hom
  let m : X ⟶ Y := (ShrinkHoms.functor _).map χ
  have hm : φ m = ψ := congrArg (fun t => t.hom.iso) (Equiv.symm_apply_apply (equivShrink _) χ)
  have hb : b.inv.1.left.hom ≫ b.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f : B ⟶ B => f.1.left.hom) b.inv_hom_id
  refine ⟨m, ?_, ?_⟩
  · change (φ m).hom.1.left.hom ≫ b.hom.1.left.hom ≫ c = a.hom.1.left.hom ≫ r
    rw [hm]
    change (a.hom.1.left.hom ≫ e.hom.1.left.hom ≫ b.inv.1.left.hom) ≫
      b.hom.1.left.hom ≫ c = a.hom.1.left.hom ≫ r
    rw [Category.assoc, Category.assoc, ← Category.assoc b.inv.1.left.hom, hb, Category.id_comp, he]
  · intro m' hm'
    have ha : a.inv.1.left.hom ≫ a.hom.1.left.hom = 𝟙 _ :=
      congrArg (fun f : A ⟶ A => f.1.left.hom) a.inv_hom_id
    have he' : a.symm ≪≫ φ m' ≪≫ b = e := by
      apply hu
      change (a.inv.1.left.hom ≫ (familyHom m').left.hom ≫ b.hom.1.left.hom) ≫ c = r
      rw [Category.assoc, Category.assoc, hm', ← Category.assoc, ha, Category.id_comp]
    apply hinj
    rw [hm]
    dsimp only [ψ]
    rw [← he']
    apply Iso.ext
    simp

end HodgeAtoms.Stack
