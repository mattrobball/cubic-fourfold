module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- A marked family rigid over a fixed target admits at most one comparison
to any other marked family over that target. -/
theorem forgettingComparison_unique_of_rigid {n : ℕ} {S : Scheme.{u}}
    {X Y : Family n S} {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
    (r : (familyOf X).space.left.obj ⟶ Z) (c : (familyOf Y).space.left.obj ⟶ Z)
    (h : ∀ e : familyOf X ≅ familyOf X, e.hom.1.left.hom ≫ r = r → e = Iso.refl _)
    (a b : X ⟶ Y)
    (ha : (familyHom a).left.hom ≫ c = r) (hb : (familyHom b).left.hom ≫ c = r) :
    a = b := by
  let E := ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op S⟩)
  let φ (m : X ⟶ Y) : familyOf X ≅ familyOf Y := (E.map m).hom.iso
  have hinj : Function.Injective φ := by
    intro m m' he
    exact (equivShrink _).symm.injective
      (ObjectProperty.hom_ext _ (Core.hom_ext (congrArg Iso.hom he)))
  have hinv : (φ b).inv.1.left.hom ≫ (φ b).hom.1.left.hom = 𝟙 _ :=
    congrArg (fun f : familyOf Y ⟶ familyOf Y => f.1.left.hom) (φ b).inv_hom_id
  change (φ a).hom.1.left.hom ≫ c = r at ha
  change (φ b).hom.1.left.hom ≫ c = r at hb
  have he : φ a ≪≫ (φ b).symm = Iso.refl _ := by
    apply h
    change ((φ a).hom.1.left.hom ≫ (φ b).inv.1.left.hom) ≫ r = r
    rw [Category.assoc, ← hb, ← Category.assoc (φ b).inv.1.left.hom, hinv, Category.id_comp,
      hb, ha]
  apply hinj
  apply Iso.ext
  have hh := congrArg Iso.hom he
  change (φ a).hom ≫ (φ b).inv = 𝟙 _ at hh
  rw [← Category.comp_id (φ a).hom, ← (φ b).inv_hom_id, ← Category.assoc, hh, Category.id_comp]

end HodgeAtoms.Stack
