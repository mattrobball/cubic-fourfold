module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_trivialization
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A section of the principal bundle presents a relative stable map by
a stable map to the fibre, identifying the curves and both projections. -/
theorem verticalAssociatedChart {S : Scheme} {G U X B V : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) (u : V ⟶ U)
    {y : V.left ⟶ B.left} (hy : y = u.left ≫ π.left)
    {n : ℕ} (z : MarkedMapObject Y.hom y n) (hz : z.of.obj.IsStableMap) :
    ∃ x : MarkedMapObject X.hom V.hom n, x.of.obj.IsStableMap ∧
      ∃ k : z.of.obj.curve.total ≅ x.of.obj.curve.total,
        k.hom ≫ x.of.obj.curve.toBase = z.of.obj.curve.toBase ∧
        (∀ i, z.of.obj.curve.marking i ≫ k.hom = x.of.obj.curve.marking i) ∧
        ∃ j : x.of.obj.curve.total ⟶ (U ⊗ X).left,
          j ≫ (fst U X).left = x.of.obj.curve.toBase ≫ u.left ∧
          j ≫ (snd U X).left = x.of.obj.map ≫ pullback.fst X.hom V.hom ∧
          z.of.obj.map ≫ pullback.fst Y.hom y = k.hom ≫ j ≫ cover.left := by
  subst y
  obtain ⟨e,he,he'⟩ := verticalAssociatedTrivialization h u
  have hi : e.inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
    rw [← he, e.inv_hom_id_assoc]
  let ξ := z.of.obj.postcomp e.inv hi
  let x : MarkedMapObject X.hom V.hom n := ⟨⟨ξ,z.of.property⟩⟩
  have hr : IsPullback (snd U X).left (fst U X).left X.hom U.hom :=
    (IsPullback.of_hasPullback U.hom X.hom).flip
  let j := hr.lift (ξ.map ≫ pullback.fst X.hom V.hom) (ξ.curve.toBase ≫ u.left)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.w, Category.assoc, u.w])
  have ju : j ≫ (fst U X).left = ξ.curve.toBase ≫ u.left := hr.lift_snd _ _ _
  have jx : j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom V.hom := hr.lift_fst _ _ _
  refine ⟨x,(z.of.obj.isStableMap_postcomp_iff e.inv hi).mpr hz,Iso.refl _,
    Category.id_comp _,fun i => Category.comp_id _,j,ju,jx,?_⟩
  have H := he' ξ.map j (by rw [ju, ← Category.assoc, ξ.w]) jx
  change z.of.obj.map ≫ _ = 𝟙 _ ≫ j ≫ cover.left
  rw [Category.id_comp, ← H]
  change _ = (z.of.obj.map ≫ e.inv) ≫ e.hom ≫ _
  rw [Category.assoc, e.inv_hom_id_assoc]
  rfl

end HodgeAtoms
