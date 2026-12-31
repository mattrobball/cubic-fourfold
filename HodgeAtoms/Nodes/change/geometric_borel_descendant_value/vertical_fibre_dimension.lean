module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_dimension.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_trivialization
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_product_tangent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_product_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- Choose a marked fibre through an étale trivialization. Its inclusion
shifts virtual dimensions by the dimension of the base in every degree. -/
theorem verticalFibreDimension (W : SmoothProjectiveComplexVariety) (d s : ℕ)
    [SmoothOfRelativeDimension d W.over.hom] {U B G : Over S}
    {Y : Over B.left} {π : U ⟶ B} [Smooth π.left] [Surjective π.left]
    [SmoothOfRelativeDimension s B.hom]
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ B.hom)]
    [SmoothOfRelativeDimension (d+s) (Y.hom ≫ B.hom)]
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ W.over ⟶ W.over}
    {cover : U ⊗ W.over ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) (v : ComplexPoint U) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom,
        smooth := SmoothOfRelativeDimension.smooth (d+s) _ }
    ∃ w : ComplexPoint U,
      let p : W.over ⟶ U := Over.homMk (W.over.hom ≫ w.left)
        (by rw [Category.assoc,w.w]; exact Category.comp_id _)
      let j : W.over ⟶ V.over := lift p (𝟙 W.over) ≫ cover
      ∀ n (β : IntegralSingularHomology 2 (ComplexPoint W.over)),
        Stack.gwVirtualDimension V n
          (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) =
        Stack.gwVirtualDimension W n β + s := by
  intro V
  obtain ⟨R,l,hl,hs⟩ := Stack.verticalEtaleSectionCover π.left
  let T : Over S := Over.mk ((l ≫ π.left) ≫ B.hom)
  let u : T ⟶ U := Over.homMk l (by
    change l ≫ U.hom = (l ≫ π.left) ≫ B.hom
    rw [Category.assoc,π.w])
  have : Etale (u ≫ π).left := hl
  have : Surjective (u ≫ π).left := hs
  obtain ⟨r,_⟩ := exists_complexPoint_lift_of_surjective (u ≫ π) (v ≫ π)
  refine ⟨r ≫ u, ?_⟩
  intro p j n β
  let X := W.over
  let Z := pullback X.hom T.hom
  let a : Z ⟶ X.left := pullback.fst _ _
  let b : Z ⟶ T.left := pullback.snd _ _
  let z : X.left ⟶ Z := pullback.lift (𝟙 _) (X.hom ≫ r.left)
    (by
      rw [Category.assoc,r.w,Category.id_comp]
      exact (Category.comp_id _).symm)
  have ha : z ≫ a = 𝟙 _ := pullback.lift_fst _ _ _
  have hb : z ≫ b = X.hom ≫ r.left := pullback.lift_snd _ _ _
  obtain ⟨e,he,eq⟩ := verticalAssociatedTrivialization h u
  let f := e.hom ≫ pullback.fst Y.hom (u ≫ π).left
  have hf : f ≫ V.over.hom = b ≫ T.hom := by
    change (e.hom ≫ pullback.fst Y.hom (u ≫ π).left) ≫ Y.hom ≫ B.hom =
      pullback.snd W.over.hom T.hom ≫ T.hom
    rw [Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
      Category.assoc (pullback.snd _ _), Over.w, ← Category.assoc, he]
  have hj : z ≫ f = j.left := by
    refine eq z (lift p (𝟙 W.over)).left ?_ ?_
    · rw [← Over.comp_left, lift_fst, ← Category.assoc z, show z ≫ pullback.snd W.over.hom T.hom = _ from hb, Category.assoc]
      rfl
    · rw [← Over.comp_left, lift_snd, Over.id_left]
      exact ha.symm
  have : Etale f := by unfold f; infer_instance
  have : SmoothOfRelativeDimension s T.hom :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp s (l ≫ π.left) B.hom
  have : SmoothOfRelativeDimension (d+s) V.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (d+s) (Y.hom ≫ B.hom))
  let : Z.Over S := ⟨b ≫ T.hom⟩
  have : SmoothOfRelativeDimension (d+s) (Z ↘ S) := by
    change SmoothOfRelativeDimension (d+s) (b ≫ T.hom)
    rw [← hf]
    exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp _ _ _
  have : a.IsOver S := ⟨pullback.condition⟩
  have : b.IsOver S := ⟨rfl⟩
  have : SmoothOfRelativeDimension d (X.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension d W.over.hom)
  have : SmoothOfRelativeDimension s (T.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension s T.hom)
  have : SmoothOfRelativeDimension (d+s) (V.over.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension (d+s) V.over.hom)
  apply verticalVirtualDimension W V d s j n β
  rw [← hj]
  exact verticalProductTangent ℂ (V := V.over.left) (X := X.left) (U := T.left) (Z := Z) a b (IsPullback.of_hasPullback _ _) d s f hf r.left z ha hb

end HodgeAtoms
