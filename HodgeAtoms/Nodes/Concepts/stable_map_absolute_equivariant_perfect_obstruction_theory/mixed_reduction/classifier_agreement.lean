module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.eval_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory
open CartesianMonoidalCategory
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The action and the comparison through the mixed curve induce the same
identification of marked families. The action transports evaluation, the
mixed map identifies its images in the associated bundle, and the two
comparisons are normalized on the diagonal. -/
theorem mixedActionClassifierAgreement {C : SchPseudofunctor.{0}}
    {S : Scheme.{0}} {H U X B : Over S} [GrpObj H] [ModObj H U] [ModObj H X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[H,U] γ[H,X] π Y cover) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (F : C.CoGrothendieck ⥤ (sliceExtension P.fullsubcategory).CoGrothendieck)
    {D : Type*} (δ : D → C.CoGrothendieck)
    (rig : ∀ σ : F ⟶ F, (∀ x, (σ.app x).base = 𝟙 _) →
      (∀ d, σ.app (δ d) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _)
    (r r' : C ⟶ markedCurveStack.{0} n) :
    let W := map r
    let G := F ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let L := fun x => MarkedCurveSections.familyOf (T := (W.obj x).base) (W.obj x).fiber
    ∀ (τ : ∀ x, (L x).space.left.obj ≅ yoneda.obj (G.obj x).fiber.obj.of.obj.curve.total)
      (_hτ : ∀ {x y} (f : x ⟶ y), markedCurveTotalMap (W.map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P (G.map f)))
      (d : ∀ x, (G.obj x).base.left = (W.obj x).base)
      (_hb : ∀ x, (τ x).hom ≫ yoneda.map ((G.obj x).fiber.obj.of.obj.curve.toBase ≫ eqToHom (d x)) =
        (L x).space.hom.hom)
      (_hm : ∀ x i, yoneda.map (eqToHom (d x)) ≫ ((L x).marking i).hom ≫ (τ x).hom =
        yoneda.map ((G.obj x).fiber.obj.of.obj.curve.marking i))
      (α β : r ≅ r'),
      let ev := fun x => (τ x).hom ≫ yoneda.map ((G.obj x).fiber.obj.of.obj.map ≫
        pullback.fst X.hom (G.obj x).base.hom)
      let R := fun x : C.CoGrothendieck => familyOf (T := x.base)
        ((r'.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (∀ x : C.CoGrothendieck,
        ∃ (k : x.base ⟶ S) (g : Over.mk k ⟶ H) (u : Over.mk k ⟶ U)
          (a : (L x).space.left.obj ⟶ yoneda.obj (U ⊗ X).left)
          (b : (R x).space.left.obj ⟶ yoneda.obj (U ⊗ X).left)
          (y : (R x).space.left.obj ⟶ yoneda.obj X.left),
          a ≫ yoneda.map (fst U X).left = (L x).space.hom.hom ≫ yoneda.map u.left ∧
          b ≫ yoneda.map (fst U X).left = (R x).space.hom.hom ≫ yoneda.map (g • u).left ∧
          a ≫ yoneda.map (snd U X).left = ev x ∧ b ≫ yoneda.map (snd U X).left = y ∧
          (familyHom (T := x.base) (cellAt β.hom ⟨op x.base⟩ x.fiber)).left.hom ≫
            b ≫ yoneda.map cover.left = a ≫ yoneda.map cover.left ∧
          ∀ σ : yoneda.obj x.base ⟶ (L x).space.left.obj,
            σ ≫ (L x).space.hom.hom = 𝟙 _ →
            ∀ z : Over.mk k ⟶ X, σ ≫ ev x = yoneda.map z.left →
              σ ≫ (familyHom (T := x.base) (cellAt α.hom ⟨op x.base⟩ x.fiber)).left.hom ≫ y =
                yoneda.map (g • z).left) →
      (∀ i, cellAt α.hom ⟨op (δ i).base⟩ (δ i).fiber =
        cellAt β.hom ⟨op (δ i).base⟩ (δ i).fiber) →
      ∀ x : C.CoGrothendieck,
        cellAt α.hom ⟨op x.base⟩ x.fiber = cellAt β.hom ⟨op x.base⟩ x.fiber := by
  intro W G L τ hτ d hb hm α β ev R hf hd
  let w := α ≪≫ β.symm
  have hw (x : C.CoGrothendieck) :
      cellAt w.hom ⟨op x.base⟩ x.fiber ≫ cellAt β.hom ⟨op x.base⟩ x.fiber =
        cellAt α.hom ⟨op x.base⟩ x.fiber :=
    congrArg (fun m => cellAt m ⟨op x.base⟩ x.fiber)
      (show w.hom ≫ β.hom = α.hom by simp [w])
  have hu : ∀ x : C.CoGrothendieck, cellAt w.hom ⟨op x.base⟩ x.fiber = 𝟙 _ := by
    refine familyCurveRigidOfSections P F δ rig r τ hτ d hb hm w ?_ ?_
    · intro x σ hσ
      obtain ⟨k,g,u,a,b,y,ha,hb',hx,hy,hl,hact⟩ := hf x
      obtain ⟨i, hi, hi', -⟩ := exists_total_iso_of_familyHom (W := x.base)
        (cellAt w.hom ⟨op x.base⟩ x.fiber)
      obtain ⟨j, hj, hj', -⟩ := exists_total_iso_of_familyHom (W := x.base)
        (cellAt α.hom ⟨op x.base⟩ x.fiber)
      have ee := mixedActionEvaluationAgreement h g u a b _ _ _ y ha hb' hx hy _ hl
        σ (σ ≫ i.hom) (σ ≫ j.hom) hσ
        ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) hi').trans hσ))
        ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) hj').trans hσ))
        (by rw [hi, hj, Category.assoc, ← familyHom_comp_left_hom, hw])
        (by intro z hz; rw [hj, Category.assoc]; exact hact σ hσ z hz)
      rw [hi, Category.assoc] at ee
      exact ee
    · intro i
      change cellAt α.hom _ _ ≫ cellAt β.inv _ _ = 𝟙 _
      rw [hd]
      exact congrArg (fun m => cellAt m ⟨op (δ i).base⟩ (δ i).fiber) β.hom_inv_id
  intro x
  exact (hw x).symm.trans ((congrArg (· ≫ cellAt β.hom ⟨op x.base⟩ x.fiber) (hu x)).trans
    (Category.id_comp _))

end HodgeAtoms.Stack
