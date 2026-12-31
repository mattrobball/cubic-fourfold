module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.scheme
import HodgeAtoms.Nodes.Concepts.slice_test_marking_structure_morphism

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The relative stable family furnished by the principal chart lies
over the canonical projection to the quotient of the good pair. -/
theorem mixedChartOverBase {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    {Y : Scheme.{0}} (sY : Y ⟶ a.pair.quotient.left) (n : ℕ) :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let G := (a.mixed q).X.toSchPseudofunctor
    let z := (a.principalProjection q).left
    let F := stableMapSlicePseudofunctor sY n
    let D := InducedCategory G.CoGrothendieck (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    ∀ (_hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
      (W : D ⥤ F.CoGrothendieck) (R : D ⥤ Scheme.{0})
      (χ : R ≅ inducedFunctor (map z).obj ⋙ forget G)
      (r : ∀ x, R.obj x ⟶ a.pair.quotient.left)
      (b : ∀ x, (W.obj x).base = Over.mk (r x))
      (_hb : ∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
        (eqToHom (b x)).left ≫ R.map f)
      (_hr : ∀ x : C.CoGrothendieck, r (K.obj x) = χ.hom.app (K.obj x) ≫
        x.fiber.snd.down.as ≫ a.pair.torsorObject.π.left),
      ∃ Φ : G ⟶ sliceExtension F,
        Nonempty ((Φ ≫ sliceToBase F) ≅ (StackOver.twoFibreProductSnd q a.classifying).left) ∧
        ∃ chartIso : map (z ≫ Φ) ⋙ sliceExtensionTotalComparison F ≅ K ⋙ W,
          ∀ x, (chartIso.hom.app x).base.left ≫ (eqToHom (b (K.obj x))).left ≫
            χ.hom.app (K.obj x) =
            (sliceExtensionTotalComparisonProjection F).hom.app ((map (z ≫ Φ)).obj x) := by
  intro C G z F D K hF W R χ r b hb hr
  obtain ⟨Φ, j, hj⟩ := relativeStableFamilyOfMarkedChart a q sY n hF W R χ r b hb
  refine ⟨Φ, ?_, j, hj⟩
  obtain ⟨i, hi⟩ := mixedChartBaseMark F W R _ χ r b hb
  let θ : (K ⋙ W) ⋙ totalProj F ≅ map (z ≫ Φ) ⋙ forget (sliceExtension F) :=
    Functor.isoWhiskerLeft K i
  have he (x) : θ.hom.app x =
      (eqToHom (b (K.obj x))).left ≫ χ.hom.app (K.obj x) := hi (K.obj x)
  have h := sliceTestMarkingStructureMorphism F (map (z ≫ Φ)) (K ⋙ W) j θ
    (fun x => by rw [he]; exact hj x)
  apply goodPairPrincipalProjection_scheme_ext a q (Φ ≫ sliceToBase F)
  intro x
  apply (cancel_epi (θ.hom.app x)).mp
  refine (h x).trans ?_
  rw [he, Category.assoc, ← hr]
  exact (Over.w (eqToHom (b (K.obj x)))).symm

end HodgeAtoms
