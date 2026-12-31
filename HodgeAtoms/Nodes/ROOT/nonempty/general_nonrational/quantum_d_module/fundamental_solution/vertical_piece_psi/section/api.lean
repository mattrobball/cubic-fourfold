module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
/-- A pointed evaluation test may use the labelled arrows on the full image,
with the evaluation square and the marked recovery on chart arrows. -/
theorem verticalPointedTest (G : Grp (Over S)) (X₀ : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X₀.val)
    {C M : SchPseudofunctor.{0}} (z₀ : C ⟶ M)
    (W : M.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let z := map z₀
    let F := X₀.val
    let hF := X₀.property.1
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let D := InducedCategory M.CoGrothendieck z.obj
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    let R := W ⋙ forget _
    let B := (J ⋙ R) ⋙ forget H
    let U := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (t : H.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (s : (z ⋙ R) ⋙ forget H ⟶ (z ⋙ R) ⋙ U)
      (_hs : s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _),
    let p (x : D) : B.obj x ⟶ ((torsorTotalSpace G).obj t).X := s.app x ≫ U.map (r.app (J.obj x))
    ∀ (χ : B ⋙ Over.forget S ≅ J ⋙ forget M)
      (R₀ : (C ⟶ sliceExtension X₀.val) → Prop),
    let L := (yonedaGrp.obj G).singleObjSection.toFunctor
    ((∀ {x y} (f : x ⟶ y), B.map f ≫ p y ≫ t.fiber.π = p x ≫ t.fiber.π) →
    ∀ m' : ∀ x, A.action.obj ⟨L.obj (op (B.obj x))⟩,
      let Z (x : D) : LabelledTotal A.action := ⟨op (L.obj (op (B.obj x))), m' x⟩
      ∀ c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y),
      (∀ x, c (𝟙 x) = 𝟙 _) →
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g) →
      (∀ {x y} (f : x ⟶ y), ∃ g : B.obj x ⟶ G.X,
        g • p x = B.map f ≫ p y ∧
        (c f).base.unop = ⟨(B.map f).op, (show B.obj x ⟶ G.X from g⁻¹)⟩) →
      (letI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
       let T := grothSectionFunctor A.action (unopUnop _)
       ∃ e : ∀ x, T.obj (op (Z x)) = (W.obj (J.obj x)).fiber.val.obj (unitLabel (s.app x)),
         ∀ {a b : D} (f : a ⟶ b), let m := W.map (J.map f)
           ∃ δ : unitLabel (s.app b) ⟶
             (schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj (unitLabel (s.app a)),
             T.map (c f).op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map m.fiber).app
               (unitLabel (s.app a)) = eqToHom (e b) ≫ (W.obj (J.obj b)).fiber.val.map δ) →
      ∀ (g : C ⟶ sliceExtension X₀.val),
      let T := map g ⋙ sliceExtensionTotalComparison X₀.val
      (∀ m : ∀ x, F.obj ⟨op (B.obj (K.obj x))⟩,
      let X (x : C.CoGrothendieck) : F.CoGrothendieck := ⟨B.obj (K.obj x), m x⟩
      ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z (K.obj x) ⟶ Z (K.obj y)) → Prop)
        (_q : unitLabelledPointRecovery (yonedaGrp.obj G) A (K ⋙ B) m (fun x => m' (K.obj x)) Q),
      ∃ i : ∀ x, T.obj x ≅ X x,
        (∀ x, (i x).hom.base.left ≫ χ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection X₀.val).hom.app ((map g).obj x)) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ T.map f ≫ (i y).hom) (c (K.map f))) → R₀ g) →
      pointedEvaluationDiagramTest G X₀ A (z ⋙ W) s (Functor.isoWhiskerLeft K χ) R₀ := by
  intro z F hF H D J K R B U t r s hs p χ R₀ L step
  obtain ⟨hb, m, c, hi, hc, hl, hδ, hrec⟩ := verticalPointedDiagram G A hF z W t r s hs
  unfold pointedEvaluationDiagramTest
  intro ev unit mark g j hj
  refine step hb m c hi hc hl hδ g ?_
  intro m' X Q hQ
  obtain ⟨i, bi, ni⟩ := hrec m' Q hQ _ j
  refine ⟨i, ?_, ni⟩
  intro x
  rw [bi]
  exact sliceChartMarking_app unit.property (Functor.isoWhiskerLeft K χ) g j hj x

end HodgeAtoms
