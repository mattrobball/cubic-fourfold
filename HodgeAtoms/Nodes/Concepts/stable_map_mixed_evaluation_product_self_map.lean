module

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product

/-!
# Self-maps of the evaluation product that preserve the evaluation map
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

local notation "diag[" Y "," n "," i "]" =>
  (Pi.lift (fun _ : Fin n => Pi.π (fun _ : Fin n => Y) i) :
    (∏ᶜ fun _ : Fin n => Y) ⟶ ∏ᶜ fun _ : Fin n => Y)

/-- Every component of the self-map of a power with all components equal to the component `i`
is the component `i`. -/
theorem powerDiagonal_π {B : Scheme.{0}} (Y : Over B) (n : ℕ) (i j : Fin n) :
    diag[Y, n, i] ≫ Pi.π (fun _ : Fin n => Y) j = Pi.π (fun _ : Fin n => Y) i :=
  by simp

/-- A morphism of schemes to a power of `Y` over `B` whose components all agree is unchanged by
the diagonal self-map of the power. -/
theorem comp_powerDiagonal_left {B U : Scheme.{0}} (Y : Over B) (n : ℕ) (i : Fin n)
    (f : U ⟶ (∏ᶜ fun _ : Fin n => Y).left)
    (h : ∀ j, f ≫ (Pi.π (fun _ : Fin n => Y) j).left = f ≫ (Pi.π (fun _ : Fin n => Y) i).left) :
    f ≫ diag[Y, n, i].left = f := by
  let F : Over.mk (f ≫ (∏ᶜ fun _ : Fin n => Y).hom) ⟶ ∏ᶜ fun _ : Fin n => Y := Over.homMk f rfl
  have key : F ≫ diag[Y, n, i] = F := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, powerDiagonal_π]
    apply Over.OverMorphism.ext
    exact (h j).symm
  exact congrArg (fun g => CommaMorphism.left g) key

/-- The previous statement for the points of the stack represented by the power. -/
theorem schemeStackMap_powerDiagonal_obj {B : Scheme.{0}} (Y : Over B) (n : ℕ) (i : Fin n)
    (U : Scheme.{0})
    (y : (schemeStack (∏ᶜ fun _ : Fin n => Y).left).toSchPseudofunctor.obj ⟨op U⟩)
    (h : ∀ j, ((schemeStackMap (Pi.π (fun _ : Fin n => Y) j).left).app ⟨op U⟩).toFunctor.obj y =
      ((schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left).app ⟨op U⟩).toFunctor.obj y) :
    ((schemeStackMap diag[Y, n, i].left).app ⟨op U⟩).toFunctor.obj y = y := by
  obtain ⟨⟨f⟩⟩ := y
  have key := comp_powerDiagonal_left Y n i f fun j =>
    congrArg (fun z => (ULift.down z).as) (h j)
  exact congrArg (fun g => ULift.up (Discrete.mk g)) key

/-- If all marked evaluations of the mixed stable map stack agree, then the evaluation map to the
power of the associated bundle is unchanged, on objects, by the diagonal self-map of the power. -/
theorem IsStableMapMixedEvaluationProduct.ev_powerDiagonal
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) (B : Over S) (Y : Over B.left)
    (hM) (hP) (br) (yr) (ev)
    (h : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev) (i : Fin n)
    (hi : ∀ j, stableMapChowEvaluation X T hT n β ρ j = stableMapChowEvaluation X T hT n β ρ i)
    (U : Scheme.{0}) (x) :
    ((schemeStackMap diag[Y, n, i].left).app ⟨op U⟩).toFunctor.obj
        ((ev.left.app ⟨op U⟩).toFunctor.obj x) = (ev.left.app ⟨op U⟩).toFunctor.obj x := by
  obtain ⟨-, -, -, -, -, hmarks⟩ := h
  have hcomp (j : Fin n) :
      ev.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Y) j).left) =
        ev.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left) := by
    refine (hmarks j).trans (Eq.trans ?_ (hmarks i).symm)
    rw [hi j]
  have hobj (j : Fin n) := congrArg (fun F => (F.app ⟨op U⟩).toFunctor.obj x) (hcomp j)
  have hobj' (j : Fin n) :
      ((schemeStackMap (Pi.π (fun _ : Fin n => Y) j).left).app ⟨op U⟩).toFunctor.obj
          ((ev.left.app ⟨op U⟩).toFunctor.obj x) =
        ((schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left).app ⟨op U⟩).toFunctor.obj
          ((ev.left.app ⟨op U⟩).toFunctor.obj x) := hobj j
  exact schemeStackMap_powerDiagonal_obj Y n i U _ hobj'

end HodgeAtoms
