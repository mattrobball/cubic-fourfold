module

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A permutation of a nonempty family of projections determines the map on
the underlying schemes of the relative powers. -/
theorem comp_powerReindex_left {B U : Scheme.{0}} (Y : Over B) (n : ℕ) (i : Fin n)
    (σ : Equiv.Perm (Fin n)) (f g : U ⟶ (∏ᶜ fun _ : Fin n => Y).left)
    (h : ∀ j, f ≫ (Pi.π (fun _ : Fin n => Y) j).left =
      g ≫ (Pi.π (fun _ : Fin n => Y) (σ j)).left) :
    f = g ≫ (Pi.lift (fun j : Fin n => Pi.π (fun _ : Fin n => Y) (σ j))).left := by
  let P := ∏ᶜ fun _ : Fin n => Y
  have hb : f ≫ P.hom = g ≫ P.hom := by
    calc
      f ≫ P.hom = f ≫ (Pi.π (fun _ : Fin n => Y) i).left ≫ Y.hom := by rw [Over.w]
      _ = g ≫ (Pi.π (fun _ : Fin n => Y) (σ i)).left ≫ Y.hom := by
        rw [← Category.assoc, h, Category.assoc]
      _ = g ≫ P.hom := by rw [Over.w]
  let F : Over.mk (g ≫ P.hom) ⟶ P := Over.homMk f hb
  let G : Over.mk (g ≫ P.hom) ⟶ P := Over.homMk g rfl
  have key : F = G ≫ Pi.lift (fun j : Fin n => Pi.π (fun _ : Fin n => Y) (σ j)) := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π]
    exact Over.OverMorphism.ext (h j)
  exact congrArg CommaMorphism.left key

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Intertwining the individual mixed evaluations up to isomorphism gives
the permutation of the represented evaluation product. -/
theorem IsStableMapMixedEvaluationProduct.ev_reindex
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) (B : Over S) (Y : Over B.left)
    (hM) (hP) (br) (yr) (ev)
    (h : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
    (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let A := a.mixed (stackActionQuotientForget G M.stack M.action)
    let D := a.mixed (stackActionQuotientForget G Z.stack Z.action)
    let ε := fun j => stackActionMixedQuotientMapAlong G M.stack M.action a.classifying Z.stack Z.action
      (stableMapChowEvaluation X T hT n β ρ j)
    ∀ R : StackOver.Hom A A,
      (∀ j, Nonempty (((show A.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor from R.left) ≫
        (show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from (ε j).left)) ≅
        (show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from (ε (σ j)).left))) →
      R.left.vcomp ev.left = ev.left.vcomp
        (schemeStackMap (Pi.lift (fun j : Fin n => Pi.π (fun _ : Fin n => Y) (σ j))).left) := by
  intro G M Z A D ε R hR
  obtain ⟨-, -, -, -, -, marks⟩ := h
  apply strongTrans_ofPresheaf_ext (P := yoneda.obj (∏ᶜ fun _ : Fin n => Y).left)
  intro V x
  let y := (R.left.app V).toFunctor.obj x
  refine comp_powerReindex_left Y n i σ ((ev.left.app V).toFunctor.obj y).down.as
    ((ev.left.app V).toFunctor.obj x).down.as ?_
  intro j
  have h₁ := congrArg (fun F => ((F.app V).toFunctor.obj y).down.as) (marks j)
  have h₂ := congrArg (fun F => ((F.app V).toFunctor.obj x).down.as) (marks (σ j))
  obtain ⟨e⟩ := hR j
  exact h₁.trans ((Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Y.left)
    ((yr.left.app V).toFunctor.map ((e.hom.as.app V).toNatTrans.app x))).trans h₂.symm)

end HodgeAtoms
