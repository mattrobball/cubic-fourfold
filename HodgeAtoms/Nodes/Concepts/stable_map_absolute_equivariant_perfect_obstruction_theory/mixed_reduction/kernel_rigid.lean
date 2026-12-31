module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_rigidity
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.groupSquarePoint.api

import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
public section
open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (map ι map_id_map)
attribute [local instance] CategoryTheory.uliftCategory
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- On the kernel pair of a connected scheme cover of a stack, a vertical
endomorphism of a family over the first projection with separated DM target
is the identity if it is the identity on the diagonal. -/
theorem kernelPairVerticalOfDiagonal
    {k : Type} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
    (hDM : IsDeligneMumford M.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack M)
    {E B : Scheme.{0}} (π : E ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π]
    {N : StackInGroupoids.{0}} (z : StackInGroupoids.Hom N (schemeStack B)) :
    let P := twoFibreProductStack z (schemeStackMap π)
    let q : StackInGroupoids.Hom P N := TauCeti.Stack.twoFiberProduct.fst.{1,0} z (schemeStackMap π)
    let R := twoFibreProductStack q q
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} q q
    ∀ (p : StackInGroupoids.Hom P M.X),
    let F := map a ⋙ map p
    ∀ (σ : F ⟶ F),
      (∀ x, (σ.app x).base = 𝟙 x.base) →
      (∀ x : P.toSchPseudofunctor.CoGrothendieck,
        σ.app ⟨x.base, ⟨x.fiber,x.fiber,Iso.refl _⟩⟩ = 𝟙 _) →
      ∀ y, σ.app y = 𝟙 _ := by
  intro P q R a p F σ hσ he
  let v := fun x : P.toSchPseudofunctor.CoGrothendieck => x.fiber.snd.down.as
  have hv {x y : P.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) : f.base ≫ v y = v x :=
    (Discrete.eq_of_hom f.fiber.snd).symm
  let pair (x : P.toSchPseudofunctor.CoGrothendieck) (f : x.base ⟶ E)
      (hf : f ≫ π = v x ≫ π) : R.toSchPseudofunctor.CoGrothendieck :=
    ⟨x.base, ⟨x.fiber, ⟨x.fiber.fst, ⟨⟨f⟩⟩,
      x.fiber.iso ≪≫ eqToIso (ULift.ext (Discrete.ext hf.symm))⟩, Iso.refl _⟩⟩
  have rig := totalVerticalOfDiagonal hDM hSep (P := P) p π v hv
    (fun x f _ hf _ => σ.app (pair x f hf))
    (fun x f _ hf _ => hσ (pair x f hf)) (by
      intro x y l f g h i h' i'
      let A := pair x (l.base ≫ f) h'
      let D := pair y f h
      let m : A ⟶ D := ⟨l.base, ⟨l.fiber, ⟨l.fiber.fst, 𝟙 _, Discrete.hom_eq⟩, by
        change l.fiber.fst ≫ (𝟙 _ ≫
          (N.toSchPseudofunctor.map l.base.op.toLoc).toFunctor.map (𝟙 y.fiber.fst) ≫ 𝟙 _) =
          𝟙 _ ≫ l.fiber.fst
        have unit (X : N.toSchPseudofunctor.obj ⟨op x.base⟩) :
            𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by simp
        rw [CategoryTheory.Functor.map_id]
        exact (congrArg (l.fiber.fst ≫ ·) (unit _)).trans
          ((Category.comp_id l.fiber.fst).trans (Category.id_comp _).symm)⟩⟩
      have em : (map a).map m = l := by
        ext1
        · rfl
        · rfl
      have hn := σ.naturality m
      change (map p).map ((map a).map m) ≫ _ = _ ≫ (map p).map ((map a).map m) at hn
      rw [em] at hn
      exact hn) (by
        intro x
        have eq : pair x (v x) rfl = ⟨x.base, ⟨x.fiber,x.fiber,Iso.refl _⟩⟩ := by
          dsimp only [pair,v]
          simp only [eqToIso_refl]
          have e : x.fiber.iso ≪≫ Iso.refl _ = x.fiber.iso := Iso.trans_refl _
          rw [e]
          rfl
        exact (show ∀ y, y = _ → σ.app y = 𝟙 _ from fun y hy => hy.symm ▸ he x) _ eq)
  intro y
  let x : P.toSchPseudofunctor.CoGrothendieck := ⟨y.base,y.fiber.fst⟩
  let f := y.fiber.snd.snd.down.as
  have hf : f ≫ π = v x ≫ π :=
    (Discrete.eq_of_hom y.fiber.snd.iso.inv).trans
      ((Discrete.eq_of_hom ((z.app ⟨op y.base⟩).toFunctor.map y.fiber.iso.inv)).trans
        (Discrete.eq_of_hom y.fiber.fst.iso.hom))
  let j : (pair x f hf).fiber ⟶ y.fiber :=
    ⟨𝟙 _, ⟨y.fiber.iso.hom, 𝟙 _, Discrete.hom_eq⟩, by simp [pair, q]; rfl⟩
  let ιR := Pseudofunctor.CoGrothendieck.ι R.toSchPseudofunctor y.base
  have ha : (map a).map (ιR.map j) = 𝟙 x := by
    rw [cgMap_ι_map]
    exact (Pseudofunctor.CoGrothendieck.ι P.toSchPseudofunctor y.base).map_id x.fiber
  have hn := σ.naturality (ιR.map j)
  change (map p).map ((map a).map (ιR.map j)) ≫ σ.app y =
    σ.app (pair x f hf) ≫ (map p).map ((map a).map (ιR.map j)) at hn
  rw [ha, (map p).map_id x] at hn
  change 𝟙 ((map p).obj x) ≫ σ.app y = σ.app (pair x f hf) ≫ 𝟙 ((map p).obj x) at hn
  exact (Category.id_comp (σ.app y)).symm.trans (hn.trans
    ((Category.comp_id (σ.app (pair x f hf))).trans (rig x f f hf hf)))

end HodgeAtoms
