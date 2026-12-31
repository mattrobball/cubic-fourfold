module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.gSq
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory


/-- A point of the scheme product obtained from a point of the stack square. -/
def groupSquarePoint {S : Scheme.{u}} (G : Over S) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (gSq (G := G)).toSchPseudofunctor.obj V) :
    Over.mk (x.fst.down.as ≫ G.hom) ⟶ G ⊗ G :=
  CartesianMonoidalCategory.lift (Over.homMk x.fst.down.as rfl)
    (Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv))

/-- Multiplication on the stack square of a group scheme, via its scheme product. -/
def groupSquareMultiplication {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    StackInGroupoids.Hom (gSq (G := G)) (schemeStack G.left) :=
  schemeStackHomOfPoints (fun V x => ((groupSquarePoint G V x) ≫ μ[G]).left)
    (by
      intro V x y k
      have hx := Discrete.eq_of_hom k.fst
      have hy := Discrete.eq_of_hom k.snd
      have hxy : x = y := by
        cases x
        cases y
        cases ULift.ext (Discrete.ext hx)
        cases ULift.ext (Discrete.ext hy)
        congr 1
        exact Iso.ext Discrete.hom_eq
      cases hxy
      rfl)
    (by
      intro V W v x
      let a := x.fst.down.as
      let r : Over.mk ((v.as.unop ≫ a) ≫ G.hom) ⟶ Over.mk (a ≫ G.hom) :=
        Over.homMk v.as.unop (Category.assoc v.as.unop a G.hom).symm
      let g₁ : Over.mk (a ≫ G.hom) ⟶ G := Over.homMk x.fst.down.as rfl
      let g₂ : Over.mk (a ≫ G.hom) ⟶ G :=
        Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)
      have h : groupSquarePoint G W (((gSq (G := G)).toSchPseudofunctor.map v).toFunctor.obj x) =
          r ≫ groupSquarePoint G V x := by
        apply CartesianMonoidalCategory.hom_ext
        · refine (CartesianMonoidalCategory.lift_fst _ _).trans ?_
          trans r ≫ g₁
          · apply Over.OverMorphism.ext
            rfl
          · exact (congrArg (r ≫ ·) (CartesianMonoidalCategory.lift_fst g₁ g₂)).symm.trans
              (Category.assoc r (groupSquarePoint G V x) (fst G G)).symm
        · refine (CartesianMonoidalCategory.lift_snd _ _).trans ?_
          trans r ≫ g₂
          · apply Over.OverMorphism.ext
            rfl
          · exact (congrArg (r ≫ ·) (CartesianMonoidalCategory.lift_snd g₁ g₂)).symm.trans
              (Category.assoc r (groupSquarePoint G V x) (snd G G)).symm
      exact congrArg (fun k => (k ≫ μ[G]).left) h)






end HodgeAtoms
