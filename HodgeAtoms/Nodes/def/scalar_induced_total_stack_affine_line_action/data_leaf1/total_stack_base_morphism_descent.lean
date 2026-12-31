module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompInv.api
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public section

open CategoryTheory Opposite Pseudofunctor

namespace HodgeAtoms.Stack

universe vc uc v u

/-- The base components of a morphism of total descent data descend uniquely. -/
@[blueprint "total_stack_base_morphism_descent"]
theorem totalStack_baseMorphismDescent {C : Type uc} [Category.{vc, uc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hX : X.IsStack K) {S : C} (R : Sieve S) (hR : R ∈ K S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E') :
    ∃! a : E.base ⟶ E'.base,
      ∀ f : R.arrows.category,
        (X.map f.obj.hom.op.toLoc).toFunctor.map a = (φ.hom f).base := by
  classical
  -- `DX` is the descent-data functor of `X` for the arrows of the sieve; since `X` is a stack
  -- and `R` covers, it is fully faithful.
  set DX : X.obj ⟨op S⟩ ⥤ X.DescentData (fun f : R.arrows.category => f.obj.hom) :=
    X.toDescentData (fun f : R.arrows.category => f.obj.hom) with hDXdef
  have hFF : DX.FullyFaithful := by
    haveI hpre : X.IsPrestack K := hX.toIsPrestack
    exact (isPrestackFor' (F := X) (J := K) R hR).fullyFaithful
  -- The base components of the comparison morphisms of the total stack are the comparison
  -- morphisms of `X` at the base object.
  have hbase : ∀ ⦃T₁ Y : C⦄ (u : T₁ ⟶ S) (s : Y ⟶ T₁) (q : Y ⟶ S) (hq : s ≫ u = q)
      (Z : (totalStack P).obj ⟨op S⟩),
      (((totalStack P).mapComp' u.op.toLoc s.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
          Z).base =
        ((X.mapComp' u.op.toLoc s.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app Z.base) ∧
      (((totalStack P).mapComp' u.op.toLoc s.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app
          Z).base =
        ((X.mapComp' u.op.toLoc s.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app Z.base) := by
    intro T₁ Y u s q hq Z
    subst hq
    have heqT := Pseudofunctor.mapComp'_eq_mapComp (F := totalStack P)
      (f := u.op.toLoc) (g := s.op.toLoc)
    have heqX := Pseudofunctor.mapComp'_eq_mapComp (F := X)
      (f := u.op.toLoc) (g := s.op.toLoc)
    constructor
    · show (((totalStack P).mapComp' u.op.toLoc s.op.toLoc (u.op.toLoc ≫ s.op.toLoc)
          _).inv.toNatTrans.app Z).base =
        ((X.mapComp' u.op.toLoc s.op.toLoc (u.op.toLoc ≫ s.op.toLoc)
          _).inv.toNatTrans.app Z.base)
      rw [heqT, heqX]
      exact totalStackMapCompInv_base P u s Z
    · show (((totalStack P).mapComp' u.op.toLoc s.op.toLoc (u.op.toLoc ≫ s.op.toLoc)
          _).hom.toNatTrans.app Z).base =
        ((X.mapComp' u.op.toLoc s.op.toLoc (u.op.toLoc ≫ s.op.toLoc)
          _).hom.toNatTrans.app Z.base)
      rw [heqT, heqX]
      exact congrArg Pseudofunctor.CoGrothendieck.Hom.base (totalStackMapCompHom_eq P u s Z)
  -- Step 1: the base components of `φ` satisfy the descent condition for `X`.
  have hcomm : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : R.arrows.category⦄ (f₁ : Y ⟶ i₁.obj.left)
      (f₂ : Y ⟶ i₂.obj.left) (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      (X.map f₁.op.toLoc).toFunctor.map (φ.hom i₁).base ≫
        (DX.obj E'.base).hom q f₁ f₂ =
      (DX.obj E.base).hom q f₁ f₂ ≫ (X.map f₂.op.toLoc).toFunctor.map (φ.hom i₂).base := by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    have hφ := φ.comm q f₁ f₂ hf₁ hf₂
    have hb := congrArg (Pseudofunctor.CoGrothendieck.Hom.base) hφ
    -- split the base projections of the two composites
    have hb' : (((totalStack P).map f₁.op.toLoc).toFunctor.map (φ.hom i₁)).base ≫
        ((((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E' |>.hom q f₁ f₂ hf₁ hf₂)).base =
        ((((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E |>.hom q f₁ f₂ hf₁ hf₂)).base ≫
          (((totalStack P).map f₂.op.toLoc).toFunctor.map (φ.hom i₂)).base :=
      ((Pseudofunctor.CoGrothendieck.categoryStruct_comp_base
          (f := ((totalStack P).map f₁.op.toLoc).toFunctor.map (φ.hom i₁))
          (g := (((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E' |>.hom q f₁ f₂ hf₁ hf₂))).symm.trans hb).trans
        (Pseudofunctor.CoGrothendieck.categoryStruct_comp_base
          (f := (((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E |>.hom q f₁ f₂ hf₁ hf₂))
          (g := ((totalStack P).map f₂.op.toLoc).toFunctor.map (φ.hom i₂)))
    -- unfold the comparison bases and the map bases (all definitional)
    rw [show ((((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E' |>.hom q f₁ f₂ hf₁ hf₂)).base =
          ((((totalStack P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
              E' ≫
            ((totalStack P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app
              E')).base from rfl,
      show ((((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E |>.hom q f₁ f₂ hf₁ hf₂)).base =
          (((totalStack P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
              E).base ≫
            (((totalStack P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app
              E).base from rfl,
      show (((totalStack P).map f₁.op.toLoc).toFunctor.map (φ.hom i₁)).base =
            (X.map f₁.op.toLoc).toFunctor.map (φ.hom i₁).base from rfl,
      show (((totalStack P).map f₂.op.toLoc).toFunctor.map (φ.hom i₂)).base =
            (X.map f₂.op.toLoc).toFunctor.map (φ.hom i₂).base from rfl] at hb'
    -- split the two composite base projections
    rw [show ((((totalStack P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
          E' ≫
        ((totalStack P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app
          E')).base =
        (((totalStack P).mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
          E').base ≫
          (((totalStack P).mapComp' i₂.obj.hom.op.toLoc f₂.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app
            E').base from
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base _ _] at hb'
    -- the base components of the total stack comparisons are those of `X`
    rw [(hbase i₁.obj.hom f₁ q hf₁ E').1] at hb'
    rw [(hbase i₂.obj.hom f₂ q hf₂ E').2] at hb'
    rw [(hbase i₁.obj.hom f₁ q hf₁ E).1] at hb'
    exact hb'.trans (congrArg
      (fun w => (((X.mapComp' i₁.obj.hom.op.toLoc f₁.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app
        E.base) ≫ w) ≫ (X.map f₂.op.toLoc).toFunctor.map (φ.hom i₂).base)
      (hbase i₂.obj.hom f₂ q hf₂ E).2)
  -- Step 2: descend along the cover `R` using full+faithfulness of `DX`.
  set ψ : DX.obj E.base ⟶ DX.obj E'.base := ⟨fun f => (φ.hom f).base, hcomm⟩ with hψdef
  refine ⟨hFF.preimage ψ, ?_, ?_⟩
  · intro f
    have h2 : (DX.map (hFF.preimage ψ)).hom f = ψ.hom f := by rw [hFF.map_preimage ψ]
    rw [show (DX.map (hFF.preimage ψ)).hom f =
          (X.map f.obj.hom.op.toLoc).toFunctor.map (hFF.preimage ψ) from rfl] at h2
    exact h2
  · intro b hbprop
    have h1 : DX.map b = ψ := by
      apply Pseudofunctor.DescentData.hom_ext
      intro f
      show (X.map f.obj.hom.op.toLoc).toFunctor.map b = ψ.hom f
      rw [hbprop f]
    have h2 := hFF.preimage_map b
    rw [h1] at h2
    exact h2.symm

end HodgeAtoms.Stack
