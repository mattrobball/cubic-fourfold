module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange_nat_hq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange_nat_hiso
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullback_small_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}
  {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (T : Scheme.{u}) (t : yoneda.obj T ⟶ U₁.V.obj)
  (R : SpaceRep U₂.v
    (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v))

/-- Naturality of the base-change map to the chart fibre product: restricting along `w`
in the second-chart base change and then mapping to the fibre product is the same as
mapping first and then restricting in the fibre product. -/
@[blueprint "chart_fibre_fst_scheme_basechange_nat"]
theorem chartFibreFst_schemeBaseChangeNat {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
    (x : R.space.obj b) :
    (⟨Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x))),
        Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b'))
              from ⟨⟨R.space.map w x⟩⟩)).fst),
        ((R.equiv b').obj
          (show ULift.{u + 1} (Discrete (R.space.obj b'))
            from ⟨⟨R.space.map w x⟩⟩)).iso.symm⟩ :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)) =
    (chartFibrePresheaf U₁ U₂).map w
      (⟨Discrete.mk (t.app b (R.toBase.app b x)),
        Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor)) := by
  -- The source point as a pullback object of the two chart maps at `b`
  let qB : CategoricalPullback (U₁.v.app ⟨b⟩).toFunctor (U₂.v.app ⟨b⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk (t.app b (R.toBase.app b x))),
      ULift.up (Discrete.mk (pt (U₂.V.obj)
        ((R.equiv b).obj
          (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)),
      ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩
  have key :
      (chartFibrePresheaf U₁ U₂).map w
        (⟨Discrete.mk (t.app b (R.toBase.app b x)),
          Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b).obj
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor)) =
        (⟨Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x))),
          Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b').obj
              (show ULift.{u + 1} (Discrete (R.space.obj b'))
                from ⟨⟨R.space.map w x⟩⟩)).fst),
          ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b'))
              from ⟨⟨R.space.map w x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)) := by
    simp only [chartFibrePresheaf, TypeCat.ofHom]
    -- the 2-fibre product restriction, its two legs and structure isomorphism
    let q' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB
    have hfst : q'.fst.down =
        Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x))) := by
      have happ :
          (U₁.V.obj).map w.unop.op (t.app b (R.toBase.app b x)) =
            t.app b' ((yoneda.obj T).map w.unop.op (R.toBase.app b x)) := by
        simpa using (NatTrans.naturality_apply t w (R.toBase.app b x)).symm
      change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB).fst.down = _
      simp only [TauCeti.Stack.twoFiberProduct.map]
      show Discrete.mk (pt (U₁.V.obj)
        (((CategoryTheory.Pseudofunctor.ofPresheaf (U₁.V.obj)).map w.toLoc).toFunctor.obj
          (show (Pseudofunctor.ofPresheaf (U₁.V.obj)).obj ⟨b⟩ from
            (⟨Discrete.mk (t.app b (R.toBase.app b x))⟩)))) = _
      rw [show w.toLoc = (Quiver.Hom.op w.unop).toLoc from rfl, pt_map]
      have hyon : R.toBase.app b' (R.space.map w x) = (yoneda.obj T).map w.unop.op (R.toBase.app b x) :=
        NatTrans.naturality_apply R.toBase w x
      exact congrArg Discrete.mk (happ.trans (congrArg (t.app b') hyon.symm))
    have hsnd : q'.snd.down = Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b'))
              from ⟨⟨R.space.map w x⟩⟩)).fst) := by
      change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v w).obj qB).snd.down = _
      simp only [TauCeti.Stack.twoFiberProduct.map]
      show Discrete.mk (pt (U₂.V.obj)
        (((CategoryTheory.Pseudofunctor.ofPresheaf (U₂.V.obj)).map w.toLoc).toFunctor.obj
          (show (Pseudofunctor.ofPresheaf (U₂.V.obj)).obj ⟨b⟩ from
            (⟨Discrete.mk (pt (U₂.V.obj)
              ((R.equiv b).obj
                (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst)⟩)))) = _
      rw [show w.toLoc = (Quiver.Hom.op w.unop).toLoc from rfl, pt_map]
      have hn := (R.naturality w).hom.app
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
      have hleg := hom_eq U₂.V.obj hn.fst
      -- the two ends are `U₂.V` applied to the point and the point at `b'`
      have hL : pt U₂.V.obj
          ((((Pseudofunctor.ofPresheaf R.space).map w.toLoc).toFunctor ⋙ R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst =
          pt U₂.V.obj ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨R.space.map w x⟩⟩)).fst := by
        rfl
      rw [hL] at hleg
      exact congrArg Discrete.mk hleg.symm
    have hq : ((chartFibrePresheaf U₁ U₂).map w
        (⟨Discrete.mk (t.app b (R.toBase.app b x)),
          Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b).obj
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor))) =
        (⟨q'.fst.down, q'.snd.down, q'.iso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)) :=
      chartFibreFst_schemeBaseChangeNat_hq U₁ U₂ T t R w x
    let y := R.space.map w x
    let s' := (R.equiv b').obj
      (show ULift.{u + 1} (Discrete (R.space.obj b')) from ⟨⟨y⟩⟩)
    have hiso : q'.iso.hom ≍ s'.iso.inv :=
      chartFibreFst_schemeBaseChangeNat_hiso U₁ U₂ T t R w x
    -- assemble: the three components agree
    have hfst' : q'.fst.down.as = t.app b' (R.toBase.app b' (R.space.map w x)) :=
      congrArg Discrete.as hfst
    have hsnd' : q'.snd.down.as =
        pt (U₂.V.obj) ((R.equiv b').obj
          (show ULift.{u + 1} (Discrete (R.space.obj b'))
            from ⟨⟨R.space.map w x⟩⟩)).fst :=
      congrArg Discrete.as hsnd
    apply categoricalPullback_small_eq_of_hom
      (c := (⟨q'.fst.down, q'.snd.down, q'.iso⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)))
      (d := (⟨Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x))),
        Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b'))
              from ⟨⟨R.space.map w x⟩⟩)).fst),
        ((R.equiv b').obj
          (show ULift.{u + 1} (Discrete (R.space.obj b'))
            from ⟨⟨R.space.map w x⟩⟩)).iso.symm⟩ :
        CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor)))
    refine ⟨⟨hfst'⟩, ⟨hsnd'⟩, ?_⟩
    have hDisc1 : (⟨hfst'⟩ : q'.fst.down ⟶
        Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x)))) =
        CategoryTheory.eqToHom hfst :=
      Discrete.hom_eq
    have hDisc2 : (⟨hsnd'⟩ : q'.snd.down ⟶
        Discrete.mk (pt (U₂.V.obj)
          ((R.equiv b').obj
            (show ULift.{u + 1} (Discrete (R.space.obj b'))
              from ⟨⟨R.space.map w x⟩⟩)).fst)) =
        CategoryTheory.eqToHom hsnd :=
      Discrete.hom_eq
    rw [hDisc1, hDisc2,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map]
    have hX1 : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj q'.fst.down =
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj
          (Discrete.mk (t.app b' (R.toBase.app b' (R.space.map w x)))) :=
      congrArg ((CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj) hfst
    have hX2 : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj q'.snd.down =
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj
          (Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b').obj
              (show ULift.{u + 1} (Discrete (R.space.obj b'))
                from ⟨⟨R.space.map w x⟩⟩)).fst)) :=
      congrArg ((CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).obj) hsnd
    show CategoryTheory.eqToHom hX1 ≫ s'.iso.inv = q'.iso.hom ≫ CategoryTheory.eqToHom hX2
    have key2 : s'.iso.inv =
        CategoryTheory.eqToHom hX1.symm ≫ q'.iso.hom ≫ CategoryTheory.eqToHom hX2 := by
      apply (CategoryTheory.conj_eqToHom_iff_heq s'.iso.inv q'.iso.hom hX1.symm hX2.symm).mpr
      exact hiso.symm
    have w1 : CategoryTheory.eqToHom hX1 ≫ s'.iso.inv =
        CategoryTheory.eqToHom hX1 ≫
          (CategoryTheory.eqToHom hX1.symm ≫ q'.iso.hom ≫ CategoryTheory.eqToHom hX2) :=
      congrArg (fun x => CategoryTheory.eqToHom hX1 ≫ x) key2
    have w2 : CategoryTheory.eqToHom hX1 ≫
          (CategoryTheory.eqToHom hX1.symm ≫ q'.iso.hom ≫ CategoryTheory.eqToHom hX2)
        = (CategoryTheory.eqToHom hX1 ≫ CategoryTheory.eqToHom hX1.symm) ≫
            q'.iso.hom ≫ CategoryTheory.eqToHom hX2 :=
      (Category.assoc _ _ _).symm
    have w3 : (CategoryTheory.eqToHom hX1 ≫ CategoryTheory.eqToHom hX1.symm) ≫
          q'.iso.hom ≫ CategoryTheory.eqToHom hX2
        = ((CategoryTheory.eqToHom hX1 ≫ CategoryTheory.eqToHom hX1.symm) ≫ q'.iso.hom) ≫
            CategoryTheory.eqToHom hX2 :=
      (Category.assoc _ _ _).symm
    have w4 : ((CategoryTheory.eqToHom hX1 ≫ CategoryTheory.eqToHom hX1.symm) ≫ q'.iso.hom) ≫
          CategoryTheory.eqToHom hX2
        = ((𝟙 ((CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj q'.fst.down) ≫ q'.iso.hom) ≫ CategoryTheory.eqToHom hX2) := by
        rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
    have w5 : ((𝟙 ((CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).obj q'.fst.down) ≫ q'.iso.hom) ≫ CategoryTheory.eqToHom hX2)
        = q'.iso.hom ≫ CategoryTheory.eqToHom hX2 := by
      erw [Category.id_comp]
      rfl
    exact w1.trans (w2.trans (w3.trans (w4.trans w5)))
  exact key.symm

end HodgeAtoms.Stack
