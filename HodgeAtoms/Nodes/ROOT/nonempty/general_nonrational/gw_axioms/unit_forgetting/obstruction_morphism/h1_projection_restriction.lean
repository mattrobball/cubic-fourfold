module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Project a lifted cone along either leg, retaining the original components. -/
theorem forgettingProjectionRestriction
    {S : Scheme.{0}}
    (A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (L : F ⟶ A.comp V) (P : V ⟶ M) (i : G ⟶ A.comp M)
    (e : F.comp catULift.{1} ⟶ U) (p : U ⟶ G.comp catULift.{1})
    (W : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (j : U ⟶ A.comp W) (E : W ⟶ V.comp catULift.{1})
    (K : ∀ a, (liftStrongTrans.{1} L).app a ≅ (e ≫ j ≫ A.whiskerLeft E).app a)
    (hK : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F.comp catULift.{1}).map f ◁ (K b).hom ≫ ((e ≫ j ≫ A.whiskerLeft E).naturality f).hom =
        ((liftStrongTrans.{1} L).naturality f).hom ≫ (K a).hom ▷
          ((A.comp V).comp catULift.{1}).map f)
    (J : ∀ a, (j ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} P)).app a ≅
      (p ≫ liftStrongTrans.{1} i).app a)
    (hJ : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      U.map f ◁ (J b).hom ≫ ((p ≫ liftStrongTrans.{1} i).naturality f).hom =
        ((j ≫ A.whiskerLeft (E ≫ liftStrongTrans.{1} P)).naturality f).hom ≫
          (J a).hom ▷ ((A.comp M).comp catULift.{1}).map f) :
    ∃ χ : L ≫ A.whiskerLeft P ≅ unliftStrongTrans.{1} (e ≫ p) ≫ i,
      ∀ a (x : F.obj a), (χ.hom.as.app a).toNatTrans.app x =
        (P.app (A.obj a)).toFunctor.map ((K a).hom.toNatTrans.app x).down ≫
          ((J a).hom.toNatTrans.app ((e.app a).toFunctor.obj x)).down := by
  let H (a : LocallyDiscrete (Over S)ᵒᵖ) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((ULiftHom.up : F.obj a ⥤ ULiftHom.{1} (F.obj a)))
      (Cat.Hom.toNatIso (K a))) ((ULiftHom.down : ULiftHom.{1} (V.obj (A.obj a)) ⥤ V.obj (A.obj a)))
  let I (a : LocallyDiscrete (Over S)ᵒᵖ) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft
      ((ULiftHom.up : F.obj a ⥤ ULiftHom.{1} (F.obj a)) ⋙ (e.app a).toFunctor)
      (Cat.Hom.toNatIso (J a))) ((ULiftHom.down : ULiftHom.{1} (M.obj (A.obj a)) ⥤ M.obj (A.obj a)))
  let z (a : LocallyDiscrete (Over S)ᵒᵖ) :
      (L ≫ A.whiskerLeft P).app a ≅ (unliftStrongTrans.{1} (e ≫ p) ≫ i).app a :=
    Cat.Hom.isoMk (Functor.isoWhiskerRight (H a) (P.app (A.obj a)).toFunctor ≪≫ I a)
  have hz (a) (x : F.obj a) : (z a).hom.toNatTrans.app x =
      (P.app (A.obj a)).toFunctor.map ((K a).hom.toNatTrans.app x).down ≫
        ((J a).hom.toNatTrans.app ((e.app a).toFunctor.obj x)).down := by rfl
  refine ⟨Pseudofunctor.StrongTrans.isoMk z ?_, hz⟩
  intro a b f
  apply Cat.Hom₂.ext
  ext x
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, hz,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    unliftStrongTrans_naturality_hom_app]
  let y := (e.app a).toFunctor.obj x
  have k := congrArg (fun m => (m.toNatTrans.app x).down) (hK f)
  have t := congrArg (fun m => (m.toNatTrans.app y).down) (hJ f)
  have w := congrArg ULift.down ((J b).hom.toNatTrans.naturality ((e.naturality f).hom.toNatTrans.app x))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at k t
  let B := (P.app (A.obj b)).toFunctor
  let D := (i.app b).toFunctor
  let R := (M.map (A.map f)).toFunctor
  let S' := (V.map (A.map f)).toFunctor
  let X := ((e.naturality f).hom.toNatTrans.app x)
  let Y := (j.naturality f).hom.toNatTrans.app y
  let Z := (j.app a).toFunctor.obj y
  let m := ((E.app (A.obj b)).toFunctor.map ((j.app b).toFunctor.map X)).down
  let r := ((E.app (A.obj b)).toFunctor.map Y).down
  let s := ((E.naturality (A.map f)).hom.toNatTrans.app Z).down
  let d := ((p.app b).toFunctor.map X).down
  let t₀ := ((p.naturality f).hom.toNatTrans.app y).down
  let K₀ := ((K a).hom.toNatTrans.app x).down
  let K₁ := ((K b).hom.toNatTrans.app ((F.map f).toFunctor.obj x)).down
  let J₀ := ((J a).hom.toNatTrans.app y).down
  let J₁ := ((J b).hom.toNatTrans.app ((e.app b).toFunctor.obj ((F.map f).toFunctor.obj x))).down
  let J₂ := ((J b).hom.toNatTrans.app ((U.map f).toFunctor.obj y)).down
  let l := (L.naturality f).hom.toNatTrans.app x
  let n := (i.naturality f).hom.toNatTrans.app ((p.app a).toFunctor.obj y)
  let N := (P.naturality (A.map f)).hom.toNatTrans
  let z₀ := (L.app a).toFunctor.obj x
  let z₁ := (E.app (A.obj a)).toFunctor.obj Z
  have kw : B.map m ≫ J₂ = J₁ ≫ D.map d := w
  have kk : K₁ ≫ m ≫ r ≫ s = l ≫ S'.map K₀ := by
    change _ = (((liftStrongTrans.{1} L).naturality f).hom.toNatTrans.app x).down ≫ S'.map K₀ at k
    rw [liftStrongTrans_naturality_hom_down] at k
    exact k
  have kt : J₂ ≫ D.map t₀ ≫ n = (B.map r ≫ B.map s ≫ N.app z₁) ≫ R.map J₀ := by
    change J₂ ≫ D.map t₀ ≫ (((liftStrongTrans.{1} i).naturality f).hom.toNatTrans.app
        ((p.app a).toFunctor.obj y)).down =
      (B.map r ≫ (((E ≫ liftStrongTrans.{1} P).naturality (A.map f)).hom.toNatTrans.app Z).down) ≫
        R.map J₀ at t
    rw [liftStrongTrans_naturality_hom_down,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at t
    change _ = (B.map r ≫ B.map s ≫
        (((liftStrongTrans.{1} P).naturality (A.map f)).hom.toNatTrans.app z₁).down) ≫ R.map J₀ at t
    rw [liftStrongTrans_naturality_hom_down] at t
    exact t
  have kn : B.map (S'.map K₀) ≫ N.app z₁ =
      N.app z₀ ≫ R.map ((P.app (A.obj a)).toFunctor.map K₀) := N.naturality K₀
  change (B.map K₁ ≫ J₁) ≫ D.map (d ≫ t₀) ≫ n =
    (B.map l ≫ N.app z₀) ≫ R.map ((P.app (A.obj a)).toFunctor.map K₀ ≫ J₀)
  have kb := congrArg B.map kk
  simp only [Functor.map_comp] at kb
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc (D.map d),
    ← Category.assoc J₁, ← kw]
  simp only [Category.assoc]
  rw [kt]
  simp only [Category.assoc]
  simp only [← Category.assoc] at kb ⊢
  rw [kb, Category.assoc (B.map l) _ (N.app z₁), kn]
  simp only [Category.assoc]

end HodgeAtoms.Stack
