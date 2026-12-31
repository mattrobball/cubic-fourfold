module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_point
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_point_naturality
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of the isomorphisms on the base chart identifies the
original chart over its base, with the precise pasted comparison at each point. -/
theorem exists_chart_iso_of_lift
    {P Z B : SchPseudofunctor.{u}} {S U : Scheme.{u}}
    (z : Z ⟶ B) (e : (schemeStack S).toSchPseudofunctor ⟶ B) (q : P ⟶ Z)
    (v : (schemeStack U).toSchPseudofunctor ⟶ Z)
    (L : P ⟶ twoFiberProduct.{u+1,u} z e)
    (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
    (hL : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    (R : SpaceRep q v) (W : Scheme.{u}) (π : W ⟶ U)
    (d : ∀ A : Scheme.{u}ᵒᵖ, (A.unop ⟶ W) → twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A)
    (hd : ∀ A, Function.Bijective (d A))
    (hn : ∀ {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (x : A.unop ⟶ W),
      d A' (f.unop ≫ x) = (twoFiberProduct.map.{u+1,u} e (v ≫ z) f).obj (d A x))
    (hb : ∀ (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W), (d A x).snd =
      (show ULift.{u+1} (Discrete (A.unop ⟶ U)) from ⟨⟨x ≫ π⟩⟩)) :
    ∃ i : yoneda.obj W ≅ R.space, i.hom ≫ R.toBase = yoneda.map π ∧
      ∀ (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W),
        let a := (R.equiv A).obj (show ULift.{u+1} (Discrete (R.space.obj A)) from
          ⟨⟨i.hom.app A x⟩⟩)
        let l := (L.app ⟨A⟩).toFunctor.obj a.fst
        let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)
        (⟨l.snd, a.snd, ((z.app ⟨A⟩).toFunctor.mapIso
          (a.iso.symm ≪≫ t.app a.fst) ≪≫ l.iso).symm⟩ :
            twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A) = d A x := by
  classical
  let ds (A : Scheme.{u}ᵒᵖ) : IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨A⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj S) ⟨A⟩
  let du (A : Scheme.{u}ᵒᵖ) : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨A⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj U) ⟨A⟩
  let c (A : Scheme.{u}ᵒᵖ) (w : R.space.obj A) :
      twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A :=
    let a := (R.equiv A).obj (show ULift.{u+1} (Discrete (R.space.obj A)) from ⟨⟨w⟩⟩)
    let l := (L.app ⟨A⟩).toFunctor.obj a.fst
    let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)
    ⟨l.snd, a.snd, ((z.app ⟨A⟩).toFunctor.mapIso
      (a.iso.symm ≪≫ t.app a.fst) ≪≫ l.iso).symm⟩
  have hc (A : Scheme.{u}ᵒᵖ) : Function.Bijective (c A) := by
    let l : P.obj ⟨A⟩ ⥤ Limits.CategoricalPullback (z.app ⟨A⟩).toFunctor
        (e.app ⟨A⟩).toFunctor := (L.app ⟨A⟩).toFunctor
    have hl : l.IsEquivalence := hL A
    have := R.isEquivalence A
    apply (Function.bijective_iff_existsUnique _).2
    intro a
    obtain ⟨w, hw, hu⟩ := existsUnique_chart_point_of_lift
      (z.app ⟨A⟩).toFunctor (e.app ⟨A⟩).toFunctor (q.app ⟨A⟩).toFunctor
      (v.app ⟨A⟩).toFunctor l
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨A⟩)) (R.equiv A)
      a.fst a.snd a.iso
    refine ⟨w.down.as, hw, ?_⟩
    intro y hy
    exact congrArg (fun b : ULift.{u+1} (Discrete (R.space.obj A)) => b.down.as)
      (hu ⟨⟨y⟩⟩ hy)
  have cn {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') (w : R.space.obj A) :
      c A' (R.space.map f w) =
        (twoFiberProduct.map.{u+1,u} e (v ≫ z) f).obj (c A w) :=
    chart_point_of_lift_naturality z e q v L θ f
      ((R.equiv A).obj ⟨⟨w⟩⟩) ((R.equiv A').obj ⟨⟨R.space.map f w⟩⟩)
      ((R.naturality f).hom.app ⟨⟨w⟩⟩)
  let E (A : Scheme.{u}ᵒᵖ) := (Equiv.ofBijective (d A) (hd A)).trans
    (Equiv.ofBijective (c A) (hc A)).symm
  have he (A : Scheme.{u}ᵒᵖ) (x : A.unop ⟶ W) : c A (E A x) = d A x :=
    (Equiv.ofBijective (c A) (hc A)).apply_symm_apply (d A x)
  have nat {A A' : Scheme.{u}ᵒᵖ} (f : A ⟶ A') :
      (yoneda.obj W).map f ≫ (E A').toIso.hom = (E A).toIso.hom ≫ R.space.map f := by
    ext x
    apply (hc A').1
    change c A' (E A' (f.unop ≫ x)) = c A' (R.space.map f (E A x))
    rw [he, hn, cn, he]
  refine ⟨NatIso.ofComponents (fun A => (E A).toIso) nat, ?_, he⟩
  ext A x
  exact congrArg (fun b : ULift.{u+1} (Discrete (A.unop ⟶ U)) => b.down.as)
    ((congrArg (fun a : twoFiberProduct.Fiber.{u+1,u} e (v ≫ z) A => a.snd)
      (he A x)).trans (hb A x))

end HodgeAtoms.Stack
