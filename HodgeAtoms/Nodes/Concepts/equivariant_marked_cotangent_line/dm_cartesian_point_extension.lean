module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- In a 2-cartesian square, a point of the fibre product on `T` which is compatible with a
given point over `T0` exists, together with the identification over `T0`. -/
@[blueprint "dm_cartesian_point_extension"]
theorem IsTwoCartesian.exists_point_extension {X Y X' Y' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f) :
    ∃ cell : @Iso (Y'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (g.vcomp p) (p'.vcomp f),
      ∀ {T0 T : Scheme.{u}} (j : T0 ⟶ T)
        (z1 : Y.toSchPseudofunctor.obj (.mk (op T)))
        (z2 : X'.toSchPseudofunctor.obj (.mk (op T)))
        (γ : (p.app (.mk (op T))).toFunctor.obj z1 ≅ (f.app (.mk (op T))).toFunctor.obj z2)
        (x1 : Y'.toSchPseudofunctor.obj (.mk (op T0)))
        (a0 : (g.app (.mk (op T0))).toFunctor.obj x1 ≅
          (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z1)
        (b0 : (p'.app (.mk (op T0))).toFunctor.obj x1 ≅
          (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z2),
        (p.app (.mk (op T0))).toFunctor.map a0.hom ≫
              (p.naturality j.op.toLoc).hom.toNatTrans.app z1 ≫
              (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom =
            (cell.hom.as.app (.mk (op T0))).toNatTrans.app x1 ≫
              (f.app (.mk (op T0))).toFunctor.map b0.hom ≫
              (f.naturality j.op.toLoc).hom.toNatTrans.app z2 →
        ∃ (y : Y'.toSchPseudofunctor.obj (.mk (op T)))
          (a : (g.app (.mk (op T))).toFunctor.obj y ≅ z1)
          (b : (p'.app (.mk (op T))).toFunctor.obj y ≅ z2)
          (τ : x1 ≅ (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y),
          (g.app (.mk (op T0))).toFunctor.map τ.hom =
              a0.hom ≫ (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.inv ≫
                (g.naturality j.op.toLoc).inv.toNatTrans.app y ∧
            (p'.app (.mk (op T0))).toFunctor.map τ.hom =
              b0.hom ≫ (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.inv ≫
                (p'.naturality j.op.toLoc).inv.toNatTrans.app y := by
  obtain ⟨cell, hcell⟩ := cart.exists_lift_isEquivalence
  refine ⟨cell, ?_⟩
  intro T0 T j z1 z2 γ x1 a0 b0 hcompat
  let L := fun S : Scheme.{u}ᵒᵖ =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p f g p' cell).app ⟨S⟩).toFunctor
  have hL : ∀ S, (L S).IsEquivalence := hcell
  have := hL (op T)
  have := hL (op T0)
  have := Y'.isGroupoid T0
  let cl := fun (S : Scheme.{u}) (y : Y'.toSchPseudofunctor.obj (.mk (op S))) =>
    (cell.hom.as.app (.mk (op S))).toNatTrans.app y
  let m : CategoricalPullback (p.app (.mk (op T))).toFunctor (f.app (.mk (op T))).toFunctor :=
    ⟨z1, z2, γ⟩
  let y := (L (op T)).objPreimage m
  let e : (L (op T)).obj y ≅ m := (L (op T)).objObjPreimageIso m
  let a : (g.app (.mk (op T))).toFunctor.obj y ≅ z1 :=
    (CategoricalPullback.π₁ (p.app (.mk (op T))).toFunctor (f.app (.mk (op T))).toFunctor).mapIso e
  let b : (p'.app (.mk (op T))).toFunctor.obj y ≅ z2 :=
    (CategoricalPullback.π₂ (p.app (.mk (op T))).toFunctor (f.app (.mk (op T))).toFunctor).mapIso e
  have hab : (p.app (.mk (op T))).toFunctor.map a.hom ≫ γ.hom =
      cl T y ≫ (f.app (.mk (op T))).toFunctor.map b.hom := by
    have h := e.hom.w
    change (p.app (.mk (op T))).toFunctor.map a.hom ≫ γ.hom =
      ((cell.hom.as.app (.mk (op T))).toNatTrans.app y) ≫
        (f.app (.mk (op T))).toFunctor.map b.hom
    exact h
  let Ng := (Cat.Hom.toNatIso (g.naturality j.op.toLoc)).app y
  let Np' := (Cat.Hom.toNatIso (p'.naturality j.op.toLoc)).app y
  let yj := (Y'.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y
  let s1 : (g.app (.mk (op T0))).toFunctor.obj x1 ⟶ (g.app (.mk (op T0))).toFunctor.obj yj :=
    a0.hom ≫ (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.inv ≫
      (g.naturality j.op.toLoc).inv.toNatTrans.app y
  let s2 : (p'.app (.mk (op T0))).toFunctor.obj x1 ⟶ (p'.app (.mk (op T0))).toFunctor.obj yj :=
    b0.hom ≫ (X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.inv ≫
      (p'.naturality j.op.toLoc).inv.toNatTrans.app y
  -- the naturality of the cell
  have hcl : cl T0 yj = (p.app (.mk (op T0))).toFunctor.map Ng.hom ≫
      (p.naturality j.op.toLoc).hom.toNatTrans.app ((g.app (.mk (op T))).toFunctor.obj y) ≫
      (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl T y) ≫
      (f.naturality j.op.toLoc).inv.toNatTrans.app ((p'.app (.mk (op T))).toFunctor.obj y) ≫
      (f.app (.mk (op T0))).toFunctor.map Np'.inv := by
    have h : cl T0 yj ≫ ((p'.vcomp f).naturality j.op.toLoc).hom.toNatTrans.app y =
        ((g.vcomp p).naturality j.op.toLoc).hom.toNatTrans.app y ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl T y) :=
      congrArg (fun τ => τ.toNatTrans.app y) (cell.hom.as.naturality j.op.toLoc)
    have e₁ : ((g.vcomp p).naturality j.op.toLoc).hom.toNatTrans.app y =
        (p.app (.mk (op T0))).toFunctor.map Ng.hom ≫
          (p.naturality j.op.toLoc).hom.toNatTrans.app ((g.app (.mk (op T))).toFunctor.obj y) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app g p j.op.toLoc y
    have e₂ : ((p'.vcomp f).naturality j.op.toLoc).hom.toNatTrans.app y =
        (f.app (.mk (op T0))).toFunctor.map Np'.hom ≫
          (f.naturality j.op.toLoc).hom.toNatTrans.app ((p'.app (.mk (op T))).toFunctor.obj y) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app p' f j.op.toLoc y
    rw [e₁, e₂] at h
    let Nf := (Cat.Hom.toNatIso (f.naturality j.op.toLoc)).app
      ((p'.app (.mk (op T))).toFunctor.obj y)
    let E := (f.app (.mk (op T0))).toFunctor.mapIso Np' ≪≫ Nf
    have h' : cl T0 yj ≫ E.hom = ((p.app (.mk (op T0))).toFunctor.map Ng.hom ≫
        (p.naturality j.op.toLoc).hom.toNatTrans.app ((g.app (.mk (op T))).toFunctor.obj y)) ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl T y) := h
    have h'' := (Iso.eq_comp_inv E).2 h'
    refine h''.trans ?_
    erw [Category.assoc, Category.assoc]
    rfl
  have hw : (p.app (.mk (op T0))).toFunctor.map s1 ≫ cl T0 yj =
      cl T0 x1 ≫ (f.app (.mk (op T0))).toFunctor.map s2 := by
    let Na := (Cat.Hom.toNatIso (p.naturality j.op.toLoc))
    let Nf := (Cat.Hom.toNatIso (f.naturality j.op.toLoc))
    have hNg : (g.naturality j.op.toLoc).inv.toNatTrans.app y ≫ Ng.hom = 𝟙 _ := Ng.inv_hom_id
    have h1 : (p.app (.mk (op T0))).toFunctor.map
          ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.inv) ≫
        (p.naturality j.op.toLoc).hom.toNatTrans.app ((g.app (.mk (op T))).toFunctor.obj y) =
        (p.naturality j.op.toLoc).hom.toNatTrans.app z1 ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((p.app (.mk (op T))).toFunctor.map a.inv) :=
      (p.naturality j.op.toLoc).hom.toNatTrans.naturality a.inv
    have h2 : (p.app (.mk (op T))).toFunctor.map a.inv ≫ cl T y =
        γ.hom ≫ (f.app (.mk (op T))).toFunctor.map b.inv := by
      let pa := (p.app (.mk (op T))).toFunctor.mapIso a
      let fb := (f.app (.mk (op T))).toFunctor.mapIso b
      have hab' : pa.hom ≫ γ.hom = cl T y ≫ fb.hom := hab
      have h := (Iso.eq_comp_inv fb).2 hab'.symm
      have h' := (Iso.inv_comp_eq pa).2 (show cl T y = pa.hom ≫ γ.hom ≫ fb.inv by
        rw [h]; exact Category.assoc _ _ _)
      exact h'
    have h3 : (f.naturality j.op.toLoc).hom.toNatTrans.app z2 ≫
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((f.app (.mk (op T))).toFunctor.map b.inv) =
        (f.app (.mk (op T0))).toFunctor.map
            ((X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.inv) ≫
          (f.naturality j.op.toLoc).hom.toNatTrans.app ((p'.app (.mk (op T))).toFunctor.obj y) :=
      ((f.naturality j.op.toLoc).hom.toNatTrans.naturality b.inv).symm
    have h4 : (f.naturality j.op.toLoc).hom.toNatTrans.app
          ((p'.app (.mk (op T))).toFunctor.obj y) ≫
        (f.naturality j.op.toLoc).inv.toNatTrans.app ((p'.app (.mk (op T))).toFunctor.obj y) =
        𝟙 _ := (Nf.app ((p'.app (.mk (op T))).toFunctor.obj y)).hom_inv_id
    have h5 : (p'.naturality j.op.toLoc).inv.toNatTrans.app y = Np'.inv := rfl
    rw [hcl]
    have h6 : (p.app (.mk (op T0))).toFunctor.map
          ((g.naturality j.op.toLoc).inv.toNatTrans.app y) ≫
        (p.app (.mk (op T0))).toFunctor.map Ng.hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hNg, CategoryTheory.Functor.map_id]
    have hs1 : (p.app (.mk (op T0))).toFunctor.map s1 ≫
          (p.app (.mk (op T0))).toFunctor.map Ng.hom =
        (p.app (.mk (op T0))).toFunctor.map a0.hom ≫
          (p.app (.mk (op T0))).toFunctor.map
            ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.inv) := by
      dsimp only [s1]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      erw [Category.assoc, Category.assoc, h6, Category.comp_id]
    have h7 : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((p.app (.mk (op T))).toFunctor.map a.inv) ≫
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl T y) =
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((f.app (.mk (op T))).toFunctor.map b.inv) := by
      exact ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _).symm.trans
        ((congrArg (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map h2).trans
          ((X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map_comp _ _))
    have h8 : (p.app (.mk (op T0))).toFunctor.map
          ((Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.map a.inv) ≫
        (p.naturality j.op.toLoc).hom.toNatTrans.app ((g.app (.mk (op T))).toFunctor.obj y) ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (cl T y) =
        (p.naturality j.op.toLoc).hom.toNatTrans.app z1 ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map γ.hom ≫
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((f.app (.mk (op T))).toFunctor.map b.inv) := by
      erw [reassoc_of% h1, h7]
      rfl
    have h9 : (f.naturality j.op.toLoc).hom.toNatTrans.app z2 ≫
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((f.app (.mk (op T))).toFunctor.map b.inv) ≫
        (f.naturality j.op.toLoc).inv.toNatTrans.app ((p'.app (.mk (op T))).toFunctor.obj y) =
        (f.app (.mk (op T0))).toFunctor.map
            ((X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.inv) := by
      erw [reassoc_of% h3, h4, Category.comp_id]
    have hs2 : (f.app (.mk (op T0))).toFunctor.map s2 =
        (f.app (.mk (op T0))).toFunctor.map b0.hom ≫
          (f.app (.mk (op T0))).toFunctor.map
            ((X'.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b.inv) ≫
          (f.app (.mk (op T0))).toFunctor.map Np'.inv := by
      dsimp only [s2]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      rfl
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun m => cl T0 x1 ≫ m) hs2.symm)
    rw [hs1]
    erw [Category.assoc, reassoc_of% h8, Category.assoc, Category.assoc, reassoc_of% hcompat]
    refine (Category.assoc _ _ _).trans (congrArg (fun m => _ ≫ m)
      ((Category.assoc _ _ _).trans (congrArg (fun m => _ ≫ m) ?_)))
    exact (reassoc_of% h9) _
  let n : (L (op T0)).obj x1 ⟶ (L (op T0)).obj yj :=
    { fst := s1
      snd := s2
      w := hw }
  let τ : x1 ⟶ yj := (L (op T0)).preimage n
  have hτ : (L (op T0)).map τ = n := (L (op T0)).map_preimage n
  refine ⟨y, a, b, asIso τ, ?_, ?_⟩
  · exact congrArg CategoricalPullback.Hom.fst hτ
  · exact congrArg CategoricalPullback.Hom.snd hτ

end HodgeAtoms.Stack
