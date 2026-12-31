module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
namespace HodgeAtoms.Stack
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct

set_option backward.isDefEq.respectTransparency false in
/-- Transport a gluing equation along a contraction with a prescribed first projection. -/
theorem forgettingContractedPointCell
    {J : Type 1} [Category.{0} J] {M' M B C C' B' : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p : M ⟶ B) (q : C ⟶ B) (g : M' ⟶ M) (d : M' ⟶ C)
    (i : C ⟶ B') (q' : C' ⟶ B') (e : g ≫ p ≅ d ≫ q)
    (R : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q)
    (π : R ≫ fst q q ≅ snd q' i) :
    let R' := TauCeti.Stack.twoFiberProduct.swap i q' ≫ R
    let cellR := (α_ (TauCeti.Stack.twoFiberProduct.swap i q') R (fst q q)) ≪≫
      whiskerLeftIso _ π ≪≫ swapCompSnd i q'
    let z₀ := fst q q
    let z₁ := fst i q'
    let t₀ := fst d z₀
    let t₁ := fst d z₁
    let l₀ := snd d z₀
    let l₁ := snd d z₁
    let φ₀ := (α_ t₀ g p) ≪≫ whiskerLeftIso t₀ e ≪≫ pullbackRightPullbackFstSquareIso q q d
    let k₀ := lift p q (t₀ ≫ g) (l₀ ≫ snd q q) φ₀
    let θR := TauCeti.Stack.twoFiberProduct.iso d z₁ ≪≫
      (whiskerLeftIso l₁ cellR).symm ≪≫ (α_ l₁ R' z₀).symm
    let ρ := twoFibreProductLift d z₀ t₁ (l₁ ≫ R') θR
    ∀ t (z : (TauCeti.Stack.twoFiberProduct d z₁).obj t),
    let z' := ((TauCeti.Stack.twoFiberProduct.swap i q').app t).toFunctor.obj z.snd
    let w := (R.app t).toFunctor.obj z'
    let P := (p.app t).toFunctor
    let Q := (q.app t).toFunctor
    let G := (g.app t).toFunctor
    let D := (d.app t).toFunctor
    ∀ (x : M'.obj t) (τ : x ≅ z.fst) {u : M.obj t} {v v' : C.obj t}
      (γ : G.obj x ≅ u) (δ : D.obj x ≅ v) (h : v ⟶ v')
      {U V : B.obj t} (a : P.obj u ⟶ U) (b : Q.obj v ⟶ U) (j : U ⟶ V)
      (b' : Q.obj v' ⟶ V) (l : Q.obj w.snd ⟶ V),
      P.map γ.hom ≫ a = (e.hom.as.app t).toNatTrans.app x ≫ Q.map δ.hom ≫ b →
      Q.map h ≫ b' = b ≫ j →
      Q.map ((π.hom.as.app t).toNatTrans.app z' ≫
        (z.iso.inv ≫ D.map τ.inv ≫ δ.hom) ≫ h) ≫ b' = w.iso.hom ≫ l →
      P.map (G.map τ.inv ≫ γ.hom) ≫ a ≫ j =
        ((k₀.app t).toFunctor.obj ((ρ.app t).toFunctor.obj z)).iso.hom ≫ l := by
  intro R' cellR z₀ z₁ t₀ t₁ l₀ l₁ φ₀ k₀ θR ρ t z z' w P Q G D x τ u v v' γ δ h U V a b j b' l hbase ht hold
  let πz := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp π t)).app z'
  have πh : πz.hom = (π.hom.as.app t).toNatTrans.app z' := by
    simp only [πz, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have πi : πz.inv = (π.inv.as.app t).toNatTrans.app z' := by
    simp only [πz, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  let rz := (ρ.app t).toFunctor.obj z
  have hrz : rz.iso.hom = z.iso.hom ≫ πz.inv := by
    erw [πi]
    change z.iso.hom ≫ ((𝟙 _ ≫ (π.inv.as.app t).toNatTrans.app z') ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hk₀ : ((k₀.app t).toFunctor.obj rz).iso.hom =
      (e.hom.as.app t).toNatTrans.app z.fst ≫ Q.map rz.iso.hom ≫ rz.snd.iso.hom := by
    change 𝟙 _ ≫ (e.hom.as.app t).toNatTrans.app z.fst ≫
      ((pullbackRightPullbackFstSquareIso q q d).hom.as.app t).toNatTrans.app rz = _
    erw [Category.id_comp, pullbackRightPullbackFstSquareIso_hom_as_app_toNatTrans_app]
  have hnat : P.map (G.map τ.inv) ≫ (e.hom.as.app t).toNatTrans.app x =
      (e.hom.as.app t).toNatTrans.app z.fst ≫ Q.map (D.map τ.inv) :=
    (e.hom.as.app t).toNatTrans.naturality τ.inv
  have hbz : rz.iso.hom ≫ (π.hom.as.app t).toNatTrans.app z' ≫ (z.iso.inv ≫ D.map τ.inv ≫ δ.hom) =
      D.map τ.inv ≫ δ.hom := by
    erw [hrz, Category.assoc, ← πh, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  erw [hk₀, Category.assoc, Category.assoc, ← hold, ← Category.assoc (Q.map rz.iso.hom),
    ← Q.map_comp, ← Category.assoc ((π.hom.as.app t).toNatTrans.app z'),
    ← Category.assoc rz.iso.hom, hbz, Q.map_comp, Category.assoc, ht]
  rw [P.map_comp, Category.assoc, ← Category.assoc (P.map γ.hom), hbase, Q.map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (P.map (G.map τ.inv)), hnat, Category.assoc]

end HodgeAtoms.Stack
