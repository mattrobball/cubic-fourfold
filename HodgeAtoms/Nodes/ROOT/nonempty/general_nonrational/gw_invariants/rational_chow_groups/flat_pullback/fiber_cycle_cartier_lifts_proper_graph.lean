module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The square morphism `A ×_X Q ⟶ Q ×_X Q`, `(a, q) ↦ (h a, q)`. -/
private noncomputable def graphDiagMap {A Q X : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom A X) (snd : StackInGroupoids.Hom Q X)
    (h : StackInGroupoids.Hom A Q)
    (θ : (𝟙 A.toSchPseudofunctor ≫ b) ≅ (h ≫ snd)) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} b snd ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} snd snd where
  app bb :=
    Cat.Hom.ofFunctor
      { obj := fun y =>
          ⟨(h.app bb).toFunctor.obj y.fst, y.snd,
            ⟨(θ.inv.as.app bb).toNatTrans.app y.fst ≫ y.iso.hom,
              y.iso.inv ≫ (θ.hom.as.app bb).toNatTrans.app y.fst,
              by
                rw [Category.assoc, ← Category.assoc y.iso.hom, y.iso.hom_inv_id,
                  Category.id_comp]
                exact congrArg (fun m => (m.as.app bb).toNatTrans.app y.fst) θ.inv_hom_id,
              by
                have h1 : (θ.hom.as.app bb).toNatTrans.app y.fst ≫
                    (θ.inv.as.app bb).toNatTrans.app y.fst =
                      𝟙 ((b.app bb).toFunctor.obj y.fst) :=
                  congrArg (fun m => (m.as.app bb).toNatTrans.app y.fst) θ.hom_inv_id
                calc (y.iso.inv ≫ (θ.hom.as.app bb).toNatTrans.app y.fst) ≫
                      ((θ.inv.as.app bb).toNatTrans.app y.fst ≫ y.iso.hom)
                    = y.iso.inv ≫ ((θ.hom.as.app bb).toNatTrans.app y.fst ≫
                        (θ.inv.as.app bb).toNatTrans.app y.fst) ≫ y.iso.hom := by
                      simp only [Category.assoc]
                  _ = y.iso.inv ≫ y.iso.hom := by rw [h1, Category.id_comp]
                  _ = 𝟙 _ := y.iso.inv_hom_id⟩⟩
        map := fun {y₁ y₂} k =>
          ⟨(h.app bb).toFunctor.map k.fst, k.snd, by
            have hnat : (snd.app bb).toFunctor.map ((h.app bb).toFunctor.map k.fst) ≫
                (θ.inv.as.app bb).toNatTrans.app y₂.fst =
              (θ.inv.as.app bb).toNatTrans.app y₁.fst ≫
                (b.app bb).toFunctor.map k.fst :=
              (θ.inv.as.app bb).toNatTrans.naturality k.fst
            calc (snd.app bb).toFunctor.map ((h.app bb).toFunctor.map k.fst) ≫
                  ((θ.inv.as.app bb).toNatTrans.app y₂.fst ≫ y₂.iso.hom)
                = ((snd.app bb).toFunctor.map ((h.app bb).toFunctor.map k.fst) ≫
                    (θ.inv.as.app bb).toNatTrans.app y₂.fst) ≫ y₂.iso.hom :=
                  (Category.assoc _ _ _).symm
              _ = ((θ.inv.as.app bb).toNatTrans.app y₁.fst ≫
                    (b.app bb).toFunctor.map k.fst) ≫ y₂.iso.hom := by rw [hnat]
              _ = (θ.inv.as.app bb).toNatTrans.app y₁.fst ≫
                    ((b.app bb).toFunctor.map k.fst ≫ y₂.iso.hom) :=
                  Category.assoc _ _ _
              _ = _ := by rw [k.w, Category.assoc]⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_id _ _
          · rfl
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_comp _ _ _
          · rfl }
  naturality {a bb} u :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun y => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (h.naturality u)).app y.fst)
        (Iso.refl _)
        (by
          have hθnat : (snd.app bb).toFunctor.map ((h.naturality u).hom.toNatTrans.app y.fst) ≫
                (snd.naturality u).hom.toNatTrans.app ((h.app a).toFunctor.obj y.fst) ≫
                (X.toSchPseudofunctor.map u).toFunctor.map
                  ((θ.inv.as.app a).toNatTrans.app y.fst) =
              (θ.inv.as.app bb).toNatTrans.app
                  ((A.toSchPseudofunctor.map u).toFunctor.obj y.fst) ≫
                (b.naturality u).hom.toNatTrans.app y.fst := by
            have hraw := congrArg (fun m => m.toNatTrans.app y.fst) (θ.inv.as.naturality u)
            simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
              Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.assoc] at hraw
            have hidnat : (Pseudofunctor.StrongTrans.naturality
                  (𝟙 A.toSchPseudofunctor) u).hom.toNatTrans.app y.fst = 𝟙 _ :=
              CategoryTheory.Pseudofunctor.StrongTrans.id_naturality_hom_app u y.fst
            rw [← hraw, hidnat, CategoryTheory.Functor.map_id]
            erw [Category.id_comp]
            rfl
          erw [twoFibreProduct_map_obj_iso_hom.{u, u + 1}]
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          have hfin := congrArg (· ≫ ((X.toSchPseudofunctor.map u).toFunctor.map
              y.iso.hom ≫ (snd.naturality u).inv.toNatTrans.app y.snd)) hθnat
          simp only [Category.assoc] at hfin
          exact hfin))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · exact (Cat.Hom.toNatIso (h.naturality u)).hom.naturality k.fst
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_naturality {a bb u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext y
    apply CategoricalPullback.hom_ext <;> simp
  naturality_id a := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext y
    apply CategoricalPullback.hom_ext
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      change (h.naturality (𝟙 a)).hom.toNatTrans.app y.fst ≫
          (Q.toSchPseudofunctor.mapId a).hom.toNatTrans.app ((h.app a).toFunctor.obj y.fst) = _
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Category.assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app]
      exact Category.comp_id _
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapId'_eq_mapId]
      rfl
  naturality_comp {a bb c} u v := by
    apply Cat.Hom₂.ext; apply NatTrans.ext; funext y
    apply CategoricalPullback.hom_ext
    · dsimp [TauCeti.Stack.twoFiberProduct]
      simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      change (h.naturality (u ≫ v)).hom.toNatTrans.app y.fst ≫
          (Q.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app ((h.app a).toFunctor.obj y.fst) =
        (h.app c).toFunctor.map ((A.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app y.fst) ≫
          (h.naturality v).hom.toNatTrans.app ((A.toSchPseudofunctor.map u).toFunctor.obj y.fst) ≫
          (Q.toSchPseudofunctor.map v).toFunctor.map ((h.naturality u).hom.toNatTrans.app y.fst)
      rw [Pseudofunctor.StrongTrans.naturality_comp_hom_app, Category.assoc, Category.assoc,
        Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Category.comp_id]
    · simp [TauCeti.Stack.twoFiberProduct]
      repeat rw [Pseudofunctor.mapComp'_eq_mapComp]
      erw [Category.comp_id]
      rfl


set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise equivalence between `Q ×_{Q×_X Q} h_T` (along `δ` and `t ≫ Φ`) and
`A ×_{A×_X Q} h_T` (along the graph `Γ` and `t`), preserving the `h_T`-projection. -/
private noncomputable def graphPullbackEquiv {A Q X : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom A X) (snd : StackInGroupoids.Hom Q X)
    (h : StackInGroupoids.Hom A Q)
    (θ : (𝟙 A.toSchPseudofunctor ≫ b) ≅ (h ≫ snd))
    (δ : Q.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} snd snd)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (hcoh : eA.hom ▷ snd = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd) snd).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} snd snd).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd) snd).inv ≫ eB.hom ▷ snd)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} b snd))
    (bb : Scheme.{u}ᵒᵖ) :
    CategoricalPullback (δ.app ⟨bb⟩).toFunctor
        ((t.vcomp (graphDiagMap b snd h θ)).app ⟨bb⟩).toFunctor ≌
      CategoricalPullback
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
          (𝟙 A.toSchPseudofunctor) h θ).app ⟨bb⟩).toFunctor
        (t.app ⟨bb⟩).toFunctor := by
  let Γ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
    (𝟙 A.toSchPseudofunctor) h θ
  let Φ := graphDiagMap b snd h θ
  let t' := t.vcomp Φ
  have hq_coh_pt : ∀ y : Q.toSchPseudofunctor.obj ⟨bb⟩,
      (snd.app ⟨bb⟩).toFunctor.map ((eA.hom.as.app ⟨bb⟩).toNatTrans.app y) =
        ((δ.app ⟨bb⟩).toFunctor.obj y).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map ((eB.hom.as.app ⟨bb⟩).toNatTrans.app y) := by
    intro y
    have h := congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app y) hcoh
    simpa [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst,
      TauCeti.Stack.twoFiberProduct.snd] using h
  have hA_hom : ∀ y : Q.toSchPseudofunctor.obj ⟨bb⟩,
      (eA.hom.as.app ⟨bb⟩).toNatTrans.app y ≫ (eA.inv.as.app ⟨bb⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app y) eA.hom_inv_id
  have hA_inv : ∀ y : Q.toSchPseudofunctor.obj ⟨bb⟩,
      (eA.inv.as.app ⟨bb⟩).toNatTrans.app y ≫ (eA.hom.as.app ⟨bb⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app y) eA.inv_hom_id
  have hB_hom : ∀ y : Q.toSchPseudofunctor.obj ⟨bb⟩,
      (eB.hom.as.app ⟨bb⟩).toNatTrans.app y ≫ (eB.inv.as.app ⟨bb⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app y) eB.hom_inv_id
  have hB_inv : ∀ y : Q.toSchPseudofunctor.obj ⟨bb⟩,
      (eB.inv.as.app ⟨bb⟩).toNatTrans.app y ≫ (eB.hom.as.app ⟨bb⟩).toNatTrans.app y = 𝟙 _ :=
    fun y => congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app y) eB.inv_hom_id
  let eA_iso (y : Q.toSchPseudofunctor.obj ⟨bb⟩) : ((δ.app ⟨bb⟩).toFunctor.obj y).fst ≅ y :=
    ⟨(eA.hom.as.app ⟨bb⟩).toNatTrans.app y, (eA.inv.as.app ⟨bb⟩).toNatTrans.app y,
      hA_hom y, hA_inv y⟩
  let eB_iso (y : Q.toSchPseudofunctor.obj ⟨bb⟩) : ((δ.app ⟨bb⟩).toFunctor.obj y).snd ≅ y :=
    ⟨(eB.hom.as.app ⟨bb⟩).toNatTrans.app y, (eB.inv.as.app ⟨bb⟩).toNatTrans.app y,
      hB_hom y, hB_inv y⟩
  let α₁' (z : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor) :
      z.fst ≅ (h.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst :=
    (eA_iso z.fst).symm ≪≫
      ⟨z.iso.hom.fst, z.iso.inv.fst,
        congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
  let α₂' (z : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor) :
      z.fst ≅ ((t.app ⟨bb⟩).toFunctor.obj z.snd).snd :=
    (eB_iso z.fst).symm ≪≫
      ⟨z.iso.hom.snd, z.iso.inv.snd,
        congrArg CategoricalPullback.Hom.snd z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd z.iso.inv_hom_id⟩
  let γ (z : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor) :
      (h.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≅
        ((t.app ⟨bb⟩).toFunctor.obj z.snd).snd :=
    (α₁' z).symm ≪≫ α₂' z
  have hα₁'_nat : ∀ {z₁ z₂ : CategoricalPullback (δ.app ⟨bb⟩).toFunctor
        (t'.app ⟨bb⟩).toFunctor} (k : z₁ ⟶ z₂),
      k.fst ≫ (α₁' z₂).hom =
        (α₁' z₁).hom ≫ (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst) := by
    intro z₁ z₂ k
    have hA : ((δ.app ⟨bb⟩).toFunctor.map k.fst).fst ≫
          (eA.hom.as.app ⟨bb⟩).toNatTrans.app z₂.fst =
        (eA.hom.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫ k.fst :=
      (eA.hom.as.app ⟨bb⟩).toNatTrans.naturality k.fst
    have hkw₁ : ((δ.app ⟨bb⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst =
        z₁.iso.hom.fst ≫ (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst) :=
      congrArg CategoricalPullback.Hom.fst k.w
    dsimp only [α₁', Iso.trans_hom, Iso.symm_hom, eA_iso]
    calc k.fst ≫ (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst
        = (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            ((eA.hom.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫ k.fst) ≫
            (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.fst := by
          rw [← Category.assoc ((eA.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst),
            ← Category.assoc ((eA.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst), hA_inv z₁.fst]
          erw [Category.id_comp]
      _ = (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            ((δ.app ⟨bb⟩).toFunctor.map k.fst).fst ≫
            ((eA.hom.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫
              (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst) ≫ z₂.iso.hom.fst := by
          rw [← hA]; simp only [Category.assoc]
      _ = (eA.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            (((δ.app ⟨bb⟩).toFunctor.map k.fst).fst ≫ z₂.iso.hom.fst) := by
          rw [hA_hom z₂.fst]; erw [Category.id_comp]
      _ = _ := by rw [hkw₁, Category.assoc]
  have hα₂'_nat : ∀ {z₁ z₂ : CategoricalPullback (δ.app ⟨bb⟩).toFunctor
        (t'.app ⟨bb⟩).toFunctor} (k : z₁ ⟶ z₂),
      k.fst ≫ (α₂' z₂).hom =
        (α₂' z₁).hom ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).snd := by
    intro z₁ z₂ k
    have hB : ((δ.app ⟨bb⟩).toFunctor.map k.fst).snd ≫
          (eB.hom.as.app ⟨bb⟩).toNatTrans.app z₂.fst =
        (eB.hom.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫ k.fst :=
      (eB.hom.as.app ⟨bb⟩).toNatTrans.naturality k.fst
    have hkw₂ : ((δ.app ⟨bb⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd =
        z₁.iso.hom.snd ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).snd :=
      congrArg CategoricalPullback.Hom.snd k.w
    dsimp only [α₂', Iso.trans_hom, Iso.symm_hom, eB_iso]
    calc k.fst ≫ (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd
        = (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            ((eB.hom.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫ k.fst) ≫
            (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫ z₂.iso.hom.snd := by
          rw [← Category.assoc ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst),
            ← Category.assoc ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst), hB_inv z₁.fst]
          erw [Category.id_comp]
      _ = (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            ((δ.app ⟨bb⟩).toFunctor.map k.fst).snd ≫
            ((eB.hom.as.app ⟨bb⟩).toNatTrans.app z₂.fst ≫
              (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₂.fst) ≫ z₂.iso.hom.snd := by
          rw [← hB]; simp only [Category.assoc]
      _ = (eB.inv.as.app ⟨bb⟩).toNatTrans.app z₁.fst ≫
            (((δ.app ⟨bb⟩).toFunctor.map k.fst).snd ≫ z₂.iso.hom.snd) := by
          rw [hB_hom z₂.fst]; erw [Category.id_comp]
      _ = _ := by rw [hkw₂, Category.assoc]
  let β₁ (w : CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor) :
      (h.app ⟨bb⟩).toFunctor.obj w.fst ≅
        (h.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj w.snd).fst :=
    (h.app ⟨bb⟩).toFunctor.mapIso
      ⟨w.iso.hom.fst, w.iso.inv.fst,
        congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id⟩
  let β₂ (w : CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor) :
      (h.app ⟨bb⟩).toFunctor.obj w.fst ≅ ((t.app ⟨bb⟩).toFunctor.obj w.snd).snd :=
    ⟨w.iso.hom.snd, w.iso.inv.snd,
      congrArg CategoricalPullback.Hom.snd w.iso.hom_inv_id,
      congrArg CategoricalPullback.Hom.snd w.iso.inv_hom_id⟩
  have hΓiso : ∀ a : A.toSchPseudofunctor.obj ⟨bb⟩,
      ((Γ.app ⟨bb⟩).toFunctor.obj a).iso.hom = (θ.hom.as.app ⟨bb⟩).toNatTrans.app a :=
    fun a => rfl
  have hΦiso : ∀ y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} b snd).obj ⟨bb⟩,
      ((Φ.app ⟨bb⟩).toFunctor.obj y).iso.hom =
        (θ.inv.as.app ⟨bb⟩).toNatTrans.app y.fst ≫ y.iso.hom :=
    fun y => rfl
  have hθhom_nat : ∀ {a₁ a₂ : A.toSchPseudofunctor.obj ⟨bb⟩} (φ : a₁ ⟶ a₂),
      (b.app ⟨bb⟩).toFunctor.map φ ≫ (θ.hom.as.app ⟨bb⟩).toNatTrans.app a₂ =
        (θ.hom.as.app ⟨bb⟩).toNatTrans.app a₁ ≫
          (snd.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map φ) :=
    fun φ => (θ.hom.as.app ⟨bb⟩).toNatTrans.naturality φ
  have hθinv_nat : ∀ {a₁ a₂ : A.toSchPseudofunctor.obj ⟨bb⟩} (φ : a₁ ⟶ a₂),
      (snd.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map φ) ≫
          (θ.inv.as.app ⟨bb⟩).toNatTrans.app a₂ =
        (θ.inv.as.app ⟨bb⟩).toNatTrans.app a₁ ≫ (b.app ⟨bb⟩).toFunctor.map φ :=
    fun φ => (θ.inv.as.app ⟨bb⟩).toNatTrans.naturality φ
  have hθinv_hom : ∀ a : A.toSchPseudofunctor.obj ⟨bb⟩,
      (θ.inv.as.app ⟨bb⟩).toNatTrans.app a ≫ (θ.hom.as.app ⟨bb⟩).toNatTrans.app a =
        𝟙 ((snd.app ⟨bb⟩).toFunctor.obj ((h.app ⟨bb⟩).toFunctor.obj a)) :=
    fun a => congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app a) θ.inv_hom_id
  have hΞhom : ∀ w : CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor,
      (snd.app ⟨bb⟩).toFunctor.map
          ((eA_iso ((h.app ⟨bb⟩).toFunctor.obj w.fst)).hom ≫ (β₁ w).hom) ≫
          ((Φ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj w.snd)).iso.hom =
        ((δ.app ⟨bb⟩).toFunctor.obj ((h.app ⟨bb⟩).toFunctor.obj w.fst)).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map
            ((eB_iso ((h.app ⟨bb⟩).toFunctor.obj w.fst)).hom ≫ (β₂ w).hom) := by
    intro w
    have hw : (b.app ⟨bb⟩).toFunctor.map w.iso.hom.fst ≫
          ((t.app ⟨bb⟩).toFunctor.obj w.snd).iso.hom =
        ((Γ.app ⟨bb⟩).toFunctor.obj w.fst).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map w.iso.hom.snd :=
      w.iso.hom.w
    calc (snd.app ⟨bb⟩).toFunctor.map
            ((eA_iso ((h.app ⟨bb⟩).toFunctor.obj w.fst)).hom ≫ (β₁ w).hom) ≫
            ((Φ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj w.snd)).iso.hom
        = (snd.app ⟨bb⟩).toFunctor.map
              ((eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
            (snd.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map w.iso.hom.fst) ≫
            (θ.inv.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj w.snd).fst ≫
            ((t.app ⟨bb⟩).toFunctor.obj w.snd).iso.hom := by
          rw [hΦiso]
          simp only [eA_iso, β₁, CategoryTheory.Functor.mapIso_hom,
            CategoryTheory.Functor.map_comp, Category.assoc]
      _ = (snd.app ⟨bb⟩).toFunctor.map
              ((eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
            (θ.inv.as.app ⟨bb⟩).toNatTrans.app w.fst ≫
            ((b.app ⟨bb⟩).toFunctor.map w.iso.hom.fst ≫
              ((t.app ⟨bb⟩).toFunctor.obj w.snd).iso.hom) := by
          rw [← Category.assoc
            ((snd.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map w.iso.hom.fst)),
            hθinv_nat]
          simp only [Category.assoc]
          rfl
      _ = (snd.app ⟨bb⟩).toFunctor.map
              ((eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
            (θ.inv.as.app ⟨bb⟩).toNatTrans.app w.fst ≫
            (θ.hom.as.app ⟨bb⟩).toNatTrans.app w.fst ≫
            (snd.app ⟨bb⟩).toFunctor.map w.iso.hom.snd := by
          rw [hw, hΓiso]
      _ = (snd.app ⟨bb⟩).toFunctor.map
              ((eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
            (snd.app ⟨bb⟩).toFunctor.map w.iso.hom.snd := by
          rw [show (θ.inv.as.app ⟨bb⟩).toNatTrans.app w.fst ≫
                (θ.hom.as.app ⟨bb⟩).toNatTrans.app w.fst ≫
                (snd.app ⟨bb⟩).toFunctor.map w.iso.hom.snd =
              (snd.app ⟨bb⟩).toFunctor.map w.iso.hom.snd from by
            rw [← Category.assoc, hθinv_hom w.fst]; erw [Category.id_comp]]
      _ = ((δ.app ⟨bb⟩).toFunctor.obj ((h.app ⟨bb⟩).toFunctor.obj w.fst)).iso.hom ≫
            (snd.app ⟨bb⟩).toFunctor.map
              ((eB_iso ((h.app ⟨bb⟩).toFunctor.obj w.fst)).hom ≫ (β₂ w).hom) := by
          rw [hq_coh_pt]
          simp only [eB_iso, β₂, CategoryTheory.Functor.map_comp,
            Category.assoc]
  let Ξ (w : CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor) :
      (δ.app ⟨bb⟩).toFunctor.obj ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≅
        (Φ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj w.snd) :=
    CategoricalPullback.mkIso (eA_iso _ ≪≫ β₁ w) (eB_iso _ ≪≫ β₂ w) (hΞhom w)
  have hΗhom : ∀ z : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor,
      (b.app ⟨bb⟩).toFunctor.map (𝟙 _) ≫ ((t.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom =
        ((Γ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map (γ z).hom := by
    intro z
    have hziso : ((t'.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom =
        (θ.inv.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
          ((t.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom :=
      rfl
    have hw : (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.fst ≫
          ((t'.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom =
        ((δ.app ⟨bb⟩).toFunctor.obj z.fst).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.snd :=
      z.iso.hom.w
    symm
    calc ((Γ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst).iso.hom ≫
          (snd.app ⟨bb⟩).toFunctor.map (γ z).hom
        = (θ.hom.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
            (snd.app ⟨bb⟩).toFunctor.map z.iso.inv.fst ≫
            (snd.app ⟨bb⟩).toFunctor.map ((eA.hom.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
            (snd.app ⟨bb⟩).toFunctor.map ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
            (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.snd := by
          rw [hΓiso]
          simp only [γ, α₁', α₂', eA_iso, eB_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
            Iso.symm_inv, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = (θ.hom.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
            (snd.app ⟨bb⟩).toFunctor.map z.iso.inv.fst ≫
            (((δ.app ⟨bb⟩).toFunctor.obj z.fst).iso.hom ≫
              (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.snd) := by
          rw [hq_coh_pt z.fst]
          simp only [Category.assoc]
          rw [show (snd.app ⟨bb⟩).toFunctor.map ((eB.hom.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
                (snd.app ⟨bb⟩).toFunctor.map ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
                (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.snd =
              (snd.app ⟨bb⟩).toFunctor.map z.iso.hom.snd from by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hB_hom z.fst,
              CategoryTheory.Functor.map_id, Category.id_comp]]
      _ = (θ.hom.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
            (snd.app ⟨bb⟩).toFunctor.map z.iso.inv.fst ≫
            ((snd.app ⟨bb⟩).toFunctor.map z.iso.hom.fst ≫
              ((θ.inv.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
                ((t.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom)) := by
          rw [← hw, hziso]
      _ = (b.app ⟨bb⟩).toFunctor.map (𝟙 _) ≫ ((t.app ⟨bb⟩).toFunctor.obj z.snd).iso.hom := by
          rw [← Category.assoc ((snd.app ⟨bb⟩).toFunctor.map z.iso.inv.fst),
            ← CategoryTheory.Functor.map_comp,
            show z.iso.inv.fst ≫ z.iso.hom.fst = 𝟙 _ from
              congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.id_comp,
            ← Category.assoc ((θ.hom.as.app ⟨bb⟩).toNatTrans.app
              ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst),
            show (θ.hom.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
                (θ.inv.as.app ⟨bb⟩).toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst =
              𝟙 _ from
              congrArg (fun m => (m.as.app ⟨bb⟩).toNatTrans.app
                ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst) θ.hom_inv_id]
          simp
  let Η (z : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor) :
      (Γ.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≅
        (t.app ⟨bb⟩).toFunctor.obj z.snd :=
    CategoricalPullback.mkIso (Iso.refl _) (γ z) (hΗhom z)
  let F : CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor ⥤
      CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor :=
    { obj := fun w => ⟨(h.app ⟨bb⟩).toFunctor.obj w.fst, w.snd, Ξ w⟩
      map := fun {w₁ w₂} k => ⟨(h.app ⟨bb⟩).toFunctor.map k.fst, k.snd, by
        have hA : ((δ.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map k.fst)).fst ≫
              (eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w₂.fst) =
            (eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w₁.fst) ≫
              (h.app ⟨bb⟩).toFunctor.map k.fst :=
          (eA.hom.as.app ⟨bb⟩).toNatTrans.naturality _
        have hB : ((δ.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map k.fst)).snd ≫
              (eB.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w₂.fst) =
            (eB.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w₁.fst) ≫
              (h.app ⟨bb⟩).toFunctor.map k.fst :=
          (eB.hom.as.app ⟨bb⟩).toNatTrans.naturality _
        have hkw₁ : k.fst ≫ w₂.iso.hom.fst =
            w₁.iso.hom.fst ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).fst :=
          congrArg CategoricalPullback.Hom.fst k.w
        have hkw₂ : (h.app ⟨bb⟩).toFunctor.map k.fst ≫ w₂.iso.hom.snd =
            w₁.iso.hom.snd ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).snd :=
          congrArg CategoricalPullback.Hom.snd k.w
        apply CategoricalPullback.hom_ext
        · change ((δ.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map k.fst)).fst ≫
              ((eA.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫
                (h.app ⟨bb⟩).toFunctor.map w₂.iso.hom.fst) =
            ((eA.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫
              (h.app ⟨bb⟩).toFunctor.map w₁.iso.hom.fst) ≫
              (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst)
          rw [← Category.assoc, hA, Category.assoc, ← CategoryTheory.Functor.map_comp,
            hkw₁, CategoryTheory.Functor.map_comp, Category.assoc]
          rfl
        · change ((δ.app ⟨bb⟩).toFunctor.map ((h.app ⟨bb⟩).toFunctor.map k.fst)).snd ≫
              ((eB.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫ w₂.iso.hom.snd) =
            ((eB.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫ w₁.iso.hom.snd) ≫
              ((t.app ⟨bb⟩).toFunctor.map k.snd).snd
          rw [← Category.assoc, hB, Category.assoc, hkw₂, Category.assoc]⟩
      map_id := fun w => by
        apply CategoricalPullback.hom_ext
        · exact CategoryTheory.Functor.map_id _ _
        · rfl
      map_comp := fun k₁ k₂ => by
        apply CategoricalPullback.hom_ext
        · exact CategoryTheory.Functor.map_comp _ _ _
        · rfl }
  have hγ_nat : ∀ {z₁ z₂ : CategoricalPullback (δ.app ⟨bb⟩).toFunctor
        (t'.app ⟨bb⟩).toFunctor} (k : z₁ ⟶ z₂),
      (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst) ≫ (γ z₂).hom =
        (γ z₁).hom ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).snd := by
    intro z₁ z₂ k
    dsimp only [γ, Iso.trans_hom, Iso.symm_hom]
    calc (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst) ≫
          (α₁' z₂).inv ≫ (α₂' z₂).hom
        = (α₁' z₁).inv ≫ ((α₁' z₁).hom ≫
            (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst)) ≫
            (α₁' z₂).inv ≫ (α₂' z₂).hom := by
          rw [← Category.assoc (α₁' z₁).inv, ← Category.assoc (α₁' z₁).inv, Iso.inv_hom_id,
            Category.id_comp]
      _ = (α₁' z₁).inv ≫ (k.fst ≫ (α₁' z₂).hom) ≫ (α₁' z₂).inv ≫ (α₂' z₂).hom := by
          rw [← hα₁'_nat k]
      _ = (α₁' z₁).inv ≫ k.fst ≫ (α₂' z₂).hom := by
          rw [Category.assoc, ← Category.assoc (α₁' z₂).hom, Iso.hom_inv_id, Category.id_comp]
      _ = _ := by rw [hα₂'_nat k, Category.assoc]
  let G : CategoricalPullback (δ.app ⟨bb⟩).toFunctor (t'.app ⟨bb⟩).toFunctor ⥤
      CategoricalPullback (Γ.app ⟨bb⟩).toFunctor (t.app ⟨bb⟩).toFunctor :=
    { obj := fun z => ⟨((t.app ⟨bb⟩).toFunctor.obj z.snd).fst, z.snd, Η z⟩
      map := fun {z₁ z₂} k => ⟨((t.app ⟨bb⟩).toFunctor.map k.snd).fst, k.snd, by
        apply CategoricalPullback.hom_ext
        · change ((t.app ⟨bb⟩).toFunctor.map k.snd).fst ≫ (𝟙 _) =
            (𝟙 _) ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).fst
          simp
        · change (h.app ⟨bb⟩).toFunctor.map (((t.app ⟨bb⟩).toFunctor.map k.snd).fst) ≫
              (γ z₂).hom =
            (γ z₁).hom ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).snd
          exact hγ_nat k⟩
      map_id := fun z => by
        apply CategoricalPullback.hom_ext
        · exact congrArg (fun m => m.fst) ((t.app ⟨bb⟩).toFunctor.map_id z.snd)
        · rfl
      map_comp := fun k₁ k₂ => by
        apply CategoricalPullback.hom_ext
        · exact congrArg (fun m => m.fst) ((t.app ⟨bb⟩).toFunctor.map_comp k₁.snd k₂.snd)
        · rfl }
  refine CategoryTheory.Equivalence.mk G F ?_ ?_
  · refine NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso (α₁' z) (Iso.refl _) ?_) ?_
    · have hA : ((δ.app ⟨bb⟩).toFunctor.map (α₁' z).hom).fst ≫
            (eA.hom.as.app ⟨bb⟩).toNatTrans.app
              ((h.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst) =
          (eA.hom.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ (α₁' z).hom :=
        (eA.hom.as.app ⟨bb⟩).toNatTrans.naturality _
      have hB : ((δ.app ⟨bb⟩).toFunctor.map (α₁' z).hom).snd ≫
            (eB.hom.as.app ⟨bb⟩).toNatTrans.app
              ((h.app ⟨bb⟩).toFunctor.obj ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst) =
          (eB.hom.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ (α₁' z).hom :=
        (eB.hom.as.app ⟨bb⟩).toNatTrans.naturality _
      apply CategoricalPullback.hom_ext
      · change ((δ.app ⟨bb⟩).toFunctor.map (α₁' z).hom).fst ≫
            ((eA.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫ (h.app ⟨bb⟩).toFunctor.map (𝟙 _)) =
          z.iso.hom.fst ≫ ((t'.app ⟨bb⟩).toFunctor.map (𝟙 z.snd)).fst
        erw [CategoryTheory.Functor.map_id, Category.comp_id,
          show ((t'.app ⟨bb⟩).toFunctor.map (𝟙 z.snd)).fst = 𝟙 _ from
            congrArg CategoricalPullback.Hom.fst ((t'.app ⟨bb⟩).toFunctor.map_id z.snd),
          Category.comp_id, hA]
        dsimp only [α₁', Iso.trans_hom, Iso.symm_hom, eA_iso]
        erw [← Category.assoc, hA_hom z.fst, Category.id_comp]
      · change ((δ.app ⟨bb⟩).toFunctor.map (α₁' z).hom).snd ≫
            ((eB.hom.as.app ⟨bb⟩).toNatTrans.app _ ≫ (γ z).hom) =
          z.iso.hom.snd ≫ ((t'.app ⟨bb⟩).toFunctor.map (𝟙 z.snd)).snd
        erw [show ((t'.app ⟨bb⟩).toFunctor.map (𝟙 z.snd)).snd = 𝟙 _ from
            congrArg CategoricalPullback.Hom.snd ((t'.app ⟨bb⟩).toFunctor.map_id z.snd),
          Category.comp_id, ← Category.assoc, hB, Category.assoc]
        dsimp only [γ, α₁', α₂', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          eA_iso, eB_iso]
        simp only [Category.assoc]
        erw [← Category.assoc z.iso.hom.fst,
          show z.iso.hom.fst ≫ z.iso.inv.fst = 𝟙 _ from
            congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
          Category.id_comp, ← Category.assoc ((eA.inv.as.app ⟨bb⟩).toNatTrans.app z.fst),
          hA_inv z.fst, Category.id_comp,
          ← Category.assoc ((eB.hom.as.app ⟨bb⟩).toNatTrans.app z.fst), hB_hom z.fst,
          Category.id_comp]
    · intro z₁ z₂ k
      apply CategoricalPullback.hom_ext
      · exact hα₁'_nat k
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine NatIso.ofComponents
      (fun w => CategoricalPullback.mkIso
        ⟨w.iso.inv.fst, w.iso.hom.fst,
          congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id,
          congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id⟩
        (Iso.refl _) ?_) ?_
    · apply CategoricalPullback.hom_ext
      · change w.iso.inv.fst ≫ w.iso.hom.fst =
          𝟙 _ ≫ ((t.app ⟨bb⟩).toFunctor.map (𝟙 w.snd)).fst
        rw [Category.id_comp,
          show ((t.app ⟨bb⟩).toFunctor.map (𝟙 w.snd)).fst = 𝟙 _ from
            congrArg CategoricalPullback.Hom.fst ((t.app ⟨bb⟩).toFunctor.map_id w.snd)]
        exact congrArg CategoricalPullback.Hom.fst w.iso.inv_hom_id
      · change (h.app ⟨bb⟩).toFunctor.map w.iso.inv.fst ≫ w.iso.hom.snd =
          (γ (F.obj w)).hom ≫ ((t.app ⟨bb⟩).toFunctor.map (𝟙 w.snd)).snd
        have hγFw : (γ (F.obj w)).hom =
            (h.app ⟨bb⟩).toFunctor.map w.iso.inv.fst ≫ w.iso.hom.snd := by
          show (((β₁ w).inv ≫ (eA.inv.as.app ⟨bb⟩).toNatTrans.app
                ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
              (eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst)) ≫
              ((eB.inv.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                ((eB.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                  w.iso.hom.snd)) =
            (h.app ⟨bb⟩).toFunctor.map w.iso.inv.fst ≫ w.iso.hom.snd
          simp only [Category.assoc]
          rw [show (eA.inv.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                (eA.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                (eB.inv.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                (eB.hom.as.app ⟨bb⟩).toNatTrans.app ((h.app ⟨bb⟩).toFunctor.obj w.fst) ≫
                w.iso.hom.snd = w.iso.hom.snd from by
            rw [← Category.assoc, hA_inv _, Category.id_comp, ← Category.assoc, hB_inv _,
              Category.id_comp]]
          rfl
        rw [hγFw, show ((t.app ⟨bb⟩).toFunctor.map (𝟙 w.snd)).snd = 𝟙 _ from
            congrArg CategoricalPullback.Hom.snd ((t.app ⟨bb⟩).toFunctor.map_id w.snd),
          Category.comp_id]
    · intro w₁ w₂ k
      apply CategoricalPullback.hom_ext
      · have hkw : k.fst ≫ w₂.iso.hom.fst =
            w₁.iso.hom.fst ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).fst :=
          congrArg CategoricalPullback.Hom.fst k.w
        calc ((t.app ⟨bb⟩).toFunctor.map k.snd).fst ≫ w₂.iso.inv.fst
            = w₁.iso.inv.fst ≫ (w₁.iso.hom.fst ≫ ((t.app ⟨bb⟩).toFunctor.map k.snd).fst) ≫
                w₂.iso.inv.fst := by
              rw [← Category.assoc w₁.iso.inv.fst, ← Category.assoc w₁.iso.inv.fst,
                show w₁.iso.inv.fst ≫ w₁.iso.hom.fst = 𝟙 _ from
                  congrArg CategoricalPullback.Hom.fst w₁.iso.inv_hom_id,
                Category.id_comp]
          _ = w₁.iso.inv.fst ≫ (k.fst ≫ w₂.iso.hom.fst) ≫ w₂.iso.inv.fst := by
              rw [← hkw]
          _ = _ := by
              rw [Category.assoc,
                show w₂.iso.hom.fst ≫ w₂.iso.inv.fst = 𝟙 _ from
                  congrArg CategoricalPullback.Hom.fst w₂.iso.hom_inv_id]
              erw [Category.comp_id]; rfl
      · exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The fibre equivalence `graphPullbackEquiv` commutes with restriction along a map
of test schemes, up to natural isomorphism. -/
private lemma graphPullbackEquiv_nat {A Q X : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom A X) (snd : StackInGroupoids.Hom Q X)
    (h : StackInGroupoids.Hom A Q)
    (θ : (𝟙 A.toSchPseudofunctor ≫ b) ≅ (h ≫ snd))
    (δ : Q.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} snd snd)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (hcoh : eA.hom ▷ snd = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd) snd).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} snd snd).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd) snd).inv ≫ eB.hom ▷ snd)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} b snd))
    {bb bb' : Scheme.{u}ᵒᵖ} (u : bb ⟶ bb') :
    Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ
        (t.vcomp (graphDiagMap b snd h θ)) u ⋙
        (graphPullbackEquiv b snd h θ δ eA eB hcoh t bb').functor ≅
      (graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
            (𝟙 A.toSchPseudofunctor) h θ) t u) := by
  let Γ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
    (𝟙 A.toSchPseudofunctor) h θ
  let Φ := graphDiagMap b snd h θ
  let t' := t.vcomp Φ
  have hA_hom : ∀ (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩),
      (eA.hom.as.app ⟨c⟩).toNatTrans.app y ≫ (eA.inv.as.app ⟨c⟩).toNatTrans.app y = 𝟙 _ :=
    fun c y => congrArg (fun m => (m.as.app ⟨c⟩).toNatTrans.app y) eA.hom_inv_id
  have hA_inv : ∀ (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩),
      (eA.inv.as.app ⟨c⟩).toNatTrans.app y ≫ (eA.hom.as.app ⟨c⟩).toNatTrans.app y = 𝟙 _ :=
    fun c y => congrArg (fun m => (m.as.app ⟨c⟩).toNatTrans.app y) eA.inv_hom_id
  have hB_hom : ∀ (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩),
      (eB.hom.as.app ⟨c⟩).toNatTrans.app y ≫ (eB.inv.as.app ⟨c⟩).toNatTrans.app y = 𝟙 _ :=
    fun c y => congrArg (fun m => (m.as.app ⟨c⟩).toNatTrans.app y) eB.hom_inv_id
  have hB_inv : ∀ (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩),
      (eB.inv.as.app ⟨c⟩).toNatTrans.app y ≫ (eB.hom.as.app ⟨c⟩).toNatTrans.app y = 𝟙 _ :=
    fun c y => congrArg (fun m => (m.as.app ⟨c⟩).toNatTrans.app y) eB.inv_hom_id
  let eA_iso (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩) :
      ((δ.app ⟨c⟩).toFunctor.obj y).fst ≅ y :=
    ⟨(eA.hom.as.app ⟨c⟩).toNatTrans.app y, (eA.inv.as.app ⟨c⟩).toNatTrans.app y,
      hA_hom c y, hA_inv c y⟩
  let eB_iso (c : Scheme.{u}ᵒᵖ) (y : Q.toSchPseudofunctor.obj ⟨c⟩) :
      ((δ.app ⟨c⟩).toFunctor.obj y).snd ≅ y :=
    ⟨(eB.hom.as.app ⟨c⟩).toNatTrans.app y, (eB.inv.as.app ⟨c⟩).toNatTrans.app y,
      hB_hom c y, hB_inv c y⟩
  let α₁' (c : Scheme.{u}ᵒᵖ)
      (z : CategoricalPullback (δ.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
      z.fst ≅ (h.app ⟨c⟩).toFunctor.obj ((t.app ⟨c⟩).toFunctor.obj z.snd).fst :=
    (eA_iso c z.fst).symm ≪≫
      ⟨z.iso.hom.fst, z.iso.inv.fst,
        congrArg CategoricalPullback.Hom.fst z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id⟩
  let α₂' (c : Scheme.{u}ᵒᵖ)
      (z : CategoricalPullback (δ.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
      z.fst ≅ ((t.app ⟨c⟩).toFunctor.obj z.snd).snd :=
    (eB_iso c z.fst).symm ≪≫
      ⟨z.iso.hom.snd, z.iso.inv.snd,
        congrArg CategoricalPullback.Hom.snd z.iso.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd z.iso.inv_hom_id⟩
  let γ' (c : Scheme.{u}ᵒᵖ)
      (z : CategoricalPullback (δ.app ⟨c⟩).toFunctor (t'.app ⟨c⟩).toFunctor) :
      (h.app ⟨c⟩).toFunctor.obj ((t.app ⟨c⟩).toFunctor.obj z.snd).fst ≅
        ((t.app ⟨c⟩).toFunctor.obj z.snd).snd :=
    (α₁' c z).symm ≪≫ α₂' c z
  have hΓnat_fst : ∀ a : A.toSchPseudofunctor.obj ⟨bb⟩,
      ((Γ.naturality u.toLoc).hom.toNatTrans.app a).fst =
        𝟙 ((A.toSchPseudofunctor.map u.toLoc).toFunctor.obj a) :=
    fun a => CategoryTheory.Pseudofunctor.StrongTrans.id_naturality_hom_app u.toLoc a
  have hΓnat_snd : ∀ a : A.toSchPseudofunctor.obj ⟨bb⟩,
      ((Γ.naturality u.toLoc).hom.toNatTrans.app a).snd =
        (h.naturality u.toLoc).hom.toNatTrans.app a :=
    fun a => rfl
  have hA_nat : ∀ q : Q.toSchPseudofunctor.obj ⟨bb⟩,
      ((δ.naturality u.toLoc).hom.toNatTrans.app q).fst ≫
          (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((eA.hom.as.app ⟨bb⟩).toNatTrans.app q) =
        (eA.hom.as.app ⟨bb'⟩).toNatTrans.app
          ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj q) := by
    intro q
    have h := (congrArg (fun m => m.toNatTrans.app q) (eA.hom.as.naturality u.toLoc)).symm
    simp [TauCeti.Stack.twoFiberProduct.fst] at h
    erw [Category.comp_id] at h
    exact h
  have hB_nat : ∀ q : Q.toSchPseudofunctor.obj ⟨bb⟩,
      ((δ.naturality u.toLoc).hom.toNatTrans.app q).snd ≫
          (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((eB.hom.as.app ⟨bb⟩).toNatTrans.app q) =
        (eB.hom.as.app ⟨bb'⟩).toNatTrans.app
          ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj q) := by
    intro q
    have h := (congrArg (fun m => m.toNatTrans.app q) (eB.hom.as.naturality u.toLoc)).symm
    simp [TauCeti.Stack.twoFiberProduct.snd] at h
    erw [Category.comp_id] at h
    exact h
  refine ⟨NatIso.ofComponents (fun z => CategoricalPullback.mkIso
      ⟨((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst,
        ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst,
        congrArg CategoricalPullback.Hom.fst
          (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd),
        congrArg CategoricalPullback.Hom.fst
          (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality u.toLoc) z.snd)⟩
      (Iso.refl _) ?_) ?_⟩
  · apply CategoricalPullback.hom_ext
    · have hiso_fst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
          ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.fst =
        ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst := by
        have hh := congrArg CategoricalPullback.Hom.fst
          (twoFibreProduct_map_obj_iso_hom.{u, u + 1} Γ t u
            ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z))
        have hEiso : ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z).iso.hom.fst =
            𝟙 ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst :=
          rfl
        calc ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
              ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.fst
            = ((Γ.naturality u.toLoc).hom.toNatTrans.app
                ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst).fst ≫
              (A.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z).iso.hom.fst) ≫
              ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
            hh
          _ = ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).fst := by
              rw [hΓnat_fst, hEiso]
              erw [CategoryTheory.Functor.map_id, Category.id_comp]
              exact Category.id_comp _
      change ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
            ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.fst =
        𝟙 _ ≫ ((t.app ⟨bb'⟩).toFunctor.map (𝟙 _)).fst
      rw [hiso_fst,
        show ((t.app ⟨bb'⟩).toFunctor.map (𝟙 _)).fst = 𝟙 _ from
          congrArg CategoricalPullback.Hom.fst ((t.app ⟨bb'⟩).toFunctor.map_id _),
        Category.comp_id]
      exact congrArg CategoricalPullback.Hom.fst
        (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd)
    · have hiso_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
          ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.snd =
        (h.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst ≫
          (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map (γ' bb z).hom ≫
          ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd := by
        have hh := congrArg CategoricalPullback.Hom.snd
          (twoFibreProduct_map_obj_iso_hom.{u, u + 1} Γ t u
            ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z))
        have h2 : ((Γ.naturality u.toLoc).hom.toNatTrans.app
              (((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z).fst)).snd ≫
            (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z).iso.hom.snd) ≫
            ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
            ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.snd :=
          hh.symm
        rw [hΓnat_snd] at h2
        exact h2.symm
      have ht'_fst : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
          (h.app ⟨bb'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
            (h.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨bb⟩).toFunctor.obj z.snd).fst :=
        congrArg CategoricalPullback.Hom.fst
          (Pseudofunctor.StrongTrans.comp_naturality_hom_app t Φ u.toLoc z.snd)
      have ht'_snd : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
          ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd := by
        have h1 := congrArg CategoricalPullback.Hom.snd
          (Pseudofunctor.StrongTrans.comp_naturality_hom_app t Φ u.toLoc z.snd)
        calc ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd
            = ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd ≫ 𝟙 _ := h1
          _ = ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd := Category.comp_id _
      have hα₁' : (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).hom ≫
            ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst =
          (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map (α₁' bb z).hom := by
        have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z).iso.hom.fst =
            ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
              (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.fst ≫
              ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst :=
          congrArg CategoricalPullback.Hom.fst
            (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ t' u z)
        dsimp only [α₁', Iso.trans_hom, Iso.symm_hom, eA_iso]
        rw [hiso, Category.assoc, Category.assoc, Category.assoc,
          show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).fst ≫
              ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst = 𝟙 _ from
            congrArg CategoricalPullback.Hom.fst
              (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
        erw [Category.comp_id]
        rw [← Category.assoc, CategoryTheory.Functor.map_comp]
        congr 1
        calc (eA.inv.as.app ⟨bb'⟩).toNatTrans.app
              ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
              ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).fst
            = (eA.inv.as.app ⟨bb'⟩).toNatTrans.app _ ≫
                ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).fst ≫
                ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((eA.hom.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
                  (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((eA.inv.as.app ⟨bb⟩).toNatTrans.app z.fst)) := by
              rw [← CategoryTheory.Functor.map_comp, hA_hom bb z.fst]
              erw [CategoryTheory.Functor.map_id, Category.comp_id]
          _ = (eA.inv.as.app ⟨bb'⟩).toNatTrans.app _ ≫
                ((eA.hom.as.app ⟨bb'⟩).toNatTrans.app _) ≫
                (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eA.inv.as.app ⟨bb⟩).toNatTrans.app z.fst) := by
              rw [← Category.assoc (((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).fst),
                hA_nat]; rfl
          _ = _ := by erw [← Category.assoc, hA_inv bb' _, Category.id_comp]
      have hα₂' : ((eB.inv.as.app ⟨bb'⟩).toNatTrans.app
            ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z).iso.hom.snd) ≫
            ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd =
          (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
        have hiso : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z).iso.hom.snd =
            ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
              (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map z.iso.hom.snd ≫
              ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd :=
          congrArg CategoricalPullback.Hom.snd
            (twoFibreProduct_map_obj_iso_hom.{u, u + 1} δ t' u z)
        rw [hiso, Category.assoc, Category.assoc, Category.assoc,
          show ((t'.naturality u.toLoc).inv.toNatTrans.app z.snd).snd ≫
              ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd = 𝟙 _ from
            congrArg CategoricalPullback.Hom.snd
              (Cat.Hom.inv_hom_id_toNatTrans_app (t'.naturality u.toLoc) z.snd)]
        erw [Category.comp_id]
        rw [← Category.assoc, CategoryTheory.Functor.map_comp]
        congr 1
        calc (eB.inv.as.app ⟨bb'⟩).toNatTrans.app
              ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
              ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).snd
            = (eB.inv.as.app ⟨bb'⟩).toNatTrans.app _ ≫
                ((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).snd ≫
                ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((eB.hom.as.app ⟨bb⟩).toNatTrans.app z.fst) ≫
                  (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst)) := by
              rw [← CategoryTheory.Functor.map_comp, hB_hom bb z.fst]
              erw [CategoryTheory.Functor.map_id, Category.comp_id]
          _ = (eB.inv.as.app ⟨bb'⟩).toNatTrans.app _ ≫
                ((eB.hom.as.app ⟨bb'⟩).toNatTrans.app _) ≫
                (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst) := by
              rw [← Category.assoc (((δ.naturality u.toLoc).hom.toNatTrans.app z.fst).snd),
                hB_nat]; rfl
          _ = _ := by erw [← Category.assoc, hB_inv bb' _, Category.id_comp]
      change (h.app ⟨bb'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u).obj
            ((graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor.obj z)).iso.hom.snd =
        (γ' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).hom ≫
          ((t.app ⟨bb'⟩).toFunctor.map (𝟙 _)).snd
      rw [hiso_snd]
      erw [← Category.assoc
        ((h.app ⟨bb'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).fst),
        ← ht'_fst]
      change ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
          ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
            ((α₁' bb z).inv ≫ ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) ≫
            ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd) =
        (γ' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).hom ≫
          ((t.app ⟨bb'⟩).toFunctor.map (𝟙 _)).snd
      have hstep : ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
            (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
              ((α₁' bb z).inv ≫ ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) =
          (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv ≫
            (((eB.inv.as.app ⟨bb'⟩).toNatTrans.app
                ((Q.toSchPseudofunctor.map u.toLoc).toFunctor.obj z.fst) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z).iso.hom.snd) ≫
              ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).snd) := by
        calc ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst ≫
              (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((α₁' bb z).inv ≫ ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd))
            = (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv ≫
                ((α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).hom ≫
                  ((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst) ≫
                (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map (α₁' bb z).inv ≫
                (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
              erw [CategoryTheory.Functor.map_comp,
                ← Category.assoc (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv,
                ← Category.assoc (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv,
                Iso.inv_hom_id, Category.id_comp, Category.assoc]
          _ = (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv ≫
                (((Q.toSchPseudofunctor.map u.toLoc).toFunctor.map (α₁' bb z).hom ≫
                  (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map (α₁' bb z).inv) ≫
                  (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd)) := by
              simp only [hα₁', Category.assoc]
          _ = (α₁' bb' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z)).inv ≫
                (Q.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((eB.inv.as.app ⟨bb⟩).toNatTrans.app z.fst ≫ z.iso.hom.snd) := by
              simp only [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                CategoryTheory.Functor.map_id]
              erw [Category.id_comp]
          _ = _ := by erw [← hα₂']
      rw [← Category.assoc (((t'.naturality u.toLoc).hom.toNatTrans.app z.snd).fst),
        hstep, Category.assoc, Category.assoc, ht'_snd]
      simp only [Category.assoc]
      rw [show ((t.naturality u.toLoc).hom.toNatTrans.app z.snd).snd ≫
            ((t.naturality u.toLoc).inv.toNatTrans.app z.snd).snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd
            (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) z.snd),
        show ((t.app ⟨bb'⟩).toFunctor.map
            (𝟙 ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t' u).obj z).snd)).snd = 𝟙 _ from
          congrArg CategoricalPullback.Hom.snd ((t.app ⟨bb'⟩).toFunctor.map_id _)]
      erw [Category.comp_id, Category.comp_id]
      dsimp only [γ', α₁', α₂', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        eA_iso, eB_iso]
      simp only [Category.assoc]
      rfl
  · intro z₁ z₂ k
    apply CategoricalPullback.hom_ext
    · exact congrArg (fun m => m.fst)
        ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k.snd)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The graph morphism `A ⟶ A ×_X Q` of `h : A ⟶ Q` over `snd : Q ⟶ X` is proper as a
morphism of stacks when the relative diagonal of `snd` is proper: its base change along any
`t : h_T ⟶ A ×_X Q` is equivalent, over `h_T`, to the base change of the diagonal along
`h_T ⟶ Q ×_X Q`, so the representing algebraic spaces and their proper projections transport. -/
@[blueprint "fiber_cycle_cartier_graph_isProperStack"]
theorem graphIsProperStack_of_diagonal_isProper {A Q X : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom A X) (snd : StackInGroupoids.Hom Q X)
    (h : StackInGroupoids.Hom A Q)
    (θ : (𝟙 A.toSchPseudofunctor ≫ b) ≅ (h ≫ snd))
    (δ : Q.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} snd snd)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd ≅ 𝟙 Q.toSchPseudofunctor)
    (hcoh : eA.hom ▷ snd = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} snd snd) snd).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} snd snd).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} snd snd) snd).inv ≫ eB.hom ▷ snd)
    (hδ : IsProperStack δ) :
    IsProperStack (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
      (𝟙 A.toSchPseudofunctor) h θ) := by
  let Γ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} b snd
    (𝟙 A.toSchPseudofunctor) h θ
  let Φ := graphDiagMap b snd h θ
  refine ⟨fun T => A.isGroupoid T, fun T => (twoFibreProductStack b snd).isGroupoid T, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hδ.2.2 T (t.vcomp Φ)
  let E (bb : Scheme.{u}ᵒᵖ) :=
    (graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).functor
  let nat_E {bb bb' : Scheme.{u}ᵒᵖ} (u : bb ⟶ bb') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ (t.vcomp Φ) u ⋙ E bb' ≅
        E bb ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} Γ t u :=
    Classical.choice (graphPullbackEquiv_nat b snd h θ δ eA eB hcoh t u)
  let R' : SpaceRep Γ t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun bb => R.equiv bb ⋙ E bb
      isEquivalence := fun bb =>
        let : (R.equiv bb).IsEquivalence := R.isEquivalence bb
        let : (E bb).IsEquivalence :=
          (graphPullbackEquiv b snd h θ δ eA eB hcoh t bb).isEquivalence_functor
        inferInstance
      naturality := fun {bb bb'} u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (E bb') ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv bb) (nat_E u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  have hbase : R'.toBase = R.toBase := by
    ext bb x; rfl
  refine ⟨R', ?_⟩
  rw [hbase]
  exact hR


end HodgeAtoms.Stack
