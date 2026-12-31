module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_product_algebraic_space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Fibrewise comparison functor from a category equipped with a base functor and indexed lifts
into the categorical pullback forming a fibre of the target relative Čech level. -/
private def relativeCechFibreFunctor {G H : SchPseudofunctor.{u}} (t : H ⟶ G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {k : ℕ} {D : Type (u + 1)} [Category.{u} D]
    (p : D ⥤ G.obj b) (π : Fin (k + 1) → (D ⥤ H.obj b))
    (c : ∀ i, π i ⋙ (t.app b).toFunctor ≅ p) :
    D ⥤ Limits.CategoricalPullback
      (((𝟙 G ≫ relativeCechPowerDiagonal (Fin (k + 1)) G).app b).toFunctor)
      ((relativeCechPowerHom (Fin (k + 1)) t).app b).toFunctor where
  obj x :=
    { fst := p.obj x
      snd := fun i => (π i).obj x
      iso :=
        { hom := fun i => (c i).inv.app x
          inv := fun i => (c i).hom.app x
          hom_inv_id := funext fun i => (c i).inv_hom_id_app x
          inv_hom_id := funext fun i => (c i).hom_inv_id_app x } }
  map u :=
    { fst := p.map u
      snd := fun i => (π i).map u
      w := funext fun i => (c i).inv.naturality u }
  map_id x := by
    apply Limits.CategoricalPullback.hom_ext
    · exact p.map_id x
    · funext i; exact (π i).map_id x
  map_comp u v := by
    apply Limits.CategoricalPullback.hom_ext
    · exact p.map_comp u v
    · funext i; exact (π i).map_comp u v

/-- A pseudofunctor equipped with a map to `G` and a finite indexed family of compatible lifts
along `t : H ⟶ G` lifts to the target relative Čech level `relativeCechLevel (Fin (m + 1)) (𝟙 G) t`. -/
private theorem relativeCechTargetLift {G H Z : SchPseudofunctor.{u}} (t : H ⟶ G) (m : ℕ)
    (p : Z ⟶ G) (π : Fin (m + 1) → (Z ⟶ H)) (c : ∀ i, π i ≫ t ≅ p) :
    ∃ (L : Z ⟶ relativeCechLevel.{u + 1, u, u, u + 1} (Fin (m + 1)) (𝟙 G) t)
      (eA : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (𝟙 G ≫ relativeCechPowerDiagonal (Fin (m + 1)) G)
          (relativeCechPowerHom (Fin (m + 1)) t) ≅ p)
      (eB : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, ∀ x : Z.obj b,
        ((L.app b).toFunctor.obj x).snd ≅ fun i => ((π i).app b).toFunctor.obj x),
      (∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : Z.obj b} (u : x ⟶ y),
        ((L.app b).toFunctor.map u).snd ≫ (eB b y).hom =
          (eB b x).hom ≫ (fun i => ((π i).app b).toFunctor.map u)) ∧
      (∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.obj b) (i : Fin (m + 1)),
        (eA.hom.as.app b).toNatTrans.app x ≫ ((c i).inv.as.app b).toNatTrans.app x =
          ((L.app b).toFunctor.obj x).iso.hom i ≫
            (t.app b).toFunctor.map ((eB b x).hom i)) := by
  let fDiag : G ⟶ G.comp (catPower (Fin (m + 1))) :=
    𝟙 G ≫ relativeCechPowerDiagonal (Fin (m + 1)) G
  let gPow : H.comp (catPower (Fin (m + 1))) ⟶ G.comp (catPower (Fin (m + 1))) :=
    relativeCechPowerHom (Fin (m + 1)) t
  let Bmap : Z ⟶ H.comp (catPower (Fin (m + 1))) :=
    { app := fun b => (Functor.pi' (fun i => ((π i).app b).toFunctor)).toCatHom
      naturality := fun {a₀ b₀} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := fun i => ((π i).naturality u).hom.toNatTrans.app x
              inv := fun i => ((π i).naturality u).inv.toNatTrans.app x
              hom_inv_id := funext fun i =>
                Cat.Hom.hom_inv_id_toNatTrans_app ((π i).naturality u) x
              inv_hom_id := funext fun i =>
                Cat.Hom.inv_hom_id_toNatTrans_app ((π i).naturality u) x })
          (fun {x y} φ => funext fun i =>
            ((π i).naturality u).hom.toNatTrans.naturality φ))
      naturality_naturality := fun {a₀ b₀ u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext x
        funext i
        let q := ((π i).naturality u).hom.toNatTrans.app x
        change ((π i).app b₀).toFunctor.map (𝟙 _) ≫ q = q ≫ 𝟙 _
        simp
      naturality_id := fun b₀ => by
        ext x
        funext i
        let p₁ := ((π i).naturality (𝟙 b₀)).hom.toNatTrans.app x
        let q := (H.mapId b₀).hom.toNatTrans.app (((π i).app b₀).toFunctor.obj x)
        let r := (Z.mapId b₀).hom.toNatTrans.app x
        change p₁ ≫ (q ≫ 𝟙 _) = ((π i).app b₀).toFunctor.map r ≫ 𝟙 _ ≫ 𝟙 _
        have h := congrArg (fun k => k.toNatTrans.app x) ((π i).naturality_id b₀)
        change p₁ ≫ q = ((π i).app b₀).toFunctor.map r ≫ 𝟙 _ ≫ 𝟙 _ at h
        simpa only [Category.comp_id] using h
      naturality_comp := fun {a₀ b₀ c₀} u v => by
        ext x
        funext i
        let p₁ := ((π i).naturality (u ≫ v)).hom.toNatTrans.app x
        let q := (H.mapComp u v).hom.toNatTrans.app (((π i).app a₀).toFunctor.obj x)
        let r := (Z.mapComp u v).hom.toNatTrans.app x
        let s := ((π i).naturality v).hom.toNatTrans.app ((Z.map u).toFunctor.obj x)
        let d := (H.map v).toFunctor.map (((π i).naturality u).hom.toNatTrans.app x)
        change p₁ ≫ (q ≫ 𝟙 _) = ((π i).app c₀).toFunctor.map r ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _
        have h := congrArg (fun k => k.toNatTrans.app x) ((π i).naturality_comp u v)
        change p₁ ≫ q = ((π i).app c₀).toFunctor.map r ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _ at h
        simpa only [Category.comp_id] using h }
  let θ : p ≫ fDiag ≅ Bmap ≫ gPow :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x =>
          { hom := fun i => ((c i).inv.as.app b).toNatTrans.app x
            inv := fun i => ((c i).hom.as.app b).toNatTrans.app x
            hom_inv_id := funext fun i =>
              congrArg (fun (q : p ⟶ p) => (q.as.app b).toNatTrans.app x) (c i).inv_hom_id
            inv_hom_id := funext fun i =>
              congrArg (fun (q : π i ≫ t ⟶ π i ≫ t) => (q.as.app b).toNatTrans.app x)
                (c i).hom_inv_id })
        (fun {x y} φ => funext fun i => ((c i).inv.as.app b).toNatTrans.naturality φ)))
      (by
        intro a₀ b₀ u
        ext x
        funext i
        have h := congrArg (fun k => k.toNatTrans.app x) ((c i).inv.as.naturality u)
        let A1 := ((c i).inv.as.app b₀).toNatTrans.app ((Z.map u).toFunctor.obj x)
        let A2 := (t.app b₀).toFunctor.map (((π i).naturality u).hom.toNatTrans.app x)
        let A3 := (t.naturality u).hom.toNatTrans.app (((π i).app a₀).toFunctor.obj x)
        let B1 := (p.naturality u).hom.toNatTrans.app x
        let B2 := (G.map u).toFunctor.map (((c i).inv.as.app a₀).toNatTrans.app x)
        change A1 ≫ 𝟙 _ ≫ A2 ≫ 𝟙 _ ≫ A3 ≫ 𝟙 _ = B1 ≫ B2 at h
        change A1 ≫ 𝟙 _ ≫ A2 ≫ 𝟙 _ ≫ A3 ≫ 𝟙 _ =
          (𝟙 _ ≫ B1 ≫ 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ B2
        simpa only [Category.id_comp, Category.comp_id] using h)
  obtain ⟨L, eA, eB, hθ⟩ :=
    (twoFibreProduct_universal.{u, u + 1} fDiag gPow Z).1 p Bmap θ
  refine ⟨L, eA, fun b x =>
    { hom := (eB.hom.as.app b).toNatTrans.app x
      inv := (eB.inv.as.app b).toNatTrans.app x
      hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x) eB.hom_inv_id
      inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x) eB.inv_hom_id },
    fun b {x y} u => (eB.hom.as.app b).toNatTrans.naturality u, fun b x i => ?_⟩
  have h := congrFun (congrArg (fun q => (q.as.app b).toNatTrans.app x) hθ) i
  change (eA.hom.as.app b).toNatTrans.app x ≫ ((c i).inv.as.app b).toNatTrans.app x =
    𝟙 _ ≫ ((L.app b).toFunctor.obj x).iso.hom i ≫ 𝟙 _ ≫
      (t.app b).toFunctor.map ((eB.hom.as.app b).toNatTrans.app x i) at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h

/-- Inductive step for the fibrewise comparison functor: adjoining one more categorical pullback
factor along `t_b` preserves being an equivalence of categories. -/
private theorem relativeCechFibreFunctor_step {G H : SchPseudofunctor.{u}} (t : H ⟶ G)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {k : ℕ} {D : Type (u + 1)} [Category.{u} D]
    (p : D ⥤ G.obj b) (π : Fin (k + 1) → (D ⥤ H.obj b))
    (c : ∀ j, π j ⋙ (t.app b).toFunctor ≅ p)
    (ih : (relativeCechFibreFunctor t b p π c).IsEquivalence) :
    let tb := (t.app b).toFunctor
    let D' := Limits.CategoricalPullback p tb
    let p' : D' ⥤ G.obj b := Limits.CategoricalPullback.π₁ p tb ⋙ p
    let cLast : Limits.CategoricalPullback.π₂ p tb ⋙ tb ≅ p' :=
      NatIso.ofComponents (fun z => z.iso.symm)
        (fun {z₁ z₂} u => by
          change tb.map u.snd ≫ z₂.iso.inv = z₁.iso.inv ≫ p.map u.fst
          refine (cancel_mono z₂.iso.hom).1 ?_
          rw [Category.assoc, z₂.iso.inv_hom_id, Category.comp_id, Category.assoc,
            u.w, ← Category.assoc, z₁.iso.inv_hom_id, Category.id_comp])
    let pair : Fin (k + 2) → Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p' :=
      Fin.lastCases (motive := fun _ => Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p')
        ⟨Limits.CategoricalPullback.π₂ p tb, cLast⟩
        (fun j => ⟨Limits.CategoricalPullback.π₁ p tb ⋙ π j,
          NatIso.ofComponents (fun z => (c j).app z.fst)
            (fun {z₁ z₂} u => (c j).hom.naturality u.fst)⟩)
    (relativeCechFibreFunctor t b p' (fun i => (pair i).1) (fun i => (pair i).2)).IsEquivalence := by
  intro tb D' p' cLast pair
  let Fk := relativeCechFibreFunctor t b p π c
  let Fk1 := relativeCechFibreFunctor t b p' (fun i => (pair i).1) (fun i => (pair i).2)
  let targetLast : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p' :=
    ⟨Limits.CategoricalPullback.π₂ p tb, cLast⟩
  let targetCast : Fin (k + 1) → Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p' :=
    fun j => ⟨Limits.CategoricalPullback.π₁ p tb ⋙ π j,
      NatIso.ofComponents (fun z => (c j).app z.fst)
        (fun {z₁ z₂} u => (c j).hom.naturality u.fst)⟩
  have hpair_last : pair (Fin.last (k + 1)) = targetLast := Fin.lastCases_last
  have hpair_cast : ∀ j : Fin (k + 1), pair j.castSucc = targetCast j :=
    fun j => Fin.lastCases_castSucc j
  have : Fk.IsEquivalence := ih
  have hFaith : Fk1.Faithful :=
    { map_injective := fun {z₁ z₂} {u₁ u₂} h => by
        apply Limits.CategoricalPullback.hom_ext
        · apply Fk.map_injective
          apply Limits.CategoricalPullback.hom_ext
          · exact congrArg (fun q => q.fst) h
          · funext j
            have hj := congrFun (congrArg (fun q => q.snd) h) j.castSucc
            change ((pair j.castSucc).1).map u₁ = ((pair j.castSucc).1).map u₂ at hj
            rw [hpair_cast j] at hj
            exact hj
        · have hl := congrFun (congrArg (fun q => q.snd) h) (Fin.last (k + 1))
          change ((pair (Fin.last (k + 1))).1).map u₁ = ((pair (Fin.last (k + 1))).1).map u₂ at hl
          rw [hpair_last] at hl
          exact hl }
  have hFull : Fk1.Full :=
    { map_surjective := fun {z₁ z₂} φ => by
        let transportHom : ∀ {q₁ q₂ : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p'},
            q₁ = q₂ → (q₁.1.obj z₁ ⟶ q₁.1.obj z₂) → (q₂.1.obj z₁ ⟶ q₂.1.obj z₂) :=
          fun h s => h ▸ s
        have hTransportW : ∀ {q₁ q₂ : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p'}
            (hq : q₁ = q₂) (s : q₁.1.obj z₁ ⟶ q₁.1.obj z₂),
            φ.fst ≫ q₁.2.inv.app z₂ = q₁.2.inv.app z₁ ≫ tb.map s →
            φ.fst ≫ q₂.2.inv.app z₂ = q₂.2.inv.app z₁ ≫ tb.map (transportHom hq s) := by
          rintro q₁ _ rfl s hw
          exact hw
        have hTransportMap : ∀ {q₁ q₂ : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p'}
            (hq : q₁ = q₂) (u : z₁ ⟶ z₂) (s : q₁.1.obj z₁ ⟶ q₁.1.obj z₂),
            q₂.1.map u = transportHom hq s → q₁.1.map u = s := by
          rintro q₁ _ rfl u s hm
          exact hm
        let φk : Fk.obj z₁.fst ⟶ Fk.obj z₂.fst :=
          { fst := φ.fst
            snd := fun j => transportHom (hpair_cast j) (φ.snd j.castSucc)
            w := funext fun j =>
              hTransportW (hpair_cast j) (φ.snd j.castSucc) (congrFun φ.w j.castSucc) }
        let u_fst : z₁.fst ⟶ z₂.fst := Fk.preimage φk
        have hu_fst : Fk.map u_fst = φk := Fk.map_preimage φk
        let u_snd : z₁.snd ⟶ z₂.snd := transportHom hpair_last (φ.snd (Fin.last (k + 1)))
        let u : z₁ ⟶ z₂ :=
          { fst := u_fst
            snd := u_snd
            w := by
              have hfst : p.map u_fst = φ.fst := congrArg (fun q => q.fst) hu_fst
              rw [hfst]
              exact hTransportW hpair_last (φ.snd (Fin.last (k + 1)))
                (congrFun φ.w (Fin.last (k + 1))) }
        refine ⟨u, ?_⟩
        apply Limits.CategoricalPullback.hom_ext
        · exact congrArg (fun q => q.fst) hu_fst
        · funext i
          refine Fin.lastCases ?_ ?_ i
          · exact hTransportMap hpair_last u (φ.snd (Fin.last (k + 1))) rfl
          · intro j
            exact hTransportMap (hpair_cast j) u (φ.snd j.castSucc)
              (congrFun (congrArg (fun q => q.snd) hu_fst) j) }
  have hEss : Fk1.EssSurj :=
    { mem_essImage := fun obj => by
        let obj_k : Limits.CategoricalPullback
            (((𝟙 G ≫ relativeCechPowerDiagonal (Fin (k + 1)) G).app b).toFunctor)
            ((relativeCechPowerHom (Fin (k + 1)) t).app b).toFunctor :=
          { fst := obj.fst
            snd := fun j => obj.snd j.castSucc
            iso :=
              { hom := fun j => obj.iso.hom j.castSucc
                inv := fun j => obj.iso.inv j.castSucc
                hom_inv_id := funext fun j => congrFun obj.iso.hom_inv_id j.castSucc
                inv_hom_id := funext fun j => congrFun obj.iso.inv_hom_id j.castSucc } }
        let w : D := Fk.objPreimage obj_k
        let δ : Fk.obj w ≅ obj_k := Fk.objObjPreimageIso obj_k
        have hδ_hi : δ.hom.fst ≫ δ.inv.fst = 𝟙 _ := congrArg (fun q => q.fst) δ.hom_inv_id
        have hδ_ih : δ.inv.fst ≫ δ.hom.fst = 𝟙 _ := congrArg (fun q => q.fst) δ.inv_hom_id
        have hobj_hi : obj.iso.hom (Fin.last (k + 1)) ≫ obj.iso.inv (Fin.last (k + 1)) = 𝟙 _ :=
          congrFun obj.iso.hom_inv_id (Fin.last (k + 1))
        have hobj_ih : obj.iso.inv (Fin.last (k + 1)) ≫ obj.iso.hom (Fin.last (k + 1)) = 𝟙 _ :=
          congrFun obj.iso.inv_hom_id (Fin.last (k + 1))
        let z : D' :=
          { fst := w
            snd := obj.snd (Fin.last (k + 1))
            iso :=
              { hom := δ.hom.fst ≫ obj.iso.hom (Fin.last (k + 1))
                inv := obj.iso.inv (Fin.last (k + 1)) ≫ δ.inv.fst
                hom_inv_id := by
                  erw [Category.assoc, ← Category.assoc (obj.iso.hom (Fin.last (k + 1))),
                    hobj_hi, Category.id_comp]
                  exact hδ_hi
                inv_hom_id := by
                  erw [Category.assoc, ← Category.assoc δ.inv.fst,
                    hδ_ih, Category.id_comp]
                  exact hobj_ih } }
        let transportIso : ∀ {q₁ q₂ : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p'} {X : H.obj b},
            q₁ = q₂ → (q₂.1.obj z ≅ X) → (q₁.1.obj z ≅ X) :=
          fun h e => h.symm ▸ e
        have hTransportIsoW : ∀ {q₁ q₂ : Σ q : D' ⥤ H.obj b, q ⋙ tb ≅ p'} {X : H.obj b}
            (hq : q₁ = q₂) (e : q₂.1.obj z ≅ X) (g : obj.fst ⟶ tb.obj X),
            δ.hom.fst ≫ g = q₂.2.inv.app z ≫ tb.map e.hom →
            δ.hom.fst ≫ g = q₁.2.inv.app z ≫ tb.map (transportIso hq e).hom := by
          rintro q₁ _ X rfl e g hw
          exact hw
        let sndIso : ∀ i : Fin (k + 2), (Fk1.obj z).snd i ≅ obj.snd i :=
          Fin.lastCases
            (motive := fun i => (Fk1.obj z).snd i ≅ obj.snd i)
            (transportIso hpair_last (Iso.refl (obj.snd (Fin.last (k + 1)))))
            (fun j => transportIso (hpair_cast j)
              { hom := δ.hom.snd j
                inv := δ.inv.snd j
                hom_inv_id := congrFun (congrArg (fun q => q.snd) δ.hom_inv_id) j
                inv_hom_id := congrFun (congrArg (fun q => q.snd) δ.inv_hom_id) j })
        refine ⟨z, ⟨Limits.CategoricalPullback.mkIso
          { hom := δ.hom.fst
            inv := δ.inv.fst
            hom_inv_id := hδ_hi
            inv_hom_id := hδ_ih }
          { hom := fun i => (sndIso i).hom
            inv := fun i => (sndIso i).inv
            hom_inv_id := funext fun i => (sndIso i).hom_inv_id
            inv_hom_id := funext fun i => (sndIso i).inv_hom_id }
          (by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · change δ.hom.fst ≫ obj.iso.hom (Fin.last (k + 1)) =
                (pair (Fin.last (k + 1))).2.inv.app z ≫ tb.map (sndIso (Fin.last (k + 1))).hom
              have hs : sndIso (Fin.last (k + 1)) =
                  transportIso hpair_last (Iso.refl (obj.snd (Fin.last (k + 1)))) :=
                Fin.lastCases_last
              rw [hs]
              refine hTransportIsoW hpair_last (Iso.refl (obj.snd (Fin.last (k + 1))))
                (obj.iso.hom (Fin.last (k + 1))) ?_
              change δ.hom.fst ≫ obj.iso.hom (Fin.last (k + 1)) =
                (δ.hom.fst ≫ obj.iso.hom (Fin.last (k + 1))) ≫ tb.map (𝟙 _)
              erw [tb.map_id, Category.comp_id]
            · intro j
              change δ.hom.fst ≫ obj.iso.hom j.castSucc =
                (pair j.castSucc).2.inv.app z ≫ tb.map (sndIso j.castSucc).hom
              let eJ : (targetCast j).1.obj z ≅ obj.snd j.castSucc :=
                { hom := δ.hom.snd j
                  inv := δ.inv.snd j
                  hom_inv_id := congrFun (congrArg (fun q => q.snd) δ.hom_inv_id) j
                  inv_hom_id := congrFun (congrArg (fun q => q.snd) δ.inv_hom_id) j }
              have hs : sndIso j.castSucc = transportIso (hpair_cast j) eJ :=
                Fin.lastCases_castSucc j
              rw [hs]
              exact hTransportIsoW (hpair_cast j) eJ (obj.iso.hom j.castSucc)
                (congrFun δ.hom.w j))⟩⟩ }
  exact ⟨hFaith, hFull, hEss⟩

/-- For each `k : ℕ` and scheme fibre `b`, the fibrewise comparison functor from the iterated
2-fibre product of a smooth atlas to the target relative Čech level is an equivalence. -/
private theorem relativeCechFibreFunctor_indexed {G : SchPseudofunctor.{u}} (U : Scheme.{u})
    (t : (schemeStack U).toSchPseudofunctor ⟶ G) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (m : ℕ) :
    let dm := indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1))) G
      (fun _ => U) (fun _ => t)
    let cOfData : ∀ i : Fin (m + 1),
        ((dm.2.2 i).1.app b).toFunctor ⋙ (t.app b).toFunctor ≅ (dm.2.1.app b).toFunctor :=
      fun i => NatIso.ofComponents
        (fun x =>
          { hom := ((dm.2.2 i).2.hom.as.app b).toNatTrans.app x
            inv := ((dm.2.2 i).2.inv.as.app b).toNatTrans.app x
            hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
              (dm.2.2 i).2.hom_inv_id
            inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
              (dm.2.2 i).2.inv_hom_id })
        (fun u => ((dm.2.2 i).2.hom.as.app b).toNatTrans.naturality u)
    (relativeCechFibreFunctor t b (dm.2.1.app b).toFunctor
      (fun i => ((dm.2.2 i).1.app b).toFunctor) cOfData).IsEquivalence := by
  let H := (schemeStack U).toSchPseudofunctor
  let tb : H.obj b ⥤ G.obj b := (t.app b).toFunctor
  have hFcat_congr : ∀ {k : ℕ} {D : Type (u + 1)} [Category.{u} D]
      {p : D ⥤ G.obj b} {π₁ π₂ : Fin (k + 1) → (D ⥤ H.obj b)}
      {c₁ : ∀ i, π₁ i ⋙ tb ≅ p} {c₂ : ∀ i, π₂ i ⋙ tb ≅ p},
      (∀ i, (⟨π₁ i, c₁ i⟩ : Σ q : D ⥤ H.obj b, q ⋙ tb ≅ p) = ⟨π₂ i, c₂ i⟩) →
      relativeCechFibreFunctor t b p π₁ c₁ = relativeCechFibreFunctor t b p π₂ c₂ := by
    intro k D _ p π₁ π₂ c₁ c₂ h
    have hπ : π₁ = π₂ := funext fun i => congrArg Sigma.fst (h i)
    subst hπ
    have hc : c₁ = c₂ := funext fun i => by simpa using h i
    subst hc
    rfl
  let rawData : ∀ k : ℕ, Σ Z : SchPseudofunctor.{u}, Σ p : Z ⟶ G,
      ∀ _ : Fin (k + 1), Σ π : Z ⟶ H, π ≫ t ≅ p :=
    fun k => Nat.rec
      (motive := fun k => ∀ (Q : Fin (k + 1) → Scheme.{u})
        (q : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ G),
        Σ Z : SchPseudofunctor.{u}, Σ p : Z ⟶ G,
          ∀ j, Σ π : Z ⟶ (schemeStack (Q j)).toSchPseudofunctor, π ≫ q j ≅ p)
      (fun Q q => ⟨(schemeStack (Q 0)).toSchPseudofunctor, q 0,
        fun j => Fin.cases ⟨𝟙 _, λ_ (q 0)⟩ (fun l => Fin.elim0 l) j⟩)
      (fun k previous Q q =>
        let prior := previous (fun j => Q j.castSucc) (fun j => q j.castSucc)
        let next := q (Fin.last (k + 1))
        let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} prior.2.1 next
        ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} prior.2.1 next, first ≫ prior.2.1,
          Fin.lastCases
            ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} prior.2.1 next,
              (twoFibreProductComm.{u, u + 1} prior.2.1 next).symm⟩
            (fun j => ⟨first ≫ (prior.2.2 j).1,
              (α_ first (prior.2.2 j).1 (q j.castSucc)) ≪≫
                Bicategory.whiskerLeftIso first (prior.2.2 j).2⟩)⟩)
      k (fun _ => U) (fun _ => t)
  let cOfRaw (k : ℕ) (i : Fin (k + 1)) :
      (((rawData k).2.2 i).1.app b).toFunctor ⋙ tb ≅ ((rawData k).2.1.app b).toFunctor :=
    NatIso.ofComponents
      (fun x =>
        { hom := (((rawData k).2.2 i).2.hom.as.app b).toNatTrans.app x
          inv := (((rawData k).2.2 i).2.inv.as.app b).toNatTrans.app x
          hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
            ((rawData k).2.2 i).2.hom_inv_id
          inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
            ((rawData k).2.2 i).2.inv_hom_id })
      (fun {x y} u => (((rawData k).2.2 i).2.hom.as.app b).toNatTrans.naturality u)
  have hRawEquiv : ∀ k : ℕ,
      (relativeCechFibreFunctor t b ((rawData k).2.1.app b).toFunctor
        (fun i => (((rawData k).2.2 i).1.app b).toFunctor) (cOfRaw k)).IsEquivalence := by
    intro k
    induction k with
    | zero =>
      have fin1_eq : ∀ i : Fin 1, i = 0 := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt)
      let c0 : ∀ _ : Fin 1, 𝟭 (H.obj b) ⋙ tb ≅ tb := fun _ => Functor.leftUnitor tb
      have hEq0 : relativeCechFibreFunctor t b ((rawData 0).2.1.app b).toFunctor
            (fun i => (((rawData 0).2.2 i).1.app b).toFunctor) (cOfRaw 0) =
          relativeCechFibreFunctor t b tb (fun _ => 𝟭 (H.obj b)) c0 := by
        refine hFcat_congr (fun i => ?_)
        obtain rfl : i = 0 := fin1_eq i
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply NatTrans.ext
        funext x
        rfl
      rw [hEq0]
      let F0 := relativeCechFibreFunctor t b tb (fun _ => 𝟭 (H.obj b)) c0
      have hFaith0 : F0.Faithful :=
        { map_injective := fun {x y} {u₁ u₂} h =>
            congrFun (congrArg (fun q => q.snd) h) 0 }
      have hFull0 : F0.Full :=
        { map_surjective := fun {x y} φ => by
            refine ⟨φ.snd 0, ?_⟩
            apply Limits.CategoricalPullback.hom_ext
            · have hw := congrFun φ.w 0
              change φ.fst ≫ 𝟙 (tb.obj y) = 𝟙 (tb.obj x) ≫ tb.map (φ.snd 0) at hw
              erw [Category.comp_id, Category.id_comp] at hw
              exact hw.symm
            · funext i
              obtain rfl : i = 0 := fin1_eq i
              rfl }
      have hEss0 : F0.EssSurj :=
        { mem_essImage := fun obj => by
            have hinv : obj.iso.inv 0 ≫ obj.iso.hom 0 = 𝟙 _ := congrFun obj.iso.inv_hom_id 0
            have hhom : obj.iso.hom 0 ≫ obj.iso.inv 0 = 𝟙 _ := congrFun obj.iso.hom_inv_id 0
            refine ⟨obj.snd 0, ⟨Limits.CategoricalPullback.mkIso
              { hom := obj.iso.inv 0
                inv := obj.iso.hom 0
                hom_inv_id := hinv
                inv_hom_id := hhom }
              { hom := fun i => eqToHom (congrArg obj.snd (fin1_eq i).symm)
                inv := fun i => eqToHom (congrArg obj.snd (fin1_eq i))
                hom_inv_id := funext fun i => by
                  obtain rfl : i = 0 := fin1_eq i
                  change 𝟙 (obj.snd 0) ≫ 𝟙 (obj.snd 0) = 𝟙 (obj.snd 0)
                  exact Category.id_comp (𝟙 (obj.snd 0))
                inv_hom_id := funext fun i => by
                  obtain rfl : i = 0 := fin1_eq i
                  change 𝟙 (obj.snd 0) ≫ 𝟙 (obj.snd 0) = 𝟙 (obj.snd 0)
                  exact Category.id_comp (𝟙 (obj.snd 0)) }
              (by
                funext i
                obtain rfl : i = 0 := fin1_eq i
                change obj.iso.inv 0 ≫ obj.iso.hom 0 = 𝟙 _ ≫ tb.map (𝟙 (obj.snd 0))
                rw [hinv, tb.map_id, Category.id_comp]
                rfl)⟩⟩ }
      exact ⟨hFaith0, hFull0, hEss0⟩
    | succ k ih =>
      have hStep := relativeCechFibreFunctor_step t b ((rawData k).2.1.app b).toFunctor
        (fun j => (((rawData k).2.2 j).1.app b).toFunctor) (cOfRaw k) ih
      let p' := Limits.CategoricalPullback.π₁ ((rawData k).2.1.app b).toFunctor tb ⋙
        ((rawData k).2.1.app b).toFunctor
      let pairS : Fin (k + 2) →
          Σ q : Limits.CategoricalPullback ((rawData k).2.1.app b).toFunctor tb ⥤ H.obj b,
            q ⋙ tb ≅ p' :=
        Fin.lastCases
          (motive := fun _ =>
            Σ q : Limits.CategoricalPullback ((rawData k).2.1.app b).toFunctor tb ⥤ H.obj b,
              q ⋙ tb ≅ p')
          ⟨Limits.CategoricalPullback.π₂ ((rawData k).2.1.app b).toFunctor tb,
            NatIso.ofComponents (fun z => z.iso.symm)
              (fun {z₁ z₂} u => by
                change tb.map u.snd ≫ z₂.iso.inv =
                  z₁.iso.inv ≫ ((rawData k).2.1.app b).toFunctor.map u.fst
                refine (cancel_mono z₂.iso.hom).1 ?_
                rw [Category.assoc, z₂.iso.inv_hom_id, Category.comp_id, Category.assoc,
                  u.w, ← Category.assoc, z₁.iso.inv_hom_id, Category.id_comp])⟩
          (fun j => ⟨Limits.CategoricalPullback.π₁ ((rawData k).2.1.app b).toFunctor tb ⋙
              (((rawData k).2.2 j).1.app b).toFunctor,
            NatIso.ofComponents (fun z => (cOfRaw k j).app z.fst)
              (fun {z₁ z₂} u => (cOfRaw k j).hom.naturality u.fst)⟩)
      have hRawLast : (rawData (k + 1)).2.2 (Fin.last (k + 1)) =
          ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (rawData k).2.1 t,
            (twoFibreProductComm.{u, u + 1} (rawData k).2.1 t).symm⟩ := by
        dsimp only [rawData]
        exact Fin.lastCases_last
      have hRawCast : ∀ j : Fin (k + 1), (rawData (k + 1)).2.2 j.castSucc =
          ⟨TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (rawData k).2.1 t ≫ ((rawData k).2.2 j).1,
            (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (rawData k).2.1 t) ((rawData k).2.2 j).1 t) ≪≫
              Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (rawData k).2.1 t)
                ((rawData k).2.2 j).2⟩ := by
        intro j
        dsimp only [rawData]
        exact Fin.lastCases_castSucc j
      have hEqS : relativeCechFibreFunctor t b ((rawData (k + 1)).2.1.app b).toFunctor
            (fun i => (((rawData (k + 1)).2.2 i).1.app b).toFunctor) (cOfRaw (k + 1)) =
          relativeCechFibreFunctor t b p' (fun i => (pairS i).1) (fun i => (pairS i).2) := by
        refine hFcat_congr (fun i => ?_)
        refine Fin.lastCases ?_ ?_ i
        · have hR : (⟨(((rawData (k + 1)).2.2 (Fin.last (k + 1))).1.app b).toFunctor,
              cOfRaw (k + 1) (Fin.last (k + 1))⟩ :
              Σ q : Limits.CategoricalPullback ((rawData k).2.1.app b).toFunctor tb ⥤ H.obj b,
                q ⋙ tb ≅ p') =
            ⟨Limits.CategoricalPullback.π₂ ((rawData k).2.1.app b).toFunctor tb,
              NatIso.ofComponents (fun z => z.iso.symm)
                (fun {z₁ z₂} u => by
                  change tb.map u.snd ≫ z₂.iso.inv =
                    z₁.iso.inv ≫ ((rawData k).2.1.app b).toFunctor.map u.fst
                  refine (cancel_mono z₂.iso.hom).1 ?_
                  rw [Category.assoc, z₂.iso.inv_hom_id, Category.comp_id, Category.assoc,
                    u.w, ← Category.assoc, z₁.iso.inv_hom_id, Category.id_comp])⟩ := by
            dsimp only [cOfRaw]
            rw [hRawLast]
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply NatTrans.ext
            funext z
            rfl
          exact hR.trans (by
            change _ = pairS (Fin.last (k + 1))
            dsimp only [pairS]
            rw [Fin.lastCases_last])
        · intro j
          have hR : (⟨(((rawData (k + 1)).2.2 j.castSucc).1.app b).toFunctor,
              cOfRaw (k + 1) j.castSucc⟩ :
              Σ q : Limits.CategoricalPullback ((rawData k).2.1.app b).toFunctor tb ⥤ H.obj b,
                q ⋙ tb ≅ p') =
            ⟨Limits.CategoricalPullback.π₁ ((rawData k).2.1.app b).toFunctor tb ⋙
                (((rawData k).2.2 j).1.app b).toFunctor,
              NatIso.ofComponents (fun z => (cOfRaw k j).app z.fst)
                (fun {z₁ z₂} u => (cOfRaw k j).hom.naturality u.fst)⟩ := by
            dsimp only [cOfRaw]
            rw [hRawCast j]
            refine Sigma.ext rfl (heq_of_eq ?_)
            apply Iso.ext
            apply NatTrans.ext
            funext z
            change 𝟙 _ ≫ (((rawData k).2.2 j).2.hom.as.app b).toNatTrans.app z.fst =
              (((rawData k).2.2 j).2.hom.as.app b).toNatTrans.app z.fst
            exact Category.id_comp _
          exact hR.trans (by
            change _ = pairS j.castSucc
            dsimp only [pairS]
            rw [Fin.lastCases_castSucc])
      rw [hEqS]
      exact hStep
  intro dm cOfData
  have hDmEq : relativeCechFibreFunctor t b (dm.2.1.app b).toFunctor
        (fun i => ((dm.2.2 i).1.app b).toFunctor) cOfData =
      relativeCechFibreFunctor t b ((rawData m).2.1.app b).toFunctor
        (fun i => (((rawData m).2.2 i).1.app b).toFunctor) (cOfRaw m) := by
    refine hFcat_congr (fun i => ?_)
    have hi : dm.2.2 i = (rawData m).2.2 i := by
      simp only [dm, indexedRelativeTwoFibreProductData, Equiv.piCongrLeft_refl]
      rfl
    dsimp only [cOfData, cOfRaw]
    rw [hi]
    rfl
  rw [hDmEq]
  exact hRawEquiv m

/-- The target Cech level is the finite 2-fibre product of the atlas over S. -/
@[blueprint "relative_cech_target_levels"]
theorem relativeCechTargetLevels {S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) :
    ∃ B : AlgSpace.{u}, Nonempty (Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B))) := by
  let m : ℕ := n.unop.len
  let I : Type := ((SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).obj n.unop)
  let eI : Fin (m + 1) ≃ I := Equiv.refl _
  obtain ⟨B, _q, e₂, _baseCompat, _H⟩ :=
    finiteProductAlgebraicSpaceRepresentation (I := I) m eI S hS
      (fun _ => a.U) (fun _ => a.map) (fun _ => a.isSmooth)
  have h1 : Nonempty (Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (indexedRelativeTwoFibreProductData m eI S.toSchPseudofunctor
        (fun _ => a.U) (fun _ => a.map)).1) := by
    let dm := indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1))) S.toSchPseudofunctor
      (fun _ => a.U) (fun _ => a.map)
    obtain ⟨L, eA, eB, heB_nat, he_coh⟩ :=
      relativeCechTargetLift a.map m dm.2.1 (fun i => (dm.2.2 i).1) (fun i => (dm.2.2 i).2)
    have hL_equiv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence := by
      intro b
      let cOfData : ∀ i : Fin (m + 1),
          ((dm.2.2 i).1.app b).toFunctor ⋙ (a.map.app b).toFunctor ≅ (dm.2.1.app b).toFunctor :=
        fun i => NatIso.ofComponents
          (fun x =>
            { hom := ((dm.2.2 i).2.hom.as.app b).toNatTrans.app x
              inv := ((dm.2.2 i).2.inv.as.app b).toNatTrans.app x
              hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
                (dm.2.2 i).2.hom_inv_id
              inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x)
                (dm.2.2 i).2.inv_hom_id })
          (fun u => ((dm.2.2 i).2.hom.as.app b).toNatTrans.naturality u)
      have isoL : (L.app b).toFunctor ≅
          relativeCechFibreFunctor a.map b (dm.2.1.app b).toFunctor
            (fun i => ((dm.2.2 i).1.app b).toFunctor) cOfData :=
        NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso
            { hom := (eA.hom.as.app b).toNatTrans.app x
              inv := (eA.inv.as.app b).toNatTrans.app x
              hom_inv_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x) eA.hom_inv_id
              inv_hom_id := congrArg (fun (q : _ ⟶ _) => (q.as.app b).toNatTrans.app x) eA.inv_hom_id }
            (eB b x)
            (funext fun i => he_coh b x i))
          (fun {x y} u => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (eA.hom.as.app b).toNatTrans.naturality u
            · exact heB_nat b u)
      exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ isoL.symm
        (relativeCechFibreFunctor_indexed a.U a.map b m)
    exact ⟨L.equivalenceOfIsEquivalence.symm⟩
  have h2 : Bicategory.Equivalence
      (ofAlgSpace B).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B)) := by
    let φ : (ofAlgSpace B).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B) :=
      { app := fun _ => 𝟙 _
        naturality := fun _ => Iso.refl _
        naturality_naturality := fun {a₀ b₀ f g} η => by
          obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
          rcases b₀ with ⟨⟨T⟩⟩
          ext x
          exact Subsingleton.elim _ _
        naturality_id := fun b₀ => by
          rcases b₀ with ⟨⟨T⟩⟩
          ext x
          exact Subsingleton.elim _ _
        naturality_comp := fun {a₀ b₀ c₀} _ _ => by
          rcases c₀ with ⟨⟨T⟩⟩
          ext x
          exact Subsingleton.elim _ _ }
    haveI : ∀ b, (φ.app b).toFunctor.IsEquivalence := fun _ => inferInstanceAs (𝟭 _).IsEquivalence
    exact φ.equivalenceOfIsEquivalence
  obtain ⟨e₁⟩ := h1
  exact ⟨B, ⟨e₁.trans (e₂.trans h2)⟩⟩

end HodgeAtoms.Stack
