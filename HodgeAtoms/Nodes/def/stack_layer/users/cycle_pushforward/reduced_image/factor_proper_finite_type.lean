module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An invertible modification between composites with the inclusion of a closed substack lifts to
an invertible modification between the original morphisms (since the inclusion is fibrewise fully
faithful). -/
theorem liftModification_closedSubstack {B : Scheme.{u}} (Y : StackOver B)
    (V : ClosedSubstack Y.X) {K : SchPseudofunctor.{u}}
    (F G : K ⟶ (V.toStackOver Y).X.toSchPseudofunctor)
    (η : F ≫ (V.inclusionOver Y).left ≅ G ≫ (V.inclusionOver Y).left) :
    ∃ η' : F ≅ G, η'.hom ▷ (V.inclusionOver Y).left = η.hom := by
  let iV : StackInGroupoids.Hom (V.toStackOver Y).X Y.X := (V.inclusionOver Y).left
  let PV : Y.X.toSchPseudofunctor.ObjectProperty := V.objects
  let _ : PV.IsClosedUnderMapObj := V.isClosedUnderMapObj
  let modAppIso : ∀ {A C : K ⟶ Y.X.toSchPseudofunctor} (e : A ≅ C)
      (b : LocallyDiscrete Scheme.{u}ᵒᵖ), A.app b ≅ C.app b := fun e b =>
    ⟨e.hom.as.app b, e.inv.as.app b,
      congrArg (fun m => m.as.app b) e.hom_inv_id,
      congrArg (fun m => m.as.app b) e.inv_hom_id⟩
  have hff : ∀ b, ((iV.app b).toFunctor).Full ∧ ((iV.app b).toFunctor).Faithful := fun b =>
    ⟨(ObjectProperty.fullyFaithfulι (PV.prop b)).full,
     (ObjectProperty.fullyFaithfulι (PV.prop b)).faithful⟩
  let appIso : ∀ b, F.app b ≅ G.app b := fun b =>
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun k =>
        letI := (hff b).1
        letI := (hff b).2
        Functor.preimageIso (iV.app b).toFunctor
          ((Cat.Hom.toNatIso (modAppIso η b)).app k))
      (by
        intro k₁ k₂ f
        let _ := (hff b).1
        let _ := (hff b).2
        apply (iV.app b).toFunctor.map_injective
        erw [(iV.app b).toFunctor.map_comp, (iV.app b).toFunctor.map_comp,
          Functor.preimageIso_hom, Functor.preimageIso_hom,
          Functor.map_preimage, Functor.map_preimage]
        exact (Cat.Hom.toNatIso (modAppIso η b)).hom.naturality f))
  refine ⟨Pseudofunctor.StrongTrans.isoMk appIso (by
    intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext k
    let _ := (hff b).1
    let _ := (hff b).2
    let _ := (hff a).1
    let _ := (hff a).2
    apply (iV.app b).toFunctor.map_injective
    have hnat := congrArg (fun t => t.toNatTrans.app k) (η.hom.as.naturality f)
    erw [(iV.app b).toFunctor.map_comp, (iV.app b).toFunctor.map_comp]
    have hL : (iV.app b).toFunctor.map
        ((appIso b).hom.toNatTrans.app ((K.map f).toFunctor.obj k)) =
        (η.hom.as.app b).toNatTrans.app ((K.map f).toFunctor.obj k) :=
      Functor.map_preimage (iV.app b).toFunctor _
    have hR : (iV.app b).toFunctor.map
        ((((V.toStackOver Y).X.toSchPseudofunctor.map f).toFunctor.map
          ((appIso a).hom.toNatTrans.app k))) =
        (Y.X.toSchPseudofunctor.map f).toFunctor.map
          ((η.hom.as.app a).toNatTrans.app k) :=
      congrArg (Y.X.toSchPseudofunctor.map f).toFunctor.map
        (Functor.map_preimage (iV.app a).toFunctor _)
    change (iV.app b).toFunctor.map
          ((appIso b).hom.toNatTrans.app ((K.map f).toFunctor.obj k)) ≫
        (iV.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) =
      (iV.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) ≫
        (iV.app b).toFunctor.map
          (((V.toStackOver Y).X.toSchPseudofunctor.map f).toFunctor.map
            ((appIso a).hom.toNatTrans.app k))
    rw [hL, hR]
    have hGnat : ((G ≫ iV).naturality f).hom.toNatTrans.app k =
        (iV.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) := by
      change ((Pseudofunctor.StrongTrans.vcomp G iV).naturality f).hom.toNatTrans.app k = _
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      change 𝟙 _ ≫ (iV.app b).toFunctor.map ((G.naturality f).hom.toNatTrans.app k) ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hFnat : ((F ≫ iV).naturality f).hom.toNatTrans.app k =
        (iV.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) := by
      change ((Pseudofunctor.StrongTrans.vcomp F iV).naturality f).hom.toNatTrans.app k = _
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      change 𝟙 _ ≫ (iV.app b).toFunctor.map ((F.naturality f).hom.toNatTrans.app k) ≫
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    change (η.hom.as.app b).toNatTrans.app ((K.map f).toFunctor.obj k) ≫
        ((G ≫ iV).naturality f).hom.toNatTrans.app k =
      ((F ≫ iV).naturality f).hom.toNatTrans.app k ≫
        (Y.X.toSchPseudofunctor.map f).toFunctor.map ((η.hom.as.app a).toNatTrans.app k) at hnat
    rw [hGnat, hFnat] at hnat
    exact hnat), ?_⟩
  ext b k
  let _ := (hff b).1
  let _ := (hff b).2
  exact Functor.map_preimage (iV.app b).toFunctor _

set_option backward.isDefEq.respectTransparency false in
/-- Given a 2-commutative square of stacks `m ≫ j ≅ c ≫ a` where `c : C ⟶ U` is a scheme morphism,
and a test morphism `s : h_S ⟶ G₁`, the induced functor on categorical pullback fibres over `b`. -/
def pullbackCommFunctor {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) :
    Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
      Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor ((s ≫ j).app ⟨b⟩).toFunctor :=
  let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
  let eApp : (m ≫ j).app ⟨b⟩ ≅ (cStrong ≫ a).app ⟨b⟩ :=
    ⟨e.hom.as.app ⟨b⟩, e.inv.as.app ⟨b⟩,
      congrArg (fun k => k.as.app ⟨b⟩) e.hom_inv_id,
      congrArg (fun k => k.as.app ⟨b⟩) e.inv_hom_id⟩
  { obj := fun x =>
      { fst := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        snd := x.snd
        iso := ((Cat.Hom.toNatIso eApp).app x.fst).symm ≪≫
          (j.app ⟨b⟩).toFunctor.mapIso x.iso }
    map := fun {x y} φ =>
      { fst := (cStrong.app ⟨b⟩).toFunctor.map φ.fst
        snd := φ.snd
        w := by
          have hnat := (Cat.Hom.toNatIso eApp).inv.naturality φ.fst
          have hw := congrArg (j.app ⟨b⟩).toFunctor.map φ.w
          dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Category.assoc]
          erw [hnat]
          rw [Category.assoc, Category.assoc]
          erw [← (j.app ⟨b⟩).toFunctor.map_comp, hw, (j.app ⟨b⟩).toFunctor.map_comp]
          rfl }
    map_id := fun x => by
      apply Limits.CategoricalPullback.hom_ext
      · let x' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        exact Subsingleton.elim (α := x'.down ⟶ x'.down) _ _
      · rfl
    map_comp := fun {x y z} φ ψ => by
      apply Limits.CategoricalPullback.hom_ext
      · let x' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        let z' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj z.fst
        exact Subsingleton.elim (α := x'.down ⟶ z'.down) _ _
      · rfl }

set_option backward.isDefEq.respectTransparency false in
/-- If a 2-commutative square `m ≫ j ≅ c ≫ a` induces fibrewise equivalences on categorical
pullbacks along every `s : h_S ⟶ G₁`, then any representability property `P` of `a` transfers to
`m`. -/
theorem isRepresentableWith_of_pullbackCommFunctor_equiv {C U : Scheme.{u}}
    {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (hEquiv : ∀ (S : Scheme.{u}) (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ), (pullbackCommFunctor c m a j e s b).IsEquivalence)
    {P : BaseHomProperty.{u}} (ha : IsRepresentableWith P a) :
    IsRepresentableWith P m := by
  have thinDiscrete : ∀ (Q : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj b) (k l : x ⟶ y), k = l := by
    intro Q b x y k l
    let x' : ULift.{u + 1} (Discrete (Q.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (Q.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
  refine ⟨(schemeStack C).isGroupoid, G₁.isGroupoid, fun S s => ?_⟩
  let js : (schemeStack S).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor := s ≫ j
  obtain ⟨R, hPR⟩ := ha.2.2 S js
  let J (b : Scheme.{u}ᵒᵖ) := pullbackCommFunctor c m a j e s b
  have hnatJ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack C).toSchPseudofunctor)
        (H := G₁.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) m s u ⋙
        J b' ≅
      J b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack U).toSchPseudofunctor)
        (H := G₂.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) a js u := by
    intro b b' u
    refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (cStrong.naturality u.toLoc)).app x.fst)
      (Iso.refl _)
      (by
        have hmap_iso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
            (z : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := G) (G := H) f g u).obj z).iso.hom =
              (f.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
                (G.map u.toLoc).toFunctor.map z.iso.hom ≫
                  (g.naturality u.toLoc).inv.toNatTrans.app z.snd := by
          intro F G H f g z
          rfl
        have he_nat := congrArg (fun t => t.toNatTrans.app x.fst)
          (e.inv.as.naturality u.toLoc)
        have hj_nat := (Cat.Hom.toNatIso (j.naturality u.toLoc)).hom.naturality x.iso.hom
        have hjs_inv : (js.naturality u.toLoc).inv.toNatTrans.app x.snd =
            (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
              (j.app ⟨b'⟩).toFunctor.map ((s.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
          change ((s ≫ j).naturality u.toLoc).inv.toNatTrans.app x.snd = _
          simp [Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        have hjj : (j.naturality u.toLoc).hom.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
            (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (j.naturality u.toLoc) _
        dsimp only [Functor.comp_obj, J, pullbackCommFunctor, Iso.refl_hom, Iso.trans_hom,
          Iso.symm_hom, Functor.mapIso_hom]
        erw [(js.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
          hmap_iso a js ((J b).obj x), hmap_iso m s x]
        dsimp only [J, pullbackCommFunctor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
        erw [(G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp,
          (j.app ⟨b'⟩).toFunctor.map_comp, (j.app ⟨b'⟩).toFunctor.map_comp]
        have he_nat' :
            (a.app ⟨b'⟩).toFunctor.map ((cStrong.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
              (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((e.inv.as.app ⟨b⟩).toNatTrans.app x.fst) =
            (e.inv.as.app ⟨b'⟩).toNatTrans.app
                (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
              (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (j.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj x.fst) := by
          have h := he_nat.symm
          simpa [cStrong, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax, Category.assoc] using h
        calc
          (a.app ⟨b'⟩).toFunctor.map ((cStrong.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (a.naturality u.toLoc).hom.toNatTrans.app ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
              ((G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((e.inv.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
                (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((j.app ⟨b⟩).toFunctor.map x.iso.hom)) ≫
              (js.naturality u.toLoc).inv.toNatTrans.app x.snd
            = ((e.inv.as.app ⟨b'⟩).toNatTrans.app
                  (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
                (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (j.naturality u.toLoc).hom.toNatTrans.app ((m.app ⟨b⟩).toFunctor.obj x.fst)) ≫
              (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((j.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
              (js.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                have h := congrArg
                  (fun k => k ≫
                    (G₂.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      ((j.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
                    (js.naturality u.toLoc).inv.toNatTrans.app x.snd) he_nat'
                simpa only [Category.assoc] using h
          _ = (e.inv.as.app ⟨b'⟩).toNatTrans.app
                  (((schemeStack C).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst) ≫
                (j.app ⟨b'⟩).toFunctor.map ((m.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (j.app ⟨b'⟩).toFunctor.map
                  ((G₁.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                ((j.naturality u.toLoc).hom.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd) ≫
                  (j.naturality u.toLoc).inv.toNatTrans.app ((s.app ⟨b⟩).toFunctor.obj x.snd)) ≫
                (j.app ⟨b'⟩).toFunctor.map ((s.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
                  simp only [Category.assoc]
                  rw [← Category.assoc ((j.naturality u.toLoc).hom.toNatTrans.app _)]
                  erw [← hj_nat]
                  rw [Category.assoc, hjs_inv]
                  erw [← Category.assoc ((j.naturality u.toLoc).hom.toNatTrans.app _)]
                  rfl
          _ = _ := by
                  erw [hjj, Category.id_comp]
                  rfl))
      (fun {x y} φ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact thinDiscrete (yoneda.obj U) ⟨b'⟩ _ _ _ _
        · exact thinDiscrete (yoneda.obj S) ⟨b'⟩ _ _ _ _)
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ≌
        Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (js.app ⟨b⟩).toFunctor := fun b =>
    letI := hEquiv S s b
    (J b).asEquivalence
  let natInv : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack U).toSchPseudofunctor)
        (H := G₂.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) a js u ⋙
        (E b').inverse ≅
      (E b).inverse ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := (schemeStack C).toSchPseudofunctor)
        (H := G₁.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor) m s u :=
    fun {b b'} u =>
      (Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (E b).counitIso.symm _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (E b).inverse
          ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (hnatJ u).symm (E b').inverse ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (E b').unitIso.symm ≪≫
            Functor.rightUnitor _)
  let R' : SpaceRep m s :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).inverse
      isEquivalence := fun b => by
        have : (R.equiv b).IsEquivalence := R.isEquivalence b
        have : ((E b).inverse).IsEquivalence := (E b).isEquivalence_inverse
        infer_instance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (natInv u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    exact hom_eq (yoneda.obj S)
      (((E b).counitIso.hom.app ((R.equiv b).obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩))).snd)
  exact ⟨R', htoBase ▸ hPR⟩

/-- Step of `isProperMorphismDMStacks_of_closedSubstacks`: local finite type of `factor : W ⟶ V`,
from the same for `p : X ⟶ Y` and the closed immersion `W ⟶ X` (a smooth atlas of the factored
fibre product is locally of finite type over `T` by comparison with one of the `p`-fibre
product). -/
@[blueprint "reduced_image.factor_proper_finite_type"]
theorem isProperMorphismDMStacks_of_closedSubstacks_lft {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (W : ClosedSubstack X.X) (V : ClosedSubstack Y.X)
    (hW : IsDeligneMumford (W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.toStackOver X))
    (hV : IsDeligneMumford (V.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.toStackOver Y))
    (factor : StackOver.Hom (W.toStackOver X) (V.toStackOver Y))
    (e : Nonempty (((show W.toStack.toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.inclusionOver Y).left)) ≅
        (show W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))) :
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (V.toStackOver Y).X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} factor.left t)),
        LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))))) := by
  classical
  intro T t A
  obtain ⟨eMod⟩ := e
  -- Step 1: `schemeStack T` is an algebraic stack.
  have hTalg : IsAlgebraicStack (schemeStack T) := by
    let idT : yoneda.obj T ⟶ yoneda.obj T := 𝟙 (yoneda.obj T)
    have hdm := (algebraic_space_agreement_dm (Over.mk (𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)))
      ⟨⟨T, idT, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso idT⟩, by
        change LocallyOfFiniteType (yoneda.preimage (idT ≫ 𝟙 (yoneda.obj T)))
        rw [Category.comp_id]
        change LocallyOfFiniteType (yoneda.preimage (𝟙 (yoneda.obj T)))
        rw [← yoneda.map_id, yoneda.preimage_map]
        infer_instance⟩).1
    exact hdm.isAlgebraicStack
  -- Step 2: `X ×_Y h_T` is an algebraic stack, so it has a smooth atlas `AX`.
  let iW : StackInGroupoids.Hom (W.toStackOver X).X X.X := (W.inclusionOver X).left
  let iV : StackInGroupoids.Hom (V.toStackOver Y).X Y.X := (V.inclusionOver Y).left
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X := t.vcomp iV
  have hXYT : IsAlgebraicStack (twoFibreProductStack p.left tY) :=
    twoFibreProduct_isAlgebraicStack p.left tY hX.2.2.1 hY.2.2.1 hTalg
  obtain ⟨AX⟩ := hXYT.nonempty_smoothAtlas
  -- Step 3: From `hp`, the composite `fX : AX.U ⟶ T` is locally of finite type.
  let fX : AX.U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj AX.U)
    (Y := yoneda.obj T) (AX.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)))
  have hfX : LocallyOfFiniteType fX := hp.2.1 T tY AX
  -- Step 4: Pull back the closed immersion `iW : W ⟶ X` along `AX.U ⟶ X ×_Y h_T ⟶ X`
  -- to obtain a scheme `C` with a closed immersion `c : C ⟶ AX.U` representing `W ×_X h_{AX.U}`.
  let uX : StackInGroupoids.Hom (schemeStack AX.U) X.X :=
    AX.map.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY)
  have hWclosed : HodgeAtoms.Stack.IsClosedImmersion iW :=
    W.isClosedImmersion
  obtain ⟨RW, hRW⟩ := hWclosed.2.2 AX.U uX
  have hCdata : ∃ (C : Scheme.{u}) (c : C ⟶ AX.U) (eC : yoneda.obj C ≅ RW.space),
      AlgebraicGeometry.IsClosedImmersion c ∧ eC.hom ≫ RW.toBase = yoneda.map c := by
    let hr := hRW.rep
    let C : Scheme.{u} := hr.pullback (𝟙 (yoneda.obj AX.U))
    let c : C ⟶ AX.U := hr.snd (𝟙 (yoneda.obj AX.U))
    have hc : AlgebraicGeometry.IsClosedImmersion c := hRW.property_snd (𝟙 (yoneda.obj AX.U))
    have hpb : IsPullback (hr.fst (𝟙 (yoneda.obj AX.U))) (yoneda.map c) RW.toBase
        (𝟙 (yoneda.obj AX.U)) := hr.isPullback (𝟙 (yoneda.obj AX.U))
    let eC : yoneda.obj C ≅ RW.space :=
      hpb.isoPullback ≪≫ asIso (Limits.pullback.fst RW.toBase (𝟙 (yoneda.obj AX.U)))
    refine ⟨C, c, eC, hc, ?_⟩
    have hfst : eC.hom = hr.fst (𝟙 (yoneda.obj AX.U)) := by
      simp [eC]
    rw [hfst]
    simpa [Category.comp_id] using hpb.w
  obtain ⟨C, c, eC, hcClosed, heC⟩ := hCdata
  have hcfX : LocallyOfFiniteType (c ≫ fX) := by
    have : AlgebraicGeometry.IsClosedImmersion c := hcClosed
    have : LocallyOfFiniteType fX := hfX
    infer_instance
  -- Step 5: Construct a smooth atlas `AC` of `W ×_V h_T` with scheme `C` and structure map `c ≫ fX`.
  set_option backward.isDefEq.respectTransparency false in
  have hAC : ∃ AC : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} factor.left t),
      ∃ (_hU : AC.U = C),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj AC.U)
        (Y := yoneda.obj T) (AC.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t)))) := by
    let modAppIso : ∀ {F G : SchPseudofunctor.{u}} {A B : F ⟶ G} (e : A ≅ B)
        (b : LocallyDiscrete Scheme.{u}ᵒᵖ), A.app b ≅ B.app b := fun e b =>
      ⟨e.hom.as.app b, e.inv.as.app b,
        congrArg (fun m => m.as.app b) e.hom_inv_id,
        congrArg (fun m => m.as.app b) e.inv_hom_id⟩
    -- 5.1: Assemble `rC : schemeStack C ⟶ TauCeti.Stack.twoFiberProduct iW uX` and `eSnd : rC ≫ pr₂ ≅ cStrong`.
    have thinDiscrete : ∀ (P : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj b) (k l : x ⟶ y), k = l := by
      intro P b x y k l
      let x' : ULift.{u + 1} (Discrete (P.obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete (P.obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have thinRW : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} iW uX).obj b) (k l : x ⟶ y), k = l := by
      intro b x y k l
      let _ := RW.isEquivalence b.as
      exact (RW.equiv b.as).asEquivalence.inverse.map_injective (thinDiscrete RW.space b _ _ _ _)
    let eCStrong : (schemeStack C).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RW.space :=
      HodgeAtoms.Stack.ofPresheafHom eC.hom
    let vRW : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RW.space ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} iW uX := {
      app b := (RW.equiv b.as).toCatHom
      naturality u := Cat.Hom.isoMk (RW.naturality u.as)
      naturality_naturality _ := by ext x; exact thinRW _ _ _ _ _
      naturality_id _ := by ext x; exact thinRW _ _ _ _ _
      naturality_comp _ _ := by ext x; exact thinRW _ _ _ _ _ }
    let rC : (schemeStack C).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} iW uX := eCStrong ≫ vRW
    let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack AX.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
    have hSndObj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (schemeStack C).toSchPseudofunctor.obj b),
        ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX).app b).toFunctor.obj x =
          (cStrong.app b).toFunctor.obj x := by
      intro b x
      have hx : pt (yoneda.obj AX.U)
          (((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX).app b).toFunctor.obj x) =
          pt (yoneda.obj AX.U) ((cStrong.app b).toFunctor.obj x) := by
        have h1 := congrArg (fun (φ : yoneda.obj C ⟶ yoneda.obj AX.U) => φ.app b.as x.down.as) heC
        exact h1
      cases y1 : ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX).app b).toFunctor.obj x with
      | up d1 =>
        cases d1 with
        | mk f1 =>
          cases y2 : (cStrong.app b).toFunctor.obj x with
          | up d2 =>
            cases d2 with
            | mk f2 =>
              rw [y1, y2] at hx
              change f1 = f2 at hx
              subst hx
              rfl
    let eSnd : rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX ≅ cStrong :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (hSndObj b x))
          (by intros; exact thinDiscrete (yoneda.obj AX.U) b _ _ _ _)))
        (by intros; ext x; exact thinDiscrete (yoneda.obj AX.U) _ _ _ _ _)
    -- 5.2: Lifting invertible modifications along `iV : V.toStack ⟶ Y.X` (full sub-pseudofunctor).
    let PV : Y.X.toSchPseudofunctor.ObjectProperty := V.objects
    let _ : PV.IsClosedUnderMapObj := V.isClosedUnderMapObj
    have liftModV : ∀ {K : SchPseudofunctor.{u}}
        (F G : K ⟶ (V.toStackOver Y).X.toSchPseudofunctor)
        (η : F ≫ iV ≅ G ≫ iV),
        ∃ η' : F ≅ G, η'.hom ▷ iV = η.hom :=
      fun F G η => liftModification_closedSubstack Y V F G η
    -- 5.3: Construct `mC`, `j`, and `eJM : mC ≫ j ≅ cStrong ≫ AX.map`.
    let A_mC : (schemeStack C).toSchPseudofunctor ⟶ (W.toStackOver X).X.toSchPseudofunctor :=
      rC ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} iW uX
    let B_mC : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
      cStrong ≫ AX.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY
    let θ_Y : (A_mC ≫ factor.left) ≫ iV ≅ (B_mC ≫ t) ≫ iV :=
      (α_ A_mC factor.left iV) ≪≫
        Bicategory.whiskerLeftIso A_mC eMod ≪≫
        (α_ A_mC iW p.left).symm ≪≫
        Bicategory.whiskerRightIso
          ((α_ rC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} iW uX) iW) ≪≫
            Bicategory.whiskerLeftIso rC (twoFibreProductComm.{u, u + 1} iW uX) ≪≫
            (α_ rC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX) uX).symm ≪≫
            Bicategory.whiskerRightIso eSnd uX ≪≫
            (α_ cStrong AX.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY)).symm)
          p.left ≪≫
        (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY) p.left) ≪≫
        Bicategory.whiskerLeftIso (cStrong ≫ AX.map) (twoFibreProductComm.{u, u + 1} p.left tY) ≪≫
        (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) tY).symm ≪≫
        Bicategory.whiskerRightIso (α_ cStrong AX.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)) tY ≪≫
        (α_ B_mC t iV).symm
    obtain ⟨θ_mC, hθ_mC⟩ := liftModV (A_mC ≫ factor.left) (B_mC ≫ t) θ_Y
    obtain ⟨mC, eA_mC, eB_mC, hcoh_mC⟩ :=
      (twoFibreProduct_universal.{u, u + 1} factor.left t (schemeStack C).toSchPseudofunctor).1
        A_mC B_mC θ_mC
    let θ_j : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t ≫ iW) ≫ p.left ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t ≫ tY :=
      (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t) iW p.left) ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t) eMod.symm ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t) factor.left iV).symm ≪≫
        Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} factor.left t) iV ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t) t iV)
    obtain ⟨j, eA_j, eB_j, hcoh_j⟩ :=
      (twoFibreProduct_universal.{u, u + 1} p.left tY (TauCeti.Stack.twoFiberProduct.{u + 1, u} factor.left t)).1
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t ≫ iW)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t) θ_j
    have hmC_snd : yoneda.preimage (homOfStrongTrans (X := yoneda.obj C) (Y := yoneda.obj T)
        (mC.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))) = c ≫ fX := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Functor.map_comp]
      ext S g
      have h1 := hom_eq (yoneda.obj T)
        (((eB_mC.hom.as.app ⟨S⟩).toNatTrans.app (show ULift.{u + 1} (Discrete (S.unop ⟶ C)) from ⟨⟨g⟩⟩)))
      have h2 : (homOfStrongTrans (X := yoneda.obj C) (Y := yoneda.obj T) B_mC).app S g =
          (yoneda.map c ≫ yoneda.map fX).app S g := by
        have hfx : homOfStrongTrans (X := yoneda.obj AX.U) (Y := yoneda.obj T)
            (AX.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)) = yoneda.map fX :=
          (yoneda.map_preimage _).symm
        have hfx' := congrArg (fun (φ : yoneda.obj AX.U ⟶ yoneda.obj T) => φ.app S (g ≫ c)) hfx
        exact hfx'
      exact h1.trans h2
    -- 5.4: Construct `eJM : mC ≫ j ≅ cStrong ≫ AX.map` and transfer `IsRepresentableWith` from `AX.map` to `mC`.
    let μA : (mC ≫ j) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY ≅
        (cStrong ≫ AX.map) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY :=
      (α_ mC j (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY)) ≪≫
        Bicategory.whiskerLeftIso mC eA_j ≪≫
        (α_ mC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t) iW).symm ≪≫
        Bicategory.whiskerRightIso eA_mC iW ≪≫
        (α_ rC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} iW uX) iW) ≪≫
        Bicategory.whiskerLeftIso rC (twoFibreProductComm.{u, u + 1} iW uX) ≪≫
        (α_ rC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX) uX).symm ≪≫
        Bicategory.whiskerRightIso eSnd uX ≪≫
        (α_ cStrong AX.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY)).symm
    let μB : (mC ≫ j) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY ≅
        (cStrong ≫ AX.map) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY :=
      (α_ mC j (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)) ≪≫
        Bicategory.whiskerLeftIso mC eB_j ≪≫
        eB_mC ≪≫
        (α_ cStrong AX.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY)).symm
    have hcoh_JM :
        μA.hom ▷ p.left ≫
          (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY) p.left).hom ≫
          (cStrong ≫ AX.map) ◁ (twoFibreProductComm.{u, u + 1} p.left tY).hom ≫
          (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) tY).inv =
        (α_ (mC ≫ j) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY) p.left).hom ≫
          (mC ≫ j) ◁ (twoFibreProductComm.{u, u + 1} p.left tY).hom ≫
          (α_ (mC ≫ j) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) tY).inv ≫
          μB.hom ▷ tY := by
      ext b x
      let y := (mC.app b).toFunctor.obj x
      have hj_x := congrArg (fun m => (m.as.app b).toNatTrans.app y) hcoh_j
      have hmC_iV : (eA_mC.hom ▷ factor.left) ▷ iV ≫ θ_Y.hom =
          ((α_ mC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} factor.left t) factor.left).hom ≫
            mC ◁ (twoFibreProductComm.{u, u + 1} factor.left t).hom ≫
            (α_ mC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t) t).inv ≫
            eB_mC.hom ▷ t) ▷ iV := by
        rw [← hθ_mC, ← Bicategory.comp_whiskerRight, hcoh_mC]
      have hmC_x := congrArg (fun m => (m.as.app b).toNatTrans.app x) hmC_iV
      have heMod_nat :
          (iV.app b).toFunctor.map ((factor.left.app b).toFunctor.map
              ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
            (eMod.hom.as.app b).toNatTrans.app ((A_mC.app b).toFunctor.obj x) =
          (eMod.hom.as.app b).toNatTrans.app y.fst ≫
            (p.left.app b).toFunctor.map ((iW.app b).toFunctor.map
              ((eA_mC.hom.as.app b).toNatTrans.app x)) :=
        (eMod.hom.as.app b).toNatTrans.naturality ((eA_mC.hom.as.app b).toNatTrans.app x)
      have heMod_inv_hom :
          (eMod.inv.as.app b).toNatTrans.app y.fst ≫
            (eMod.hom.as.app b).toNatTrans.app y.fst = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app (modAppIso eMod b) y.fst
      have hj_eq :
          (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            (eMod.inv.as.app b).toNatTrans.app y.fst ≫
            (iV.app b).toFunctor.map y.iso.hom =
          ((j.app b).toFunctor.obj y).iso.hom ≫
            (tY.app b).toFunctor.map ((eB_j.hom.as.app b).toNatTrans.app y) := by
        simp [θ_j, twoFibreProductComm] at hj_x
        erw [Category.id_comp] at hj_x
        exact hj_x
      have hmC_eq :
          (iV.app b).toFunctor.map ((factor.left.app b).toFunctor.map
              ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
            (eMod.hom.as.app b).toNatTrans.app ((A_mC.app b).toFunctor.obj x) ≫
            (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
            (p.left.app b).toFunctor.map ((uX.app b).toFunctor.map
              ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
            ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom =
          (iV.app b).toFunctor.map y.iso.hom ≫
            (tY.app b).toFunctor.map ((eB_mC.hom.as.app b).toNatTrans.app x) := by
        simp [θ_Y, twoFibreProductComm, Category.assoc] at hmC_x
        repeat (first | erw [Category.id_comp] at hmC_x | erw [Category.comp_id] at hmC_x)
        exact hmC_x
      simp [μA, μB, twoFibreProductComm, Category.assoc]
      erw [(p.left.app b).toFunctor.map_id, (tY.app b).toFunctor.map_id,
        Category.id_comp, Category.id_comp, Category.comp_id]
      change (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
          (p.left.app b).toFunctor.map
            ((iW.app b).toFunctor.map ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
          (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
          (p.left.app b).toFunctor.map
            ((uX.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
          ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom =
        ((j.app b).toFunctor.obj y).iso.hom ≫
          (tY.app b).toFunctor.map ((eB_j.hom.as.app b).toNatTrans.app y) ≫
          (tY.app b).toFunctor.map ((eB_mC.hom.as.app b).toNatTrans.app x)
      calc
        (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            (p.left.app b).toFunctor.map
              ((iW.app b).toFunctor.map ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
            (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
            (p.left.app b).toFunctor.map
              ((uX.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
            ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom
          = (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            ((eMod.inv.as.app b).toNatTrans.app y.fst ≫
              (eMod.hom.as.app b).toNatTrans.app y.fst) ≫
            (p.left.app b).toFunctor.map
              ((iW.app b).toFunctor.map ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
            (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
            (p.left.app b).toFunctor.map
              ((uX.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
            ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom := by
              rw [heMod_inv_hom]
              erw [Category.id_comp]
        _ = (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            (eMod.inv.as.app b).toNatTrans.app y.fst ≫
            ((eMod.hom.as.app b).toNatTrans.app y.fst ≫
              (p.left.app b).toFunctor.map
                ((iW.app b).toFunctor.map ((eA_mC.hom.as.app b).toNatTrans.app x))) ≫
            (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
            (p.left.app b).toFunctor.map
              ((uX.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
            ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom := by
              simp only [Category.assoc]
        _ = (p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            (eMod.inv.as.app b).toNatTrans.app y.fst ≫
            ((iV.app b).toFunctor.map
                ((factor.left.app b).toFunctor.map ((eA_mC.hom.as.app b).toNatTrans.app x)) ≫
              (eMod.hom.as.app b).toNatTrans.app ((A_mC.app b).toFunctor.obj x) ≫
              (p.left.app b).toFunctor.map (((rC.app b).toFunctor.obj x).iso.hom) ≫
              (p.left.app b).toFunctor.map
                ((uX.app b).toFunctor.map ((eSnd.hom.as.app b).toNatTrans.app x)) ≫
              ((AX.map.app b).toFunctor.obj ((cStrong.app b).toFunctor.obj x)).iso.hom) := by
              rw [← heMod_nat]
              simp only [Category.assoc]
        _ = ((p.left.app b).toFunctor.map ((eA_j.hom.as.app b).toNatTrans.app y) ≫
            (eMod.inv.as.app b).toNatTrans.app y.fst ≫
            (iV.app b).toFunctor.map y.iso.hom) ≫
            (tY.app b).toFunctor.map ((eB_mC.hom.as.app b).toNatTrans.app x) := by
              rw [hmC_eq]
              simp only [Category.assoc]
        _ = ((j.app b).toFunctor.obj y).iso.hom ≫
            (tY.app b).toFunctor.map ((eB_j.hom.as.app b).toNatTrans.app y) ≫
            (tY.app b).toFunctor.map ((eB_mC.hom.as.app b).toNatTrans.app x) := by
              rw [hj_eq, Category.assoc]
    have hcoh_JM_inv :
        μA.inv ▷ p.left ≫
          (α_ (mC ≫ j) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY) p.left).hom ≫
          (mC ≫ j) ◁ (twoFibreProductComm.{u, u + 1} p.left tY).hom ≫
          (α_ (mC ≫ j) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) tY).inv =
        (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY) p.left).hom ≫
          (cStrong ≫ AX.map) ◁ (twoFibreProductComm.{u, u + 1} p.left tY).hom ≫
          (α_ (cStrong ≫ AX.map) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY) tY).inv ≫
          μB.inv ▷ tY := by
      have h1 := congrArg (fun k => μA.inv ▷ p.left ≫ k ≫ μB.inv ▷ tY) hcoh_JM
      have hA : μA.inv ▷ p.left ≫ μA.hom ▷ p.left = 𝟙 _ := by
        rw [← Bicategory.comp_whiskerRight, μA.inv_hom_id, Bicategory.id_whiskerRight]
      have hB : μB.hom ▷ tY ≫ μB.inv ▷ tY = 𝟙 _ := by
        rw [← Bicategory.comp_whiskerRight, μB.hom_inv_id, Bicategory.id_whiskerRight]
      simp only [Category.assoc] at h1 ⊢
      rw [← Category.assoc (μA.inv ▷ p.left) (μA.hom ▷ p.left), hA, Category.id_comp] at h1
      rw [hB, Category.comp_id] at h1
      exact h1.symm
    obtain ⟨νJM, ⟨hνA, hνB⟩, _⟩ :=
      (twoFibreProduct_universal.{u, u + 1} p.left tY (schemeStack C).toSchPseudofunctor).2
        (mC ≫ j) (cStrong ≫ AX.map) μA.hom μB.hom hcoh_JM
    obtain ⟨νJM_inv, ⟨hνA_inv, hνB_inv⟩, _⟩ :=
      (twoFibreProduct_universal.{u, u + 1} p.left tY (schemeStack C).toSchPseudofunctor).2
        (cStrong ≫ AX.map) (mC ≫ j) μA.inv μB.inv hcoh_JM_inv
    have hJM_hom_inv : νJM ≫ νJM_inv = 𝟙 (mC ≫ j) := by
      obtain ⟨u, _, hu⟩ :=
        (twoFibreProduct_universal.{u, u + 1} p.left tY (schemeStack C).toSchPseudofunctor).2
          (mC ≫ j) (mC ≫ j) (𝟙 _) (𝟙 _) (by
            rw [Bicategory.id_whiskerRight, Bicategory.id_whiskerRight,
              Category.id_comp, Category.comp_id])
      have h1 : νJM ≫ νJM_inv = u := hu (νJM ≫ νJM_inv) ⟨by
        rw [Bicategory.comp_whiskerRight, hνA, hνA_inv]; exact μA.hom_inv_id, by
        rw [Bicategory.comp_whiskerRight, hνB, hνB_inv]; exact μB.hom_inv_id⟩
      have h2 : 𝟙 (mC ≫ j) = u := hu (𝟙 (mC ≫ j))
        ⟨Bicategory.id_whiskerRight _ _, Bicategory.id_whiskerRight _ _⟩
      exact h1.trans h2.symm
    have hJM_inv_hom : νJM_inv ≫ νJM = 𝟙 (cStrong ≫ AX.map) := by
      obtain ⟨u, _, hu⟩ :=
        (twoFibreProduct_universal.{u, u + 1} p.left tY (schemeStack C).toSchPseudofunctor).2
          (cStrong ≫ AX.map) (cStrong ≫ AX.map) (𝟙 _) (𝟙 _) (by
            rw [Bicategory.id_whiskerRight, Bicategory.id_whiskerRight,
              Category.id_comp, Category.comp_id])
      have h1 : νJM_inv ≫ νJM = u := hu (νJM_inv ≫ νJM) ⟨by
        rw [Bicategory.comp_whiskerRight, hνA_inv, hνA]; exact μA.inv_hom_id, by
        rw [Bicategory.comp_whiskerRight, hνB_inv, hνB]; exact μB.inv_hom_id⟩
      have h2 : 𝟙 (cStrong ≫ AX.map) = u := hu (𝟙 (cStrong ≫ AX.map))
        ⟨Bicategory.id_whiskerRight _ _, Bicategory.id_whiskerRight _ _⟩
      exact h1.trans h2.symm
    let eJM : mC ≫ j ≅ cStrong ≫ AX.map := ⟨νJM, νJM_inv, hJM_hom_inv, hJM_inv_hom⟩
    -- Helper: `j` is faithful on every fibre.
    let PW : X.X.toSchPseudofunctor.ObjectProperty := W.objects
    let _ : PW.IsClosedUnderMapObj := W.isClosedUnderMapObj
    have hj_faithful : ∀ (b : Scheme.{u}ᵒᵖ), ((j.app ⟨b⟩).toFunctor).Faithful := fun b =>
      ⟨fun {u v} α β hαβ => by
        apply Limits.CategoricalPullback.hom_ext
        · have hffW : ((iW.app ⟨b⟩).toFunctor).Faithful :=
            (ObjectProperty.fullyFaithfulι (PW.prop ⟨b⟩)).faithful
          apply (iW.app ⟨b⟩).toFunctor.map_injective
          have hnα := (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.naturality α
          have hnβ := (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.naturality β
          have h1 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY).app ⟨b⟩).toFunctor.map
              ((j.app ⟨b⟩).toFunctor.map α) ≫
              (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app v =
              (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app u ≫
              (iW.app ⟨b⟩).toFunctor.map α.fst := hnα
          have h2 : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY).app ⟨b⟩).toFunctor.map
              ((j.app ⟨b⟩).toFunctor.map β) ≫
              (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app v =
              (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app u ≫
              (iW.app ⟨b⟩).toFunctor.map β.fst := hnβ
          rw [hαβ] at h1
          exact (cancel_epi
            ((Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app u)).mp
            (h1.symm.trans h2)
        · exact thinDiscrete (yoneda.obj T) ⟨b⟩ _ _ _ _⟩
    -- Transfer any representable property `P` from `AX.map` to `mC`.
    have hJ_equiv : ∀ (S : Scheme.{u})
        (s : (schemeStack S).toSchPseudofunctor ⟶
          (twoFibreProductStack factor.left t).toSchPseudofunctor)
        (b : Scheme.{u}ᵒᵖ),
        (pullbackCommFunctor (G₁ := twoFibreProductStack factor.left t)
          (G₂ := twoFibreProductStack p.left tY) c mC AX.map j eJM s b).IsEquivalence := by
      intro S s b
      let js : (schemeStack S).toSchPseudofunctor ⟶
          (twoFibreProductStack p.left tY).toSchPseudofunctor := s ≫ j
      let J := pullbackCommFunctor (G₁ := twoFibreProductStack factor.left t)
        (G₂ := twoFibreProductStack p.left tY) c mC AX.map j eJM s b
      have : J.Faithful := ⟨fun {x y} φ ψ _ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact thinDiscrete (yoneda.obj C) ⟨b⟩ _ _ _ _
        · exact thinDiscrete (yoneda.obj S) ⟨b⟩ _ _ _ _⟩
      have : J.Full := ⟨fun {x y} ψ => by
        have hcMono : Mono c := by
          have : AlgebraicGeometry.IsClosedImmersion c := hcClosed
          infer_instance
        have hxfst : x.fst = y.fst := by
          have heq := hom_eq (yoneda.obj AX.U) ψ.fst
          have heq' : pt (yoneda.obj C) x.fst ≫ c = pt (yoneda.obj C) y.fst ≫ c := heq
          have hpt : pt (yoneda.obj C) x.fst = pt (yoneda.obj C) y.fst :=
            (cancel_mono c).mp heq'
          cases hx : x.fst with
          | up dx =>
            cases dx with
            | mk fx =>
              cases hy : y.fst with
              | up dy =>
                cases dy with
                | mk fy =>
                  rw [hx, hy] at hpt
                  change fx = fy at hpt
                  subst hpt
                  rfl
        let fC : x.fst ⟶ y.fst := eqToHom hxfst
        refine ⟨⟨fC, ψ.snd, ?_⟩, ?_⟩
        · have := hj_faithful b
          apply (j.app ⟨b⟩).toFunctor.map_injective
          rw [(j.app ⟨b⟩).toFunctor.map_comp, (j.app ⟨b⟩).toFunctor.map_comp]
          have hfst_eq : (cStrong.app ⟨b⟩).toFunctor.map fC = ψ.fst :=
            thinDiscrete (yoneda.obj AX.U) ⟨b⟩ _ _ _ _
          have hnat :=
            (Cat.Hom.toNatIso (modAppIso eJM ⟨b⟩)).inv.naturality fC
          have hψw := ψ.w
          dsimp only [J, pullbackCommFunctor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hψw
          rw [← hfst_eq, ← Category.assoc] at hψw
          erw [hnat] at hψw
          rw [Category.assoc, Category.assoc] at hψw
          exact (cancel_epi
            ((Cat.Hom.toNatIso (modAppIso eJM ⟨b⟩)).inv.app x.fst)).mp hψw
        · apply Limits.CategoricalPullback.hom_ext
          · exact thinDiscrete (yoneda.obj AX.U) ⟨b⟩ _ _ _ _
          · rfl⟩
      have : J.EssSurj := ⟨fun y => by
        let sy := (s.app ⟨b⟩).toFunctor.obj y.snd
        let w := sy.fst
        let α1 : (uX.app ⟨b⟩).toFunctor.obj y.fst ≅ ((j.app ⟨b⟩).toFunctor.obj sy).fst :=
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left tY).app ⟨b⟩).toFunctor.mapIso y.iso
        let eAjs : ((j.app ⟨b⟩).toFunctor.obj sy).fst ≅ (iW.app ⟨b⟩).toFunctor.obj w :=
          (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).app sy
        let δ : (iW.app ⟨b⟩).toFunctor.obj w ≅ (uX.app ⟨b⟩).toFunctor.obj y.fst :=
          (α1 ≪≫ eAjs).symm
        let z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} iW uX).obj ⟨b⟩ := ⟨w, y.fst, δ⟩
        let _ := RW.isEquivalence b
        let rwObj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RW.space).obj ⟨b⟩ :=
          (RW.equiv b).asEquivalence.inverse.obj z
        let c0 : (schemeStack C).toSchPseudofunctor.obj ⟨b⟩ :=
          ⟨⟨eC.inv.app b rwObj.down.as⟩⟩
        have hc0_rw : (eCStrong.app ⟨b⟩).toFunctor.obj c0 = rwObj := by
          have hpt : pt RW.space ((eCStrong.app ⟨b⟩).toFunctor.obj c0) = pt RW.space rwObj := by
            change (eC.inv.app b ≫ eC.hom.app b) rwObj.down.as = rwObj.down.as
            have hinv : eC.inv.app b ≫ eC.hom.app b = 𝟙 _ := congrArg (fun t => t.app b) eC.inv_hom_id
            rw [hinv]
            rfl
          cases h1 : (eCStrong.app ⟨b⟩).toFunctor.obj c0 with
          | up d1 =>
            cases d1 with
            | mk f1 =>
              cases h2 : rwObj with
              | up d2 =>
                cases d2 with
                | mk f2 =>
                  rw [h1, h2] at hpt
                  change f1 = f2 at hpt
                  subst hpt
                  rfl
        let η : (rC.app ⟨b⟩).toFunctor.obj c0 ≅ z :=
          eqToIso (congrArg (RW.equiv b).obj hc0_rw) ≪≫
            (RW.equiv b).asEquivalence.counitIso.app z
        let η_fst : (A_mC.app ⟨b⟩).toFunctor.obj c0 ≅ w :=
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} iW uX).app ⟨b⟩).toFunctor.mapIso η
        let η_snd : ((rC.app ⟨b⟩).toFunctor.obj c0).snd ≅ y.fst :=
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} iW uX).app ⟨b⟩).toFunctor.mapIso η
        let εU : (cStrong.app ⟨b⟩).toFunctor.obj c0 ≅ y.fst :=
          ((Cat.Hom.toNatIso (modAppIso eSnd ⟨b⟩)).app c0).symm ≪≫ η_snd
        let mc0 := (mC.app ⟨b⟩).toFunctor.obj c0
        let β : (j.app ⟨b⟩).toFunctor.obj mc0 ≅ (j.app ⟨b⟩).toFunctor.obj sy :=
          (Cat.Hom.toNatIso (modAppIso eJM ⟨b⟩)).app c0 ≪≫
            (AX.map.app ⟨b⟩).toFunctor.mapIso εU ≪≫ y.iso
        let γ_fst : mc0.fst ≅ w :=
          (Cat.Hom.toNatIso (modAppIso eA_mC ⟨b⟩)).app c0 ≪≫ η_fst
        let γ_snd : mc0.snd ≅ sy.snd :=
          (Cat.Hom.toNatIso (modAppIso eB_mC ⟨b⟩)).app c0 ≪≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left tY).app ⟨b⟩).toFunctor.mapIso
              ((AX.map.app ⟨b⟩).toFunctor.mapIso εU ≪≫ y.iso) ≪≫
            (Cat.Hom.toNatIso (modAppIso eB_j ⟨b⟩)).app sy
        have hβ_fst : β.hom.fst ≫ eAjs.hom =
            ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
              (iW.app ⟨b⟩).toFunctor.map γ_fst.hom := by
          have hνA_c0 : ((eJM.hom.as.app ⟨b⟩).toNatTrans.app c0).fst =
              (μA.hom.as.app ⟨b⟩).toNatTrans.app c0 :=
            congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app c0) hνA
          have hηw : (iW.app ⟨b⟩).toFunctor.map η_fst.hom ≫ δ.hom =
              ((rC.app ⟨b⟩).toFunctor.obj c0).iso.hom ≫ (uX.app ⟨b⟩).toFunctor.map η_snd.hom :=
            η.hom.w
          have heSnd_inv : (eSnd.hom.as.app ⟨b⟩).toNatTrans.app c0 ≫
              (eSnd.inv.as.app ⟨b⟩).toNatTrans.app c0 = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (modAppIso eSnd ⟨b⟩) c0
          have hδ_cancel : δ.hom ≫ α1.hom ≫ eAjs.hom = 𝟙 _ := by
            change (α1 ≪≫ eAjs).inv ≫ (α1 ≪≫ eAjs).hom = 𝟙 _
            exact (α1 ≪≫ eAjs).inv_hom_id
          have hβ_def : β.hom.fst =
              ((eJM.hom.as.app ⟨b⟩).toNatTrans.app c0).fst ≫
                (uX.app ⟨b⟩).toFunctor.map εU.hom ≫ α1.hom := rfl
          rw [hβ_def, hνA_c0]
          simp [μA, εU, γ_fst, twoFibreProductComm, Category.assoc]
          repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
          calc
            (eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0 ≫
                (iW.app ⟨b⟩).toFunctor.map ((eA_mC.hom.as.app ⟨b⟩).toNatTrans.app c0) ≫
                ((rC.app ⟨b⟩).toFunctor.obj c0).iso.hom ≫
                (uX.app ⟨b⟩).toFunctor.map ((eSnd.hom.as.app ⟨b⟩).toNatTrans.app c0) ≫
                (uX.app ⟨b⟩).toFunctor.map ((eSnd.inv.as.app ⟨b⟩).toNatTrans.app c0) ≫
                (uX.app ⟨b⟩).toFunctor.map η_snd.hom ≫ α1.hom ≫ eAjs.hom
              = (eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0 ≫
                (iW.app ⟨b⟩).toFunctor.map ((eA_mC.hom.as.app ⟨b⟩).toNatTrans.app c0) ≫
                (((rC.app ⟨b⟩).toFunctor.obj c0).iso.hom ≫ (uX.app ⟨b⟩).toFunctor.map η_snd.hom) ≫
                α1.hom ≫ eAjs.hom := by
                  rw [← Category.assoc ((uX.app ⟨b⟩).toFunctor.map ((eSnd.hom.as.app ⟨b⟩).toNatTrans.app c0)),
                    ← (uX.app ⟨b⟩).toFunctor.map_comp, heSnd_inv,
                    (uX.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
                  simp only [Category.assoc]
            _ = (eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0 ≫
                (iW.app ⟨b⟩).toFunctor.map ((eA_mC.hom.as.app ⟨b⟩).toNatTrans.app c0) ≫
                (iW.app ⟨b⟩).toFunctor.map η_fst.hom ≫ (δ.hom ≫ α1.hom ≫ eAjs.hom) := by
                  rw [← hηw]
                  simp only [Category.assoc]
            _ = (eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0 ≫
                (iW.app ⟨b⟩).toFunctor.map ((eA_mC.hom.as.app ⟨b⟩).toNatTrans.app c0) ≫
                (iW.app ⟨b⟩).toFunctor.map η_fst.hom := by
                  rw [hδ_cancel, Category.comp_id]
        have hβ_snd : β.hom.snd ≫ ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app sy) =
            ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫ γ_snd.hom :=
          thinDiscrete (yoneda.obj T) ⟨b⟩ _ _ _ _
        have hγ_w : (factor.left.app ⟨b⟩).toFunctor.map γ_fst.hom ≫ sy.iso.hom =
            mc0.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map γ_snd.hom := by
          have _ : ((iV.app ⟨b⟩).toFunctor).Faithful :=
            (ObjectProperty.fullyFaithfulι (PV.prop ⟨b⟩)).faithful
          apply (iV.app ⟨b⟩).toFunctor.map_injective
          rw [(iV.app ⟨b⟩).toFunctor.map_comp, (iV.app ⟨b⟩).toFunctor.map_comp]
          have hj_m : (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
              (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
              (iV.app ⟨b⟩).toFunctor.map mc0.iso.hom =
              ((j.app ⟨b⟩).toFunctor.obj mc0).iso.hom ≫
              (tY.app ⟨b⟩).toFunctor.map ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) := by
            have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app mc0) hcoh_j
            simp [θ_j, twoFibreProductComm] at h
            erw [Category.id_comp] at h
            exact h
          have hj_s : (p.left.app ⟨b⟩).toFunctor.map eAjs.hom ≫
              (eMod.inv.as.app ⟨b⟩).toNatTrans.app w ≫
              (iV.app ⟨b⟩).toFunctor.map sy.iso.hom =
              ((j.app ⟨b⟩).toFunctor.obj sy).iso.hom ≫
              (tY.app ⟨b⟩).toFunctor.map ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app sy) := by
            have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app sy) hcoh_j
            simp [θ_j, twoFibreProductComm] at h
            erw [Category.id_comp] at h
            exact h
          have heMod_inv_nat :
              (p.left.app ⟨b⟩).toFunctor.map ((iW.app ⟨b⟩).toFunctor.map γ_fst.hom) ≫
                (eMod.inv.as.app ⟨b⟩).toNatTrans.app w =
              (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
                (iV.app ⟨b⟩).toFunctor.map ((factor.left.app ⟨b⟩).toFunctor.map γ_fst.hom) :=
            (eMod.inv.as.app ⟨b⟩).toNatTrans.naturality γ_fst.hom
          have hstep :
              (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
                ((iV.app ⟨b⟩).toFunctor.map ((factor.left.app ⟨b⟩).toFunctor.map γ_fst.hom) ≫
                  (iV.app ⟨b⟩).toFunctor.map sy.iso.hom) =
              (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
                ((iV.app ⟨b⟩).toFunctor.map mc0.iso.hom ≫
                  (iV.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map γ_snd.hom)) := by
            calc
              (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                  (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
                  ((iV.app ⟨b⟩).toFunctor.map ((factor.left.app ⟨b⟩).toFunctor.map γ_fst.hom) ≫
                    (iV.app ⟨b⟩).toFunctor.map sy.iso.hom)
                = (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                  ((p.left.app ⟨b⟩).toFunctor.map ((iW.app ⟨b⟩).toFunctor.map γ_fst.hom) ≫
                    (eMod.inv.as.app ⟨b⟩).toNatTrans.app w) ≫
                  (iV.app ⟨b⟩).toFunctor.map sy.iso.hom := by
                    rw [← Category.assoc ((eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst),
                      ← heMod_inv_nat, Category.assoc]
              _ = (p.left.app ⟨b⟩).toFunctor.map (β.hom.fst ≫ eAjs.hom) ≫
                  (eMod.inv.as.app ⟨b⟩).toNatTrans.app w ≫
                  (iV.app ⟨b⟩).toFunctor.map sy.iso.hom := by
                    rw [hβ_fst, (p.left.app ⟨b⟩).toFunctor.map_comp]
                    simp only [Category.assoc]
              _ = (p.left.app ⟨b⟩).toFunctor.map β.hom.fst ≫
                  ((j.app ⟨b⟩).toFunctor.obj sy).iso.hom ≫
                  (tY.app ⟨b⟩).toFunctor.map ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app sy) := by
                    rw [(p.left.app ⟨b⟩).toFunctor.map_comp, Category.assoc, hj_s]
              _ = (((j.app ⟨b⟩).toFunctor.obj mc0).iso.hom ≫
                  (tY.app ⟨b⟩).toFunctor.map β.hom.snd) ≫
                  (tY.app ⟨b⟩).toFunctor.map ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app sy) := by
                    rw [← Category.assoc, β.hom.w]
              _ = ((j.app ⟨b⟩).toFunctor.obj mc0).iso.hom ≫
                  (tY.app ⟨b⟩).toFunctor.map ((eB_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                  (tY.app ⟨b⟩).toFunctor.map γ_snd.hom := by
                    rw [Category.assoc, ← (tY.app ⟨b⟩).toFunctor.map_comp, hβ_snd,
                      (tY.app ⟨b⟩).toFunctor.map_comp]
              _ = (p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                  (eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst ≫
                  ((iV.app ⟨b⟩).toFunctor.map mc0.iso.hom ≫
                    (iV.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map γ_snd.hom)) := by
                    rw [← Category.assoc, ← hj_m]
                    simp only [Category.assoc]
                    rfl
          have : IsIso ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) :=
            inferInstanceAs (IsIso ((Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.app mc0))
          have : IsIso ((p.left.app ⟨b⟩).toFunctor.map ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0)) :=
            Functor.map_isIso _ _
          have : IsIso ((eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst) :=
            inferInstanceAs (IsIso ((Cat.Hom.toNatIso (modAppIso eMod ⟨b⟩)).inv.app mc0.fst))
          exact (cancel_epi ((eMod.inv.as.app ⟨b⟩).toNatTrans.app mc0.fst)).mp
            ((cancel_epi ((p.left.app ⟨b⟩).toFunctor.map
              ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0))).mp hstep)
        let γ : mc0 ≅ sy := Limits.CategoricalPullback.mkIso γ_fst γ_snd hγ_w
        have hjγ : (j.app ⟨b⟩).toFunctor.map γ.hom = β.hom := by
          apply Limits.CategoricalPullback.hom_ext
          · have hnat := (Cat.Hom.toNatIso (modAppIso eA_j ⟨b⟩)).hom.naturality γ.hom
            have h1 : ((j.app ⟨b⟩).toFunctor.map γ.hom).fst ≫ eAjs.hom =
                ((eA_j.hom.as.app ⟨b⟩).toNatTrans.app mc0) ≫
                  (iW.app ⟨b⟩).toFunctor.map γ_fst.hom := hnat
            have : IsIso eAjs.hom := eAjs.isIso_hom
            exact (cancel_mono eAjs.hom).mp (h1.trans hβ_fst.symm)
          · exact thinDiscrete (yoneda.obj T) ⟨b⟩ _ _ _ _
        let x : Limits.CategoricalPullback (mC.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
          ⟨c0, y.snd, γ⟩
        refine ⟨x, ⟨Limits.CategoricalPullback.mkIso εU (Iso.refl y.snd) ?_⟩⟩
        change (AX.map.app ⟨b⟩).toFunctor.map εU.hom ≫ y.iso.hom =
          (((Cat.Hom.toNatIso (modAppIso eJM ⟨b⟩)).app c0).inv ≫
            (j.app ⟨b⟩).toFunctor.map γ.hom) ≫ (js.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
        erw [(js.app ⟨b⟩).toFunctor.map_id, Category.comp_id, hjγ]
        dsimp only [β, Iso.trans_hom, Functor.mapIso_hom]
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
      exact {}
    have hmC_smooth : IsRepresentableWith (HoldsViaSome @Smooth) mC :=
      isRepresentableWith_of_pullbackCommFunctor_equiv
        (G₁ := twoFibreProductStack factor.left t) (G₂ := twoFibreProductStack p.left tY)
        c mC AX.map j eJM hJ_equiv AX.isSmooth
    have hmC_surj : IsRepresentableWith (HoldsViaSome @Surjective) mC :=
      isRepresentableWith_of_pullbackCommFunctor_equiv
        (G₁ := twoFibreProductStack factor.left t) (G₂ := twoFibreProductStack p.left tY)
        c mC AX.map j eJM hJ_equiv AX.isSurjective
    refine ⟨⟨C, mC, hmC_smooth, hmC_surj⟩, rfl, ?_⟩
    rw [hmC_snd]
    exact hcfX
  obtain ⟨AC, _, hAC_lft⟩ := hAC
  -- Step 6: Transfer `LocallyOfFiniteType` from `AC` to `A` via `finite_type_atlas_lft_transfer`.
  let WT : StackOver T :=
    ⟨twoFibreProductStack factor.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t⟩
  have hWT : IsAlgebraicStack WT.X :=
    twoFibreProduct_isAlgebraicStack factor.left t hW.2.2.1 hV.2.2.1 hTalg
  have hstr_eq : ∀ B : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} factor.left t),
      WT.str ((B.map.app (.mk (op B.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj B.U)
        (Y := yoneda.obj T) (B.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))) := by
    intro B
    let φ : yoneda.obj B.U ⟶ yoneda.obj T := homOfStrongTrans (X := yoneda.obj B.U)
      (Y := yoneda.obj T) (B.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} factor.left t))
    have h : (yoneda.map (yoneda.preimage φ)).app (op B.U) (𝟙 B.U) = φ.app (op B.U) (𝟙 B.U) :=
      congrArg (fun ψ : yoneda.obj B.U ⟶ yoneda.obj T => ψ.app (op B.U) (𝟙 B.U))
        (yoneda.map_preimage φ)
    change φ.app (op B.U) (𝟙 B.U) = yoneda.preimage φ
    rw [← h]
    exact Category.id_comp (yoneda.preimage φ)
  rw [← hstr_eq A]
  exact finite_type_atlas_lft_transfer WT hWT AC A (by rwa [hstr_eq AC])

end HodgeAtoms.Stack
