module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Representability is unchanged by precomposing with a fibrewise equivalence
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `f : Y ⟶ Z` is representable by algebraic spaces with property `P` and `e : X ⟶ Y` is an
equivalence on the fibre over every scheme, then `e ≫ f` is representable with property `P`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp"]
theorem IsRepresentableWith.precomp_fiberwiseEquiv {P : BaseHomProperty.{u}}
    {X Y Z : StackInGroupoids.{u}} (e : X ⟶ Y) (he : e.IsFiberwiseEquiv) (f : Y ⟶ Z)
    (hf : IsRepresentableWith P (F := Y.toSchPseudofunctor) (G := Z.toSchPseudofunctor) f) :
    IsRepresentableWith P (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor) (e ≫ f) := by
  open scoped Pseudofunctor.StrongTrans in
  refine ⟨X.isGroupoid, Z.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, hPR⟩ := hf.2.2 T t
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      X.toSchPseudofunctor.obj ⟨b⟩ ≌ Y.toSchPseudofunctor.obj ⟨b⟩ := fun b =>
    letI : (e.app ⟨b⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he b.unop
    (e.app ⟨b⟩).toFunctor.asEquivalence
  let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        { fst := (e.app ⟨b⟩).toFunctor.obj x.fst
          snd := x.snd
          iso := x.iso }
      map := fun φ =>
        { fst := (e.app ⟨b⟩).toFunctor.map φ.fst
          snd := φ.snd
          w := φ.w }
      map_id := fun x => by ext <;> simp
      map_comp := fun φ ψ => by ext <;> simp }
  let Φ : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun y =>
        { fst := (E b).inverse.obj y.fst
          snd := y.snd
          iso := (f.app ⟨b⟩).toFunctor.mapIso ((E b).counitIso.app y.fst) ≪≫ y.iso }
      map := fun {y₁ y₂} φ =>
        { fst := (E b).inverse.map φ.fst
          snd := φ.snd
          w := by
            change (f.app ⟨b⟩).toFunctor.map ((E b).functor.map ((E b).inverse.map φ.fst)) ≫
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y₂.fst) ≫ y₂.iso.hom) =
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y₁.fst) ≫ y₁.iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map φ.snd
            have hnat : (E b).functor.map ((E b).inverse.map φ.fst) ≫
                (E b).counitIso.hom.app y₂.fst =
                (E b).counitIso.hom.app y₁.fst ≫ φ.fst :=
              (E b).counitIso.hom.naturality φ.fst
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hnat,
              CategoryTheory.Functor.map_comp, Category.assoc, φ.w, Category.assoc] }
      map_id := fun y => by ext <;> simp
      map_comp := fun φ ψ => by ext <;> simp }
  let eqv : ∀ b : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
        Limits.CategoricalPullback ((e ≫ f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    CategoryTheory.Equivalence.mk (Φ b) (Ψ b)
      (NatIso.ofComponents
        (fun y => Limits.CategoricalPullback.mkIso ((E b).counitIso.app y.fst).symm (Iso.refl y.snd)
          (by
            change (f.app ⟨b⟩).toFunctor.map ((E b).counitIso.inv.app y.fst) ≫
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app y.fst) ≫ y.iso.hom) =
              y.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
            simp))
        (fun φ => by
          ext
          · exact (E b).counitIso.inv.naturality φ.fst
          · simp [Φ, Ψ]))
      (NatIso.ofComponents
        (fun x => Limits.CategoricalPullback.mkIso ((E b).unitIso.app x.fst).symm (Iso.refl x.snd)
          (by
            have htri : (E b).functor.map ((E b).unitIso.inv.app x.fst) =
                (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
              calc (E b).functor.map ((E b).unitIso.inv.app x.fst)
                  = (E b).functor.map ((E b).unitIso.inv.app x.fst) ≫ 𝟙 _ :=
                    (Category.comp_id _).symm
                _ = (E b).functor.map ((E b).unitIso.inv.app x.fst) ≫
                      ((E b).functor.map ((E b).unitIso.hom.app x.fst) ≫
                        (E b).counitIso.hom.app ((E b).functor.obj x.fst)) := by
                    dsimp
                    rw [(E b).functor_unitIso_comp]
                _ = (E b).functor.map ((E b).unitIso.inv.app x.fst ≫
                      (E b).unitIso.hom.app x.fst) ≫
                      (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
                    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                _ = (E b).counitIso.hom.app ((E b).functor.obj x.fst) := by
                    rw [Iso.inv_hom_id_app]
                    simp
            change (f.app ⟨b⟩).toFunctor.map ((E b).functor.map ((E b).unitIso.inv.app x.fst)) ≫
                x.iso.hom =
              ((f.app ⟨b⟩).toFunctor.map ((E b).counitIso.hom.app ((E b).functor.obj x.fst)) ≫
                x.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 x.snd)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            exact congrArg (fun k => (f.app ⟨b⟩).toFunctor.map k ≫ x.iso.hom) htri))
        (fun φ => by
          ext
          · exact (E b).unitIso.inv.naturality φ.fst
          · simp [Φ, Ψ]))
  have hmap_iso : ∀ {F : SchPseudofunctor.{u}} (g : F.StrongTrans Z.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (x : Limits.CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := Z.toSchPseudofunctor)
        (G := (schemeStack T).toSchPseudofunctor) g t u).obj x).iso.hom =
        (g.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (Z.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
    intro F g b b' u x
    rfl
  let θ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := X.toSchPseudofunctor) (H := Z.toSchPseudofunctor)
        (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u ⋙ Ψ b' ≅
        Ψ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := Y.toSchPseudofunctor) (H := Z.toSchPseudofunctor)
          (G := (schemeStack T).toSchPseudofunctor) f t u := fun {b b'} u =>
    NatIso.ofComponents
      (fun x => Limits.CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (e.naturality u.toLoc)).app x.fst)
        (Iso.refl _)
        (by
          have hvcomp :
              (f.app ⟨b'⟩).toFunctor.map ((e.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (f.naturality u.toLoc).hom.toNatTrans.app ((e.app ⟨b⟩).toFunctor.obj x.fst) =
                ((e ≫ f).naturality u.toLoc).hom.toNatTrans.app x.fst := by
            change _ =
              ((Pseudofunctor.StrongTrans.vcomp e f).naturality u.toLoc).hom.toNatTrans.app x.fst
            simp only [Pseudofunctor.StrongTrans.vcomp,
              Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
              Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
              Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
            simp
          erw [CategoryTheory.Functor.map_id, Category.comp_id,
            hmap_iso f u ((Ψ b).obj x), hmap_iso (e ≫ f) u x, ← hvcomp, Category.assoc]
          rfl))
      (fun φ => by
        ext
        · exact (Cat.Hom.toNatIso (e.naturality u.toLoc)).hom.naturality φ.fst
        · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd ≫ 𝟙 _ =
            𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd
          rw [Category.comp_id, Category.id_comp])
  let nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := Y.toSchPseudofunctor) (H := Z.toSchPseudofunctor)
        (G := (schemeStack T).toSchPseudofunctor) f t u ⋙ Φ b' ≅
        Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := X.toSchPseudofunctor) (H := Z.toSchPseudofunctor)
          (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u := fun {b b'} u =>
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (eqv b).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Φ b)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (θ u).symm (Φ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := X.toSchPseudofunctor) (H := Z.toSchPseudofunctor)
              (G := (schemeStack T).toSchPseudofunctor) (e ≫ f) t u)
            (eqv b').counitIso ≪≫
          Functor.rightUnitor _)
  let R' : SpaceRep (e ≫ f) t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ Φ b
      isEquivalence := fun b => by
        have : (R.equiv b).IsEquivalence := R.isEquivalence b
        have : (Φ b).IsEquivalence := (eqv b).isEquivalence_functor
        infer_instance
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (nat u) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    rfl
  exact ⟨R', htoBase ▸ hPR⟩

end HodgeAtoms.Stack
