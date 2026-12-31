module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# An equivalence over a base carries the property: of finite type over B
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For stacks `𝒳`, `𝒴` over a scheme `B` and a morphism `e : 𝒳 ⟶ 𝒴` over `B` whose component
over every scheme is an equivalence of fibre groupoids: if `𝒳` is
of finite type over `B`, so is `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.finite_type"]
theorem equivalence_invariance_finite_type {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (e : StackOver.Hom 𝒳 𝒴) (he : e.left.IsFiberwiseEquiv)
    (h : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒴 := by
  open scoped Bicategory Pseudofunctor.StrongTrans in
  obtain ⟨hAlg, A, hqc, hlft⟩ := h
  let eF : 𝒳.X.toSchPseudofunctor ⟶ 𝒴.X.toSchPseudofunctor :=
    CategoryTheory.Over.Hom.left e
  have heInst : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (eF.app a).toFunctor.IsEquivalence := fun ⟨⟨T⟩⟩ =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff (CategoryTheory.Over.Hom.left e)).mp he T
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ eF heInst
  let eInv : 𝒴.X.toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor := E.inv
  have heInvInst : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (eInv.app a).toFunctor.IsEquivalence := fun a =>
    (@CategoryTheory.Functor.asEquivalence _ _ _ _ (eF.app a).toFunctor
      (heInst a)).isEquivalence_inverse
  have hMapIso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b)
      (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map u.toLoc).toFunctor.map x.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
    intro F G H f g a b u x
    rfl
  have hCompNatInv : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H)
      {a b : Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : F.obj ⟨a⟩),
      ((f ≫ g).naturality u.toLoc).inv.toNatTrans.app x =
        (g.naturality u.toLoc).inv.toNatTrans.app ((f.app ⟨a⟩).toFunctor.obj x) ≫
          (g.app ⟨b⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro F G H f g a b u x
    let I₁ := (Cat.Hom.toNatIso ((f ≫ g).naturality u.toLoc)).app x
    let I₂ := (Cat.Hom.toNatIso (g.naturality u.toLoc)).app ((f.app ⟨a⟩).toFunctor.obj x)
    let I₃ := (g.app ⟨b⟩).toFunctor.mapIso ((Cat.Hom.toNatIso (f.naturality u.toLoc)).app x)
    have hhom : I₁.hom = I₃.hom ≫ I₂.hom :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app f g u.toLoc x
    have hiso : I₁ = I₃ ≪≫ I₂ := Iso.ext hhom
    exact congrArg Iso.inv hiso
  let spaceRepOfPostcompEquiv :
      ∀ {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
        {t : (schemeStack T).toSchPseudofunctor ⟶ G} (g : G ⟶ H)
        (hg : ∀ a, (g.app a).toFunctor.IsEquivalence),
        SpaceRep (f ≫ g) (t ≫ g) → SpaceRep f t := by
    intro F G H f T t g hg R
    haveI : ∀ a, (g.app a).toFunctor.IsEquivalence := hg
    let Ψ (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback ((f ≫ g).app ⟨b⟩).toFunctor ((t ≫ g).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          ⟨x.fst, x.snd, (g.app ⟨b⟩).toFunctor.preimageIso x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            apply (g.app ⟨b⟩).toFunctor.map_injective
            simpa [CategoryTheory.Functor.map_comp] using k.w⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
    let Φ (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback ((f ≫ g).app ⟨b⟩).toFunctor ((t ≫ g).app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          ⟨x.fst, x.snd, (g.app ⟨b⟩).toFunctor.mapIso x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map k.fst) ≫
                (g.app ⟨b⟩).toFunctor.map y.iso.hom =
              (g.app ⟨b⟩).toFunctor.map x.iso.hom ≫
                (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, k.w]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
    have hΨEquiv : ∀ b, (Ψ b).IsEquivalence := fun b =>
      (CategoryTheory.Equivalence.mk (Ψ b) (Φ b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            exact CategoryTheory.Functor.map_preimage (g.app ⟨b⟩).toFunctor x.iso.hom))
          (fun k => by
            apply CategoricalPullback.hom_ext
            · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
              erw [Category.comp_id, Category.id_comp]; rfl
            · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
              erw [Category.comp_id, Category.id_comp]; rfl))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            exact (CategoryTheory.Functor.preimage_map (F := (g.app ⟨b⟩).toFunctor) x.iso.hom).symm))
          (fun k => by
            apply CategoricalPullback.hom_ext
            · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
              erw [Category.comp_id, Category.id_comp]; rfl
            · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
              erw [Category.comp_id, Category.id_comp]; rfl))).isEquivalence_functor
    have hΨNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ g) (t ≫ g) u ⋙ Ψ b' ≅
          Ψ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u := by
      intro b b' u
      refine NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          apply (g.app ⟨b'⟩).toFunctor.map_injective
          change (g.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj ((Ψ b).obj x)).iso.hom =
            (g.app ⟨b'⟩).toFunctor.map
              ((g.app ⟨b'⟩).toFunctor.preimage
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ g) (t ≫ g) u).obj x).iso.hom)
          have hpre : (g.app ⟨b'⟩).toFunctor.map
              ((g.app ⟨b'⟩).toFunctor.preimage
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ g) (t ≫ g) u).obj x).iso.hom) =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f ≫ g) (t ≫ g) u).obj x).iso.hom :=
            CategoryTheory.Functor.map_preimage (g.app ⟨b'⟩).toFunctor _
          rw [hpre, hMapIso, hMapIso]
          dsimp [Ψ]
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app f g u.toLoc x.fst]
          rw [hCompNatInv t g u x.snd]
          have hgnat := (g.naturality u.toLoc).hom.toNatTrans.naturality
            ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)
          dsimp at hgnat
          erw [CategoryTheory.Functor.map_preimage] at hgnat
          have hmid : (g.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) ≫
              (H.map u.toLoc).toFunctor.map x.iso.hom ≫
              (g.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
              (g.app ⟨b'⟩).toFunctor.map ((G.map u.toLoc).toFunctor.map
                ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)) := by
            erw [← Category.assoc, ← hgnat, Category.assoc]
            have hinv : (g.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫
                (g.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ :=
              ((Cat.Hom.toNatIso (g.naturality u.toLoc)).app ((t.app ⟨b⟩).toFunctor.obj x.snd)).hom_inv_id
            erw [hinv, Category.comp_id]
          change (g.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (g.app ⟨b'⟩).toFunctor.map
                ((G.map u.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)) ≫
              (g.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd) = _
          erw [← hmid]
          repeat erw [Category.assoc]
          rfl))
        (fun k => by
          apply CategoricalPullback.hom_ext
          · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
            erw [Category.comp_id, Category.id_comp]; rfl
          · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    refine
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ Ψ b
        isEquivalence := fun b =>
          letI := R.isEquivalence b
          letI := hΨEquiv b
          inferInstance
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (Ψ _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hΨNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
  let spaceRepOfIsoLeft :
      ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T : Scheme.{u}}
        {t : (schemeStack T).toSchPseudofunctor ⟶ G},
        SpaceRep f₁ t → SpaceRep f₂ t := by
    intro F G f₁ f₂ α T t R
    let αb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)
    let Θ (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x => ⟨x.fst, x.snd, ((αb b).app x.fst).symm ≪≫ x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, (αb b).inv.naturality k.fst, Category.assoc, k.w,
              Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
    let Θ' (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x => ⟨x.fst, x.snd, (αb b).app x.fst ≪≫ x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, (αb b).hom.naturality k.fst, Category.assoc, k.w,
              Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
    have hΘEquiv : ∀ b, (Θ b).IsEquivalence := fun b =>
      (CategoryTheory.Equivalence.mk (Θ b) (Θ' b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [Θ, Θ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [Θ, Θ']))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [Θ, Θ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [Θ, Θ']))).isEquivalence_functor
    have hΘNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t u ⋙ Θ b' ≅ Θ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₂ t u := by
      intro b b' u
      refine NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          dsimp [Θ]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          rw [hMapIso, hMapIso]
          dsimp
          rw [CategoryTheory.Functor.map_comp]
          have hmod := congrArg (fun m => m.toNatTrans.app x.fst) (α.inv.as.naturality u.toLoc)
          simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
          have hαinv : ∀ (c : Scheme.{u}ᵒᵖ) (y : F.obj ⟨c⟩),
              (αb c).inv.app y = (α.inv.as.app ⟨c⟩).toNatTrans.app y := fun c y => by
            simp [αb, Pseudofunctor.StrongTrans.isoApp_inv]
          rw [hαinv b x.fst, hαinv b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ t u).obj x).fst]
          change (f₂.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              ((G.map u.toLoc).toFunctor.map ((α.inv.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
                (G.map u.toLoc).toFunctor.map x.iso.hom) ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
            ((α.inv.as.app ⟨b'⟩).toNatTrans.app ((F.map u.toLoc).toFunctor.obj x.fst) ≫
              (f₁.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                (G.map u.toLoc).toFunctor.map x.iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd)
          simp only [← Category.assoc]
          rw [hmod]))
        (fun k => by
          apply CategoricalPullback.hom_ext
          · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
            erw [Category.comp_id, Category.id_comp]; rfl
          · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    refine
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ Θ b
        isEquivalence := fun b =>
          letI := R.isEquivalence b
          letI := hΘEquiv b
          inferInstance
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (Θ _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hΘNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
  have hYGrp : IsGroupoidValued 𝒴.X.toSchPseudofunctor :=
    fun T => 𝒴.X.isGroupoid T
  let aMap : (schemeStack A.U).toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor := A.map
  let α : aMap ≅ (aMap ≫ eF) ≫ eInv :=
    (ρ_ aMap).symm ≪≫ Bicategory.whiskerLeftIso aMap E.unit ≪≫ (α_ aMap eF eInv).symm
  let A' : SmoothAtlas 𝒴.X.toSchPseudofunctor :=
    { U := A.U
      map := aMap ≫ eF
      isSmooth := by
        refine ⟨A.isSmooth.1, hYGrp, fun T t => ?_⟩
        obtain ⟨R, hR⟩ := A.isSmooth.2.2 T (t ≫ eInv)
        let R' : SpaceRep (aMap ≫ eF) t :=
          spaceRepOfPostcompEquiv eInv heInvInst (spaceRepOfIsoLeft α R)
        have htoBase : R'.toBase = R.toBase := by ext b x; rfl
        exact ⟨R', htoBase.symm ▸ hR⟩
      isSurjective := by
        refine ⟨A.isSurjective.1, hYGrp, fun T t => ?_⟩
        obtain ⟨R, hR⟩ := A.isSurjective.2.2 T (t ≫ eInv)
        let R' : SpaceRep (aMap ≫ eF) t :=
          spaceRepOfPostcompEquiv eInv heInvInst (spaceRepOfIsoLeft α R)
        have htoBase : R'.toBase = R.toBase := by ext b x; rfl
        exact ⟨R', htoBase.symm ▸ hR⟩ }
  refine ⟨⟨fun U a => ⟨fun T => (schemeStack U).isGroupoid T, hYGrp, fun T t => ?_⟩, ⟨A'⟩⟩,
    A', ?_, ?_⟩
  · obtain ⟨R, _⟩ := (hAlg.diagonal U (a ≫ eInv)).2.2 T (t ≫ eInv)
    exact ⟨spaceRepOfPostcompEquiv eInv heInvInst R, trivial⟩
  · change QuasiCompact (𝒴.str (((CategoryTheory.Over.Hom.left e).app (.mk (op A.U))).toFunctor.obj
      ((A.map.app (.mk (op A.U))).toFunctor.obj _)))
    rw [e.str_app]
    exact hqc
  · change LocallyOfFiniteType (𝒴.str (((CategoryTheory.Over.Hom.left e).app (.mk (op A.U))).toFunctor.obj
      ((A.map.app (.mk (op A.U))).toFunctor.obj _)))
    rw [e.str_app]
    exact hlft

end HodgeAtoms.Stack
