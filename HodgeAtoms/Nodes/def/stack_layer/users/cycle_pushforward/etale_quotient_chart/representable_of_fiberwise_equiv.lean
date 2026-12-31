module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-! A fibrewise equivalence of stacks is representable with every property that identities of schemes have. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A morphism of stacks in groupoids `e : X ⟶ Y` that is an equivalence on the fibre over every
scheme is representable with property `P`, provided `P` holds for the identity of every scheme. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv"]
theorem IsRepresentableWith.of_fiberwiseEquiv {X Y : StackInGroupoids.{u}} (e : X ⟶ Y)
    (he : StackInGroupoids.Hom.IsFiberwiseEquiv e)
    (P : BaseHomProperty.{u}) (hP : ∀ S : Scheme.{u}, P (𝟙 (yoneda.obj S))) :
    IsRepresentableWith P (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor) e := by
  refine ⟨X.isGroupoid, Y.isGroupoid, fun S t => ?_⟩
  let E : ∀ b : Scheme.{u}ᵒᵖ,
      CategoryTheory.Equivalence
        (X.toSchPseudofunctor.obj ⟨b⟩) (Y.toSchPseudofunctor.obj ⟨b⟩) := fun b =>
    have : (e.app ⟨b⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he b.unop
    (e.app ⟨b⟩).toFunctor.asEquivalence
  let equivF : ∀ b : Scheme.{u}ᵒᵖ,
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ ⥤
        CategoricalPullback (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        { fst := (E b).inverse.obj ((t.app ⟨b⟩).toFunctor.obj x)
          snd := x
          iso := (E b).counitIso.app ((t.app ⟨b⟩).toFunctor.obj x) }
      map := fun {x y} φ =>
        { fst := (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map φ)
          snd := φ
          w := (E b).counitIso.hom.naturality ((t.app ⟨b⟩).toFunctor.map φ) }
      map_id := fun x => by
        apply CategoricalPullback.hom_ext
        · change (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map (𝟙 x)) = 𝟙 _
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        · rfl
      map_comp := fun φ ψ => by
        apply CategoricalPullback.hom_ext
        · change (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map (φ ≫ ψ)) =
            (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map φ) ≫
              (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map ψ)
          erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        · rfl }
  have hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := fun b => by
    let invF :
        CategoricalPullback (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ :=
      { obj := fun y => y.snd
        map := fun ψ => ψ.snd }
    refine Functor.IsEquivalence.mk' invF
      (NatIso.ofComponents (fun x => Iso.refl x) (fun φ => by
        change φ ≫ 𝟙 _ = 𝟙 _ ≫ φ
        simp only [Category.comp_id, Category.id_comp]))
      (NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso
          ((E b).inverse.mapIso y.iso.symm ≪≫ (E b).unitIso.symm.app y.fst)
          (Iso.refl y.snd)
          (by
            change (E b).functor.map ((E b).inverse.map y.iso.inv ≫ (E b).unitIso.inv.app y.fst) ≫
                y.iso.hom =
              (E b).counitIso.hom.app ((t.app ⟨b⟩).toFunctor.obj y.snd) ≫
                (t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
              Category.comp_id, Category.assoc]
            have hnat := (E b).counitIso.hom.naturality y.iso.inv
            have htri : (E b).functor.map ((E b).unitIso.inv.app y.fst) =
                (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
              have h := (E b).functor_unitIso_comp y.fst
              calc (E b).functor.map ((E b).unitIso.inv.app y.fst)
                  = (E b).functor.map ((E b).unitIso.inv.app y.fst) ≫
                      ((E b).functor.map ((E b).unitIso.hom.app y.fst) ≫
                        (E b).counitIso.hom.app ((E b).functor.obj y.fst)) := by
                    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h.symm)
                _ = (E b).functor.map ((E b).unitIso.inv.app y.fst ≫
                      (E b).unitIso.hom.app y.fst) ≫
                      (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
                    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                _ = (E b).counitIso.hom.app ((E b).functor.obj y.fst) := by
                    rw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
            rw [htri, ← Category.assoc]
            erw [hnat]
            dsimp only [CategoryTheory.Functor.id_map]
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
        (fun {y₁ y₂} ψ => by
          apply CategoricalPullback.hom_ext
          · change (E b).inverse.map ((t.app ⟨b⟩).toFunctor.map ψ.snd) ≫
                ((E b).inverse.map y₂.iso.inv ≫ (E b).unitIso.inv.app y₂.fst) =
              ((E b).inverse.map y₁.iso.inv ≫ (E b).unitIso.inv.app y₁.fst) ≫ ψ.fst
            have hw : (t.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv =
                y₁.iso.inv ≫ (E b).functor.map ψ.fst := by
              calc (t.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv
                  = y₁.iso.inv ≫ (y₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ψ.snd) ≫ y₂.iso.inv := by
                    simp only [Category.assoc, Iso.inv_hom_id_assoc]
                _ = y₁.iso.inv ≫ ((E b).functor.map ψ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv := by
                    rw [← ψ.w]; rfl
                _ = y₁.iso.inv ≫ (E b).functor.map ψ.fst := by
                    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hw,
              CategoryTheory.Functor.map_comp, Category.assoc]
            have hnat : (E b).inverse.map ((E b).functor.map ψ.fst) ≫
                  (E b).unitIso.inv.app y₂.fst =
                (E b).unitIso.inv.app y₁.fst ≫ ψ.fst :=
              (E b).unitIso.inv.naturality ψ.fst
            rw [hnat, Category.assoc]
          · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
            simp only [Category.comp_id, Category.id_comp]))
  let R : SpaceRep e t :=
    { space := yoneda.obj S
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj S
      equiv := equivF
      isEquivalence := hEquiv
      naturality := fun {b b'} u =>
        NatIso.ofComponents
          (fun x =>
            let eNat : ((e.app ⟨b⟩).toFunctor.obj ((E b).inverse.obj ((t.app ⟨b⟩).toFunctor.obj x)) ≅
                (t.app ⟨b⟩).toFunctor.obj x) := (E b).counitIso.app _
            let tIso : ((t.app ⟨b'⟩).toFunctor.obj (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≅
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj x)) :=
              (Cat.Hom.toNatIso (t.naturality u.toLoc)).app x
            let eIso : ((e.app ⟨b'⟩).toFunctor.obj ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((E b).inverse.obj ((t.app ⟨b⟩).toFunctor.obj x))) ≅
                (Y.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((e.app ⟨b⟩).toFunctor.obj ((E b).inverse.obj ((t.app ⟨b⟩).toFunctor.obj x)))) :=
              (Cat.Hom.toNatIso (e.naturality u.toLoc)).app _
            let φIso : ((E b').functor.obj ((E b').inverse.obj
                  ((t.app ⟨b'⟩).toFunctor.obj (((schemeStack S).toSchPseudofunctor.map u.toLoc).toFunctor.obj x))) ≅
                (E b').functor.obj ((X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((E b).inverse.obj ((t.app ⟨b⟩).toFunctor.obj x)))) :=
              ((E b').counitIso.app _) ≪≫ tIso ≪≫
                ((Y.toSchPseudofunctor.map u.toLoc).toFunctor.mapIso eNat.symm) ≪≫ eIso.symm
            let fstIso := (E b').fullyFaithfulFunctor.preimageIso φIso
            CategoricalPullback.mkIso fstIso (Iso.refl _) (by
              have hpre : (E b').functor.map fstIso.hom = φIso.hom :=
                (E b').fullyFaithfulFunctor.map_preimage _
              have hmap_iso :
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} e t u).obj ((equivF b).obj x)).iso.hom =
                    eIso.hom ≫ (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map eNat.hom ≫
                      tIso.inv := by
                first
                  | rfl
                  | (simp [TauCeti.Stack.twoFiberProduct.map, equivF, eIso, eNat, tIso]; done)
                  | (simp [TauCeti.Stack.twoFiberProduct.map, equivF, eIso, eNat, tIso]; rfl)
              change (E b').functor.map fstIso.hom ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} e t u).obj ((equivF b).obj x)).iso.hom =
                (E b').counitIso.hom.app _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
              erw [hpre, hmap_iso, CategoryTheory.Functor.map_id, Category.comp_id]
              dsimp only [φIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
              erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
              erw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
              rfl))
          (fun {x y} φ => by
            rcases x with ⟨⟨x⟩⟩
            rcases y with ⟨⟨y⟩⟩
            have hxy : x = y := Discrete.eq_of_hom φ
            subst hxy
            have hφ : φ = 𝟙 _ := Discrete.hom_eq
            subst hφ
            exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
              ((Category.id_comp _).trans
                ((Category.comp_id _).symm.trans
                  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))) }
  refine ⟨R, ?_⟩
  have htoBase : R.toBase = 𝟙 (yoneda.obj S) := by
    ext b x
    rfl
  rw [htoBase]
  exact hP S

end HodgeAtoms.Stack
