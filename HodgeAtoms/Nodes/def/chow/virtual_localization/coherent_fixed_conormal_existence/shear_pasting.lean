module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.projection_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The fiberwise shear functor `(g, x) ↦ (g, act(g, x))` on `(G ×_S X)(b)` associated to
a morphism `act : G ×_S X ⟶ X` over `S`. -/
def actionShearFunctor
    {S : Scheme.{u}} {G : Grp (Over S)} {X : StackOver S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (b : Scheme.{u}ᵒᵖ) :
    (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩ ⥤
      (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩ where
  obj p :=
    { fst := p.fst
      snd := (act.app ⟨b⟩).toFunctor.obj p
      iso := p.iso ≪≫ eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hOver).symm }
  map {p₁ p₂} φ :=
    { fst := φ.fst
      snd := (act.app ⟨b⟩).toFunctor.map φ
      w := by
        have h : ∀ {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩} (p q : u ⟶ v), p = q :=
          fun p q => by
            rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
        exact h _ _ }
  map_id p := Limits.CategoricalPullback.hom_ext rfl ((act.app ⟨b⟩).toFunctor.map_id p)
  map_comp φ ψ := Limits.CategoricalPullback.hom_ext rfl ((act.app ⟨b⟩).toFunctor.map_comp φ ψ)

/-- The shear functor `(g, x) ↦ (g, act(g, x))` followed by the projection to `X` is `act`. -/
theorem actionShearFunctor_comp_projection
    {S : Scheme.{u}} {G : Grp (Over S)} {X : StackOver S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (b : Scheme.{u}ᵒᵖ) :
    actionShearFunctor act hOver b ⋙
        ((groupSchemeActionProjectionPseudofunctor G.X X).app ⟨b⟩).toFunctor =
      (act.app ⟨b⟩).toFunctor := by
  rfl

/-- The shear functor `(g, x) ↦ (g, act(g, x))` keeps the group component. -/
theorem actionShearFunctor_obj_fst
    {S : Scheme.{u}} {G : Grp (Over S)} {X : StackOver S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (b : Scheme.{u}ᵒᵖ) (z : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩) :
    ((actionShearFunctor act hOver b).obj z).fst = z.fst := by
  rfl

/-- If the fiberwise shear functor `(g, x) ↦ (g, act(g, x))` is an equivalence on every
scheme fibre `b`, then `act : G ×_S X ⟶ X` fits into a 2-Cartesian square with
`actFst`, `X.toBase`, and `groupToBase`. -/
theorem isTwoCartesian_of_actionShear_isEquivalence
    {S : Scheme.{u}} {G : Grp (Over S)} {X : StackOver S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act X.toBase =
      (groupSchemeActionProduct G.X X).toBase)
    (hShear : ∀ b : Scheme.{u}ᵒᵖ, (actionShearFunctor act hOver b).IsEquivalence) :
    IsTwoCartesian act (actFst (G := G.X) X.toBase) X.toBase (groupToBase (G := G.X)) := by
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.X.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  let comm : (act ≫ X.toBase : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅
      actFst (G := G.X) X.toBase ≫ groupToBase (G := G.X) :=
    eqToIso hOver ≪≫ (TauCeti.Stack.twoFiberProduct.iso (groupToBase (G := G.X)) X.toBase).symm
  let sq : TwoCartesianSquare X.toBase (groupToBase (G := G.X)) :=
    { isGroupoidValued_source := X.X.isGroupoid
      isGroupoidValued_target := (schemeStack S).isGroupoid
      isGroupoidValued_base := (schemeStack G.X.left).isGroupoid
      apex := (groupSchemeActionProduct G.X X).X.toSchPseudofunctor
      fst := act
      snd := actFst (G := G.X) X.toBase
      comm := comm
      isEquivalence := fun b => by
        letI : (actionShearFunctor act hOver b).IsEquivalence := hShear b
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (X.toBase.app ⟨b⟩).toFunctor ((groupToBase (G := G.X)).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (act.app ⟨b⟩).toFunctor
             snd := ((actFst (G := G.X) X.toBase).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨b⟩) }))
        let Swap : (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩ ⥤
            Limits.CategoricalPullback (X.toBase.app ⟨b⟩).toFunctor
              ((groupToBase (G := G.X)).app ⟨b⟩).toFunctor :=
          { obj := fun p => { fst := p.snd, snd := p.fst, iso := p.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        let SwapInv : Limits.CategoricalPullback (X.toBase.app ⟨b⟩).toFunctor
              ((groupToBase (G := G.X)).app ⟨b⟩).toFunctor ⥤
            (groupSchemeActionProduct G.X X).X.toSchPseudofunctor.obj ⟨b⟩ :=
          { obj := fun q => { fst := q.snd, snd := q.fst, iso := q.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        haveI : Swap.IsEquivalence :=
          (CategoryTheory.Equivalence.mk Swap SwapInv
            (NatIso.ofComponents (fun p => Limits.CategoricalPullback.mkIso
              (Iso.refl p.fst) (Iso.refl p.snd) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm)
                ((Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm)))
            (NatIso.ofComponents (fun q => Limits.CategoricalPullback.mkIso
              (Iso.refl q.fst) (Iso.refl q.snd) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm)
                ((Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm)))).isEquivalence_functor
        have eΦ : actionShearFunctor act hOver b ⋙ Swap ≅ Φ :=
          NatIso.ofComponents
            (fun p => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _))
            (fun φ => Limits.CategoricalPullback.hom_ext
              ((Category.comp_id _).trans (Category.id_comp _).symm)
              (hG_sub b _ _))
        exact Functor.isEquivalence_of_iso eΦ }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩

/-- If the fiberwise shear functor `(g, x) ↦ (g, act(g, x))` is an equivalence on every
scheme fibre `b`, then any 2-cell `fix : prF ≫ i.left ≅ j ≫ act` makes the action
square 2-Cartesian. -/
theorem isTwoCartesianWithCell_of_actionShear_isEquivalence
    {S : Scheme.{u}} {G : Grp (Over S)} {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase)
    (fix : (groupSchemeActionProjectionPseudofunctor G.X (OnBase F) ≫ i.left :
      (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ (groupSchemeActionProductMap G.X i).left ≫ act)
    (hShear : ∀ b : Scheme.{u}ᵒᵖ, (actionShearFunctor act hOver b).IsEquivalence) :
    IsTwoCartesianWithCell (F := (OnBase F).X) (X := (OnBase X).X)
      (F' := (groupSchemeActionProduct G.X (OnBase F)).X)
      (X' := (groupSchemeActionProduct G.X (OnBase X)).X)
      i.left act (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix := by
  let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
  let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
  let j := (groupSchemeActionProductMap G.X i).left
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.X.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hFst : Pseudofunctor.StrongTrans.vcomp j (actFst (G := G.X) (OnBase X).toBase) =
      actFst (G := G.X) (OnBase F).toBase := (groupSchemeActionProductMap_projections G.X i).1
  have hOverI : Pseudofunctor.StrongTrans.vcomp i.left (OnBase X).toBase = (OnBase F).toBase := i.w
  have hFst_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩),
      ((j.app ⟨b⟩).toFunctor.obj p).fst = p.fst := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hFst
  have hOverI_obj : ∀ (b : Scheme.{u}ᵒᵖ) (f : (OnBase F).X.toSchPseudofunctor.obj ⟨b⟩),
      ((OnBase X).toBase.app ⟨b⟩).toFunctor.obj ((i.left.app ⟨b⟩).toFunctor.obj f) =
        ((OnBase F).toBase.app ⟨b⟩).toFunctor.obj f := fun b f =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj f) hOverI
  let sq : TwoCartesianSquare i.left act :=
    { isGroupoidValued_source := (OnBase F).X.isGroupoid
      isGroupoidValued_target := (OnBase X).X.isGroupoid
      isGroupoidValued_base := (groupSchemeActionProduct G.X (OnBase X)).X.isGroupoid
      apex := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor
      fst := prF
      snd := j
      comm := fix
      isEquivalence := fun b => by
        letI : (actionShearFunctor act hOver b).IsEquivalence := hShear b
        let E := (actionShearFunctor act hOver b).asEquivalence
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.left.app ⟨b⟩).toFunctor (act.app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (prF.app ⟨b⟩).toFunctor
             snd := (j.app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩) }))
        let Ψ : Limits.CategoricalPullback (i.left.app ⟨b⟩).toFunctor (act.app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := q.snd.fst
                snd := q.fst
                iso := q.snd.iso ≪≫
                  eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj q.snd) hOver).symm ≪≫
                  ((OnBase X).toBase.app ⟨b⟩).toFunctor.mapIso q.iso.symm ≪≫
                  eqToIso (hOverI_obj b q.fst) }
            map := fun φ =>
              { fst := φ.snd.fst
                snd := φ.fst
                w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (eqToIso (hFst_obj b p).symm) (Iso.refl p.snd) (hS_sub b _ _))
          (fun {p₁ p₂} φ => Limits.CategoricalPullback.hom_ext (hG_sub b _ _)
            ((Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm))
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q =>
            let eFst : (E.functor.obj ((j.app ⟨b⟩).toFunctor.obj (Ψ.obj q))).fst ≅
                (E.functor.obj q.snd).fst :=
              eqToIso (hFst_obj b (Ψ.obj q))
            let eSnd : (E.functor.obj ((j.app ⟨b⟩).toFunctor.obj (Ψ.obj q))).snd ≅
                (E.functor.obj q.snd).snd :=
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).symm.app (Ψ.obj q) ≪≫
                q.iso
            let eShear : E.functor.obj ((j.app ⟨b⟩).toFunctor.obj (Ψ.obj q)) ≅
                E.functor.obj q.snd :=
              Limits.CategoricalPullback.mkIso eFst eSnd (hS_sub b _ _)
            let eProd : (j.app ⟨b⟩).toFunctor.obj (Ψ.obj q) ≅ q.snd :=
              E.functor.preimageIso eShear
            Limits.CategoricalPullback.mkIso (Iso.refl q.fst) eProd (by
              have hSndEq : (act.app ⟨b⟩).toFunctor.map eProd.hom = eSnd.hom := by
                have hMap := E.functor.map_preimage eShear.hom
                exact congrArg Limits.CategoricalPullback.Hom.snd hMap
              change (i.left.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom =
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).hom.app (Ψ.obj q)) ≫
                  (act.app ⟨b⟩).toFunctor.map eProd.hom
              have heSnd : eSnd.hom =
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.app
                    (Ψ.obj q) ≫ q.iso.hom := rfl
              rw [hSndEq, (i.left.app ⟨b⟩).toFunctor.map_id q.fst, Category.id_comp,
                heSnd, ← Category.assoc, CategoryTheory.Iso.hom_inv_id_app,
                Category.id_comp]))
          (fun {q₁ q₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm
            · apply E.functor.map_injective
              rw [Limits.CategoricalPullback.comp_snd, Limits.CategoricalPullback.comp_snd,
                E.functor.map_comp, E.functor.map_comp]
              erw [E.functor.map_preimage, E.functor.map_preimage]
              apply Limits.CategoricalPullback.hom_ext
              · exact hG_sub b _ _
              · have hNat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.naturality (Ψ.map φ)
                change ((act.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map (Ψ.map φ)) ≫
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.app (Ψ.obj q₂) ≫
                    q₂.iso.hom) =
                  ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.app (Ψ.obj q₁) ≫
                    q₁.iso.hom) ≫ (act.app ⟨b⟩).toFunctor.map φ.snd
                have hNat' : (act.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map (Ψ.map φ)) ≫
                      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.app (Ψ.obj q₂) =
                    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp fix ⟨b⟩)).inv.app (Ψ.obj q₁) ≫
                      (i.left.app ⟨b⟩).toFunctor.map φ.fst := hNat
                rw [← Category.assoc, hNat', Category.assoc, φ.w]
                exact (Category.assoc _ _ _).symm)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl

end HodgeAtoms
