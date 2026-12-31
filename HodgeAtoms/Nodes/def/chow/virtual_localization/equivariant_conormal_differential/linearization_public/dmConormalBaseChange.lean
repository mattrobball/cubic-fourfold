module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.base_change_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The conormal base-change map of a square of Deligne–Mumford stacks filled by an invertible
modification. -/
@[blueprint "dm_conormal_base_change"]
def dmConormalBaseChange {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) :
    (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF' :=
  (existsUnique_isDmConormalBaseChange hF hX hF' hX' i f g i' c).exists.choose


/-- The defining property of the conormal base-change map. -/
theorem dmConormalBaseChange_spec {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) :
    IsDmConormalBaseChange hF hX hF' hX' i f g i' c
      (dmConormalBaseChange hF hX hF' hX' i f g i' c) :=
  (existsUnique_isDmConormalBaseChange hF hX hF' hX' i f g i' c).exists.choose_spec


variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
  {F X : StackInGroupoids.{u}}
  {toBaseF : StackInGroupoids.Hom F (schemeStack S)}
  {toBaseX : StackInGroupoids.Hom X (schemeStack S)}
  {i : StackInGroupoids.Hom F X}
  {actionF : DmStackGroupAction (G := G) F toBaseF}
  {actionX : DmStackGroupAction (G := G) X toBaseX}

local notation "pr" => groupSchemeActionProjectionPseudofunctor (S := S) G

/-- The 2-cell of the square of the two projections, given by equivariance. -/
def equivariantProjectionCell
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      Pseudofunctor.StrongTrans.vcomp
        (F := (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor)
        (G := F.toSchPseudofunctor) (H := X.toSchPseudofunctor) (pr ⟨F, toBaseF⟩) i,
      Pseudofunctor.StrongTrans.vcomp
        (F := (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor)
        (G := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor)
        (H := X.toSchPseudofunctor) e.onProduct (pr ⟨X, toBaseX⟩)) :=
  eqToIso e.onProduct_snd.symm

/-- The 2-cell of the square of the two actions, given by equivariance. -/
def equivariantActionCell
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    Cell((groupSchemeActionProduct G ⟨F, toBaseF⟩).X, X;
      Pseudofunctor.StrongTrans.vcomp actionF.smul i,
      Pseudofunctor.StrongTrans.vcomp e.onProduct actionX.smul) :=
  eqToIso e.smul_hom

/-- The square of the two projections of an equivariant morphism is 2-Cartesian. -/
@[blueprint "equivariant_projection_square_cartesian"]
theorem isTwoCartesianWithCell_equivariantProjection
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    IsTwoCartesianWithCell (F := F) (X := X)
      (F' := (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
      (X' := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X) i (pr ⟨X, toBaseX⟩) (pr ⟨F, toBaseF⟩) e.onProduct
      (equivariantProjectionCell e) := by
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hFst_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩),
      ((e.onProduct.app ⟨b⟩).toFunctor.obj p).fst = p.fst := fun b p => by
    have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) e.onProduct_fst
    exact h
  have hSnd_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩),
      ((e.onProduct.app ⟨b⟩).toFunctor.obj p).snd = (i.app ⟨b⟩).toFunctor.obj p.snd := fun b p => by
    have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) e.onProduct_snd
    exact h
  have hOver_obj : ∀ (b : Scheme.{u}ᵒᵖ) (f : F.toSchPseudofunctor.obj ⟨b⟩),
      (toBaseX.app ⟨b⟩).toFunctor.obj ((i.app ⟨b⟩).toFunctor.obj f) =
        (toBaseF.app ⟨b⟩).toFunctor.obj f := fun b f => by
    have h := congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj f) e.overBase
    exact h
  let sq : TwoCartesianSquare i (pr ⟨X, toBaseX⟩) :=
    { isGroupoidValued_source := F.isGroupoid
      isGroupoidValued_target := X.isGroupoid
      isGroupoidValued_base := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.isGroupoid
      apex := (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor
      fst := pr ⟨F, toBaseF⟩
      snd := e.onProduct
      comm := equivariantProjectionCell e
      isEquivalence := fun b => by
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.app ⟨b⟩).toFunctor ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := ((pr ⟨F, toBaseF⟩).app ⟨b⟩).toFunctor
             snd := (e.onProduct.app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (equivariantProjectionCell e) ⟨b⟩) }))
        let Ψ : Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor
            ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := q.snd.fst
                snd := q.fst
                iso := q.snd.iso ≪≫ (toBaseX.app ⟨b⟩).toFunctor.mapIso q.iso.symm ≪≫
                  eqToIso (hOver_obj b q.fst) }
            map := fun φ =>
              { fst := φ.snd.fst
                snd := φ.fst
                w := hS_sub b _ _ }
            map_id := fun q => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl rfl }
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (eqToIso (hFst_obj b p).symm) (Iso.refl p.snd) (hS_sub b _ _))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · exact (Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm)
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q =>
            let eFst : ((e.onProduct.app ⟨b⟩).toFunctor.obj (Ψ.obj q)).fst ≅ q.snd.fst :=
              eqToIso (hFst_obj b (Ψ.obj q))
            let eSnd : ((e.onProduct.app ⟨b⟩).toFunctor.obj (Ψ.obj q)).snd ≅ q.snd.snd :=
              eqToIso (hSnd_obj b (Ψ.obj q)) ≪≫ q.iso
            let eProd : (e.onProduct.app ⟨b⟩).toFunctor.obj (Ψ.obj q) ≅ q.snd :=
              Limits.CategoricalPullback.mkIso eFst eSnd (hS_sub b _ _)
            Limits.CategoricalPullback.mkIso (Iso.refl q.fst) eProd (by
              have hcomp : ((Φ.obj (Ψ.obj q)).iso.hom : _) =
                  (eqToIso (hSnd_obj b (Ψ.obj q))).inv := by
                have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.Hom X}
                    (ht : t₁ = t₂) (p),
                    ((Pseudofunctor.StrongTrans.isoApp (eqToIso ht.symm) ⟨b⟩).hom.toNatTrans.app p) =
                      (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) ht)).inv := by
                  intro t₁ t₂ ht p; subst ht; rw [Pseudofunctor.StrongTrans.isoApp_hom]; rfl
                exact aux e.onProduct_snd (Ψ.obj q)
              show (i.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom =
                (Φ.obj (Ψ.obj q)).iso.hom ≫ (eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom
              rw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
              exact (by simp : (eqToIso (hSnd_obj b (Ψ.obj q))).inv ≫
                ((eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom) = q.iso.hom).symm))
          (fun {q₁ q₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm
            · apply Limits.CategoricalPullback.hom_ext
              · exact hG_sub b _ _
              · change ((e.onProduct.app ⟨b⟩).toFunctor.map (Ψ.map φ)).snd ≫
                    ((eqToIso (hSnd_obj b (Ψ.obj q₂))).hom ≫ q₂.iso.hom) =
                  ((eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫ q₁.iso.hom) ≫ φ.snd.snd
                have hmap : ((e.onProduct.app ⟨b⟩).toFunctor.map (Ψ.map φ)).snd ≫
                    (eqToIso (hSnd_obj b (Ψ.obj q₂))).hom =
                    (eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫
                      (i.app ⟨b⟩).toFunctor.map φ.fst := by
                  have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.Hom X}
                      (ht : t₁ = t₂) {p₁ p₂} (ψ : p₁ ⟶ p₂),
                      (t₁.app ⟨b⟩).toFunctor.map ψ ≫
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
                          (t₂.app ⟨b⟩).toFunctor.map ψ := by
                    intro t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
                  exact aux e.onProduct_snd (Ψ.map φ)
                rw [← Category.assoc, hmap, Category.assoc, φ.w]
                exact (Category.assoc _ _ _).symm)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl

/-- The square of the two actions of an equivariant morphism is 2-Cartesian. -/
@[blueprint "equivariant_action_square_cartesian"]
theorem isTwoCartesianWithCell_equivariantAction
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX) :
    IsTwoCartesianWithCell i actionX.smul actionF.smul e.onProduct
      (equivariantActionCell e) := by
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  rcases (isTwoCartesianWithCell_equivariantProjection e).exists_square with
    ⟨sqPr, hapexPr, hfstPr, hsndPr, hcommPr⟩
  have hFst_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩),
      ((e.onProduct.app ⟨b⟩).toFunctor.obj p).fst = p.fst := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) e.onProduct_fst
  have hSnd_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩),
      ((e.onProduct.app ⟨b⟩).toFunctor.obj p).snd = (i.app ⟨b⟩).toFunctor.obj p.snd := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) e.onProduct_snd
  have hSmul_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩),
      (i.app ⟨b⟩).toFunctor.obj ((actionF.smul.app ⟨b⟩).toFunctor.obj p) =
        (actionX.smul.app ⟨b⟩).toFunctor.obj ((e.onProduct.app ⟨b⟩).toFunctor.obj p) := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) e.smul_hom
  let sq : TwoCartesianSquare i actionX.smul :=
    { isGroupoidValued_source := F.isGroupoid
      isGroupoidValued_target := X.isGroupoid
      isGroupoidValued_base := (groupSchemeActionProduct G ⟨X, toBaseX⟩).X.isGroupoid
      apex := (groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor
      fst := actionF.smul
      snd := e.onProduct
      comm := equivariantActionCell e
      isEquivalence := fun b => by
        -- Build shF and shX directly as A ⋙ swap so (sh.obj p).snd = smul.obj p is defeq!
        rcases isTwoCartesian_groupSchemeAction actionF with ⟨sqF, hapexF, hfstF, hsndF⟩
        rcases isTwoCartesian_groupSchemeAction actionX with ⟨sqX, hapexX, hfstX, hsndX⟩
        cases sqF with
        | mk _ _ _ apexF fstF sndF commF isEqF =>
        cases sqX with
        | mk _ _ _ apexX fstX sndX commX isEqX =>
        dsimp only at hapexF hfstF hsndF hapexX hfstX hsndX
        subst hapexF; cases hfstF; cases hsndF
        subst hapexX; cases hfstX; cases hsndX
        let AF := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (toBaseF.app ⟨b⟩).toFunctor ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (actionF.smul.app ⟨b⟩).toFunctor
             snd := ((actFst (G := G) toBaseF).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commF ⟨b⟩) }))
        let AX := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (toBaseX.app ⟨b⟩).toFunctor ((groupToBase (G := G)).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (actionX.smul.app ⟨b⟩).toFunctor
             snd := ((actFst (G := G) toBaseX).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commX ⟨b⟩) }))
        haveI : Functor.IsEquivalence AF := isEqF b
        haveI : Functor.IsEquivalence AX := isEqX b
        let swapF : Limits.CategoricalPullback (toBaseF.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q => { fst := q.snd, snd := q.fst, iso := q.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        let swapFInv : ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⥤
            Limits.CategoricalPullback (toBaseF.app ⟨b⟩).toFunctor
              ((groupToBase (G := G)).app ⟨b⟩).toFunctor :=
          { obj := fun p => { fst := p.snd, snd := p.fst, iso := p.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        haveI : Functor.IsEquivalence swapF :=
          (CategoryTheory.Equivalence.mk swapF swapFInv
            (NatIso.ofComponents (fun _ => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id _).trans (Category.id_comp _).symm) (hG_sub b _ _)))
            (NatIso.ofComponents (fun _ => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                (hG_sub b _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)))).isEquivalence_functor
        let swapX : Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
            ((groupToBase (G := G)).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q => { fst := q.snd, snd := q.fst, iso := q.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        let swapXInv : ((groupSchemeActionProduct G ⟨X, toBaseX⟩).X.toSchPseudofunctor.obj ⟨b⟩) ⥤
            Limits.CategoricalPullback (toBaseX.app ⟨b⟩).toFunctor
              ((groupToBase (G := G)).app ⟨b⟩).toFunctor :=
          { obj := fun p => { fst := p.snd, snd := p.fst, iso := p.iso.symm }
            map := fun φ => { fst := φ.snd, snd := φ.fst, w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        haveI : Functor.IsEquivalence swapX :=
          (CategoryTheory.Equivalence.mk swapX swapXInv
            (NatIso.ofComponents (fun _ => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id _).trans (Category.id_comp _).symm) (hG_sub b _ _)))
            (NatIso.ofComponents (fun _ => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (hS_sub b _ _))
              (fun φ => Limits.CategoricalPullback.hom_ext
                (hG_sub b _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)))).isEquivalence_functor
        let shF := AF ⋙ swapF
        let shX := AX ⋙ swapX
        haveI : Functor.IsEquivalence shF := inferInstance
        haveI : Functor.IsEquivalence shX := inferInstance
        let Φ_act := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.app ⟨b⟩).toFunctor (actionX.smul.app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (actionF.smul.app ⟨b⟩).toFunctor
             snd := (e.onProduct.app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (equivariantActionCell e) ⟨b⟩) }))
        let Φ_pr := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.app ⟨b⟩).toFunctor ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G ⟨F, toBaseF⟩).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := ((pr ⟨F, toBaseF⟩).app ⟨b⟩).toFunctor
             snd := (e.onProduct.app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (equivariantProjectionCell e) ⟨b⟩) }))
        haveI : Functor.IsEquivalence Φ_pr := by
          cases sqPr with
          | mk _ _ _ apex fst snd comm isEq =>
            dsimp only at hapexPr hfstPr hsndPr hcommPr
            subst hapexPr; cases hfstPr; cases hsndPr; cases hcommPr
            exact isEq b
        -- M : CategoricalPullback i actionX.smul ⥤ CategoricalPullback i (pr X)
        -- Since (shX.obj p).snd = actionX.smul.obj p definitionally, M is literally (id, shX)!
        let M : Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor (actionX.smul.app ⟨b⟩).toFunctor ⥤
            Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor :=
          { obj := fun q => { fst := q.fst, snd := shX.obj q.snd, iso := q.iso }
            map := fun φ => { fst := φ.fst, snd := shX.map φ.snd, w := φ.w }
            map_id := fun q => Limits.CategoricalPullback.hom_ext rfl (shX.map_id q.snd)
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl (shX.map_comp φ.snd ψ.snd) }
        let eX := shX.asEquivalence
        let Minv : Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor ⥤
            Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor (actionX.smul.app ⟨b⟩).toFunctor :=
          { obj := fun q =>
              { fst := q.fst
                snd := eX.inverse.obj q.snd
                iso := q.iso ≪≫ (((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor.mapIso (eX.counitIso.app q.snd)).symm }
            map := fun {q₁ q₂} φ =>
              { fst := φ.fst
                snd := eX.inverse.map φ.snd
                w := by
                  let prF := ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
                  have hnat : prF.map (eX.functor.map (eX.inverse.map φ.snd)) ≫
                      (prF.mapIso (eX.counitIso.app q₂.snd)).hom =
                      (prF.mapIso (eX.counitIso.app q₁.snd)).hom ≫ prF.map φ.snd :=
                    (prF.map_comp _ _).symm.trans
                      ((congrArg prF.map (eX.counitIso.hom.naturality φ.snd)).trans
                        (prF.map_comp _ _))
                  have hInvSq : ∀ {C : Type _} [Category C] {a b' c d : C}
                      {f : a ⟶ c} {g : b' ⟶ d} (e1 : a ≅ b') (e2 : c ≅ d),
                      f ≫ e2.hom = e1.hom ≫ g → g ≫ e2.inv = e1.inv ≫ f := by
                    intro C _ a b' c d f g e1 e2 h
                    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
                  have hnat' := hInvSq (prF.mapIso (eX.counitIso.app q₁.snd))
                    (prF.mapIso (eX.counitIso.app q₂.snd)) hnat
                  have h2sq : ∀ {C : Type _} [Category C]
                      {x₀ x₁ x₂ y₀ y₁ y₂ : C}
                      {f₀ : x₀ ⟶ y₀} {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂}
                      {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b₁ : y₀ ⟶ y₁} {b₂ : y₁ ⟶ y₂},
                      f₀ ≫ b₁ = a₁ ≫ f₁ → f₁ ≫ b₂ = a₂ ≫ f₂ →
                      f₀ ≫ (b₁ ≫ b₂) = (a₁ ≫ a₂) ≫ f₂ := by
                    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
                    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
                  exact h2sq φ.w hnat' }
            map_id := fun q => Limits.CategoricalPullback.hom_ext rfl (eX.inverse.map_id q.snd)
            map_comp := fun φ ψ => Limits.CategoricalPullback.hom_ext rfl (eX.inverse.map_comp φ.snd ψ.snd) }
        haveI : Functor.IsEquivalence M :=
          (CategoryTheory.Equivalence.mk M Minv
            (NatIso.ofComponents
              (fun q => Limits.CategoricalPullback.mkIso (Iso.refl q.fst) (eX.unitIso.app q.snd) (by
                let prF := ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
                have htri : prF.map (eX.functor.map (eX.unit.app q.snd)) ≫
                    (prF.mapIso (eX.counitIso.app (shX.obj q.snd))).hom = 𝟙 _ :=
                  (prF.map_comp _ _).symm.trans
                    ((congrArg prF.map (eX.functor_unit_comp q.snd)).trans (prF.map_id _))
                have hInvEq : ∀ {C : Type _} [Category C] {x y : C} (e : x ≅ y) (f : y ⟶ x),
                    f ≫ e.hom = 𝟙 y → e.inv = f := by
                  intro C _ x y e f h
                  rw [← Category.id_comp e.inv, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
                have hEq := hInvEq (prF.mapIso (eX.counitIso.app (shX.obj q.snd)))
                  (prF.map (eX.functor.map (eX.unit.app q.snd))) htri
                have hId : (i.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫
                    (q.iso.hom ≫ (prF.mapIso (eX.counitIso.app (shX.obj q.snd))).inv) =
                    q.iso.hom ≫ (prF.mapIso (eX.counitIso.app (shX.obj q.snd))).inv := by
                  rw [CategoryTheory.Functor.map_id, Category.id_comp]
                exact hId.trans (congrArg (q.iso.hom ≫ ·) hEq)))
              (fun {q₁ q₂} φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id _).trans (Category.id_comp _).symm)
                (eX.unitIso.hom.naturality φ.snd)))
            (NatIso.ofComponents
              (fun q => Limits.CategoricalPullback.mkIso (Iso.refl q.fst) (eX.counitIso.app q.snd) (by
                let prF := ((pr ⟨X, toBaseX⟩).app ⟨b⟩).toFunctor
                let α := prF.mapIso (eX.counitIso.app q.snd)
                have hL : (i.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom = q.iso.hom := by
                  rw [CategoryTheory.Functor.map_id, Category.id_comp]
                have hR : (q.iso.hom ≫ α.inv) ≫ α.hom = q.iso.hom := by
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
                exact hL.trans hR.symm))
              (fun {q₁ q₂} φ => Limits.CategoricalPullback.hom_ext
                ((Category.comp_id _).trans (Category.id_comp _).symm)
                (eX.counitIso.hom.naturality φ.snd)))).isEquivalence_functor
        -- Natural isomorphism Φ_act ⋙ M ≅ shF ⋙ Φ_pr
        have hcomp_eq : ∀ {A B : StackInGroupoids.{u}} {t₁ t₂ : A.Hom B}
            (ht : t₁ = t₂) (p : A.toSchPseudofunctor.obj ⟨b⟩),
            ((Pseudofunctor.StrongTrans.isoApp (eqToIso ht) ⟨b⟩).hom.toNatTrans.app p) =
              (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) ht)).hom := by
          intro A B t₁ t₂ ht p; subst ht; rw [Pseudofunctor.StrongTrans.isoApp_hom]; rfl
        have hmap_eq : ∀ {A B : StackInGroupoids.{u}} {t₁ t₂ : A.Hom B}
            (ht : t₁ = t₂) {p₁ p₂ : A.toSchPseudofunctor.obj ⟨b⟩} (ψ : p₁ ⟶ p₂),
            (t₁.app ⟨b⟩).toFunctor.map ψ ≫
              (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
              (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
                (t₂.app ⟨b⟩).toFunctor.map ψ := by
          intro A B t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
        let eComm : Φ_act ⋙ M ≅ shF ⋙ Φ_pr := NatIso.ofComponents
          (fun p =>
            let eFst : (shX.obj ((e.onProduct.app ⟨b⟩).toFunctor.obj p)).fst ≅
                ((e.onProduct.app ⟨b⟩).toFunctor.obj (shF.obj p)).fst :=
              eqToIso ((hFst_obj b p).trans (hFst_obj b (shF.obj p)).symm)
            let eSnd : (shX.obj ((e.onProduct.app ⟨b⟩).toFunctor.obj p)).snd ≅
                ((e.onProduct.app ⟨b⟩).toFunctor.obj (shF.obj p)).snd :=
              eqToIso ((hSmul_obj b p).symm.trans (hSnd_obj b (shF.obj p)).symm)
            let eProd : shX.obj ((e.onProduct.app ⟨b⟩).toFunctor.obj p) ≅
                (e.onProduct.app ⟨b⟩).toFunctor.obj (shF.obj p) :=
              Limits.CategoricalPullback.mkIso eFst eSnd (hS_sub b _ _)
            Limits.CategoricalPullback.mkIso (Iso.refl _) eProd (by
              have h1 : ((Φ_act.obj p).iso.hom : _) = (eqToIso (hSmul_obj b p)).hom :=
                hcomp_eq e.smul_hom p
              have h2 : (((Φ_pr.obj (shF.obj p)).iso.hom) : _) = (eqToIso (hSnd_obj b (shF.obj p)).symm).hom :=
                hcomp_eq e.onProduct_snd.symm (shF.obj p)
              show (i.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ ((Φ_pr.obj (shF.obj p)).iso.hom) =
                ((Φ_act.obj p).iso.hom) ≫ eSnd.hom
              rw [CategoryTheory.Functor.map_id, Category.id_comp, h1, h2]
              have heq : ∀ {a₁ a₂ a₃ : X.toSchPseudofunctor.obj ⟨b⟩} (p₁ : a₁ = a₂) (p₂ : a₁ = a₃),
                  (eqToIso p₁).hom ≫ (eqToIso (p₁.symm.trans p₂)).hom = (eqToIso p₂).hom := by
                intro a₁ a₂ a₃ p₁ p₂; subst p₁; subst p₂; simp
              exact (heq (hSmul_obj b p) (hSnd_obj b (shF.obj p)).symm).symm))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id _).trans (Category.id_comp _).symm
            · apply Limits.CategoricalPullback.hom_ext
              · exact hG_sub b _ _
              · have h1 := hmap_eq e.smul_hom.symm φ
                have h2 := hmap_eq e.onProduct_snd.symm (shF.map φ)
                have heq : ∀ {a₁ a₂ a₃ : X.toSchPseudofunctor.obj ⟨b⟩} (q₁ : a₁ = a₂) (q₂ : a₂ = a₃),
                    (eqToIso (q₁.trans q₂)).hom = (eqToIso q₁).hom ≫ (eqToIso q₂).hom := by
                  intro a₁ a₂ a₃ q₁ q₂; subst q₁; subst q₂; simp
                have hL := heq (hSmul_obj b p₂).symm (hSnd_obj b (shF.obj p₂)).symm
                have hR := heq (hSmul_obj b p₁).symm (hSnd_obj b (shF.obj p₁)).symm
                show (actionX.smul.app ⟨b⟩).toFunctor.map ((e.onProduct.app ⟨b⟩).toFunctor.map φ) ≫
                    (eqToIso ((hSmul_obj b p₂).symm.trans (hSnd_obj b (shF.obj p₂)).symm)).hom =
                  (eqToIso ((hSmul_obj b p₁).symm.trans (hSnd_obj b (shF.obj p₁)).symm)).hom ≫
                    ((e.onProduct.app ⟨b⟩).toFunctor.map (shF.map φ)).snd
                refine Eq.trans (congrArg _ hL) (Eq.trans ?_ (congrArg (· ≫ _) hR.symm))
                refine (Category.assoc _ _ _).symm.trans ?_
                refine (congrArg (· ≫ _) h1).trans ?_
                refine (Category.assoc _ _ _).trans ?_
                refine (congrArg (_ ≫ ·) h2).trans ?_
                exact (Category.assoc _ _ _).symm)
        have : Functor.IsEquivalence (shF ⋙ Φ_pr) := inferInstance
        have : Functor.IsEquivalence (Φ_act ⋙ M) := Functor.isEquivalence_of_iso eComm.symm
        let eM := M.asEquivalence
        let eComp : Φ_act ≅ (Φ_act ⋙ M) ⋙ eM.inverse :=
          (Functor.rightUnitor Φ_act).symm ≪≫
            Functor.isoWhiskerLeft Φ_act eM.unitIso ≪≫
            (Functor.associator Φ_act M eM.inverse).symm
        exact Functor.isEquivalence_of_iso eComp.symm }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl





/-- The isomorphism `pr^* C_{F/X} ≅ act^* C_{F/X}`: the base-change isomorphism of the projection
square, with target `C_{G×F/G×X}`, followed by the inverse of that of the action square. -/
@[blueprint "equivariant_conormal_linearization_iso"]
def equivariantConormalLin [Flat G.hom]
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hProdF : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBaseF⟩).X)
    (hProdX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBaseX⟩).X)
    (e : EquivariantDmStackMorphism F X toBaseF toBaseX i actionF actionX)
    (hi : IsClosedImmersion i) :
    (dmModulePullback (pr ⟨F, toBaseF⟩) hF hProdF).obj (dmConormalModule i hX hF) ≅
      (dmModulePullback actionF.smul hF hProdF).obj (dmConormalModule i hX hF) :=
  let θPr := dmConormalBaseChange hF hX hProdF hProdX i (pr ⟨X, toBaseX⟩) (pr ⟨F, toBaseF⟩)
    e.onProduct (equivariantProjectionCell e)
  let θAct := dmConormalBaseChange hF hX hProdF hProdX i actionX.smul actionF.smul
    e.onProduct (equivariantActionCell e)
  haveI : IsIso θPr := isIso_of_isDmConormalBaseChange hF hX hProdF hProdX _ _ _ _ _ hi
    isFlat_groupSchemeActionProjection (isTwoCartesianWithCell_equivariantProjection e) θPr
    (dmConormalBaseChange_spec hF hX hProdF hProdX _ _ _ _ _)
  haveI : IsIso θAct := isIso_of_isDmConormalBaseChange hF hX hProdF hProdX _ _ _ _ _ hi
    (isFlat_groupSchemeAction actionX) (isTwoCartesianWithCell_equivariantAction e) θAct
    (dmConormalBaseChange_spec hF hX hProdF hProdX _ _ _ _ _)
  asIso θPr ≪≫ (asIso θAct).symm

end HodgeAtoms
