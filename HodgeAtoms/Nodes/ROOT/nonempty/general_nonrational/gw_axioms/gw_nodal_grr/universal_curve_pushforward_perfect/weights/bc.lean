module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.weights

import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The projection square for the product morphism `id_G × φ` of `weights.lean`
is 2-Cartesian, with the equality cell from `productActionMap_snd`. -/
noncomputable def twoCartesianSquareAt_productActionMap_proj {S : Scheme.{0}} (G : Over S) [GrpObj G]
    {X Y : StackOver S} (φ : StackInGroupoids.Hom X.X Y.X)
    (hOver : φ.vcomp Y.toBase = X.toBase) :
    TwoCartesianSquareAt φ (groupSchemeActionProjectionPseudofunctor G Y)
      (groupSchemeActionProjectionPseudofunctor G X)
      (productActionMap G X Y φ hOver) := by
  have hFst : Pseudofunctor.StrongTrans.vcomp (productActionMap G X Y φ hOver)
        (actFst (G := G) Y.toBase) =
      actFst (G := G) X.toBase :=
    productActionMap_fst G X Y φ hOver
  have hSnd : Pseudofunctor.StrongTrans.vcomp (productActionMap G X Y φ hOver)
        (groupSchemeActionProjectionPseudofunctor G Y) =
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G X) φ :=
    productActionMap_snd G X Y φ hOver
  have hS_sub : ∀ (b : Scheme.{0}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{0}ᵒᵖ) {u v : (schemeStack G.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hFst_obj : ∀ (b : Scheme.{0}ᵒᵖ)
      (p : (groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨b⟩),
      (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.obj p).fst = p.fst := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hFst
  have hSnd_obj : ∀ (b : Scheme.{0}ᵒᵖ)
      (p : (groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨b⟩),
      (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.obj p).snd =
        (φ.app ⟨b⟩).toFunctor.obj p.snd := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hSnd
  have hOver_obj : ∀ (b : Scheme.{0}ᵒᵖ) (f : X.X.toSchPseudofunctor.obj ⟨b⟩),
      (Y.toBase.app ⟨b⟩).toFunctor.obj ((φ.app ⟨b⟩).toFunctor.obj f) =
        (X.toBase.app ⟨b⟩).toFunctor.obj f := fun b f =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj f) hOver
  let sq : TwoCartesianSquare φ (groupSchemeActionProjectionPseudofunctor G Y) :=
    { isGroupoidValued_source := X.X.isGroupoid
      isGroupoidValued_target := Y.X.isGroupoid
      isGroupoidValued_base := (groupSchemeActionProduct G Y).X.isGroupoid
      apex := (groupSchemeActionProduct G X).X.toSchPseudofunctor
      fst := groupSchemeActionProjectionPseudofunctor G X
      snd := productActionMap G X Y φ hOver
      comm := eqToIso hSnd.symm
      isEquivalence := fun b => by
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (φ.app ⟨b⟩).toFunctor
          ((groupSchemeActionProjectionPseudofunctor G Y).app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := ((groupSchemeActionProjectionPseudofunctor G X).app ⟨b⟩).toFunctor
             snd := ((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hSnd.symm) ⟨b⟩) }))
        let Ψ : Limits.CategoricalPullback (φ.app ⟨b⟩).toFunctor
              ((groupSchemeActionProjectionPseudofunctor G Y).app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G X).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := q.snd.fst
                snd := q.fst
                iso := q.snd.iso ≪≫
                  ((Y.toBase.app ⟨b⟩).toFunctor.mapIso q.iso.symm) ≪≫
                  eqToIso (hOver_obj b q.fst) }
            map := fun φq =>
              { fst := φq.snd.fst
                snd := φq.fst
                w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (eqToIso (hFst_obj b p).symm) (Iso.refl p.snd) (hS_sub b _ _))
          (fun {p₁ p₂} φq => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · exact (Category.comp_id φq.snd).trans (Category.id_comp φq.snd).symm)
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q =>
            let eFst : (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.obj
                (Ψ.obj q)).fst ≅ q.snd.fst :=
              eqToIso (hFst_obj b (Ψ.obj q))
            let eSnd : (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.obj
                (Ψ.obj q)).snd ≅ q.snd.snd :=
              eqToIso (hSnd_obj b (Ψ.obj q)) ≪≫ q.iso
            let eProd : (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.obj
                (Ψ.obj q)) ≅ q.snd :=
              Limits.CategoricalPullback.mkIso eFst eSnd (hS_sub b _ _)
            Limits.CategoricalPullback.mkIso (Iso.refl q.fst) eProd (by
              have hcomp : ((Φ.obj (Ψ.obj q)).iso.hom : _) =
                  (eqToIso (hSnd_obj b (Ψ.obj q))).inv := by
                have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G X).X.Hom Y.X}
                    (ht : t₁ = t₂) (p),
                    ((Pseudofunctor.StrongTrans.isoApp (eqToIso ht.symm) ⟨b⟩).hom.toNatTrans.app p) =
                      (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) ht)).inv := by
                  intro t₁ t₂ ht p; subst ht; rw [Pseudofunctor.StrongTrans.isoApp_hom]; rfl
                exact aux hSnd (Ψ.obj q)
              show (φ.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom =
                (Φ.obj (Ψ.obj q)).iso.hom ≫ (eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom
              rw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
              exact (by simp : (eqToIso (hSnd_obj b (Ψ.obj q))).inv ≫
                ((eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom) = q.iso.hom).symm))
          (fun {q₁ q₂} φq => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φq.fst).trans (Category.id_comp φq.fst).symm
            · apply Limits.CategoricalPullback.hom_ext
              · exact hG_sub b _ _
              · change (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.map
                    (Ψ.map φq)).snd ≫
                    ((eqToIso (hSnd_obj b (Ψ.obj q₂))).hom ≫ q₂.iso.hom) =
                  ((eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫ q₁.iso.hom) ≫ φq.snd.snd
                have hmap : (((productActionMap G X Y φ hOver).app ⟨b⟩).toFunctor.map
                      (Ψ.map φq)).snd ≫
                    (eqToIso (hSnd_obj b (Ψ.obj q₂))).hom =
                    (eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫
                      (φ.app ⟨b⟩).toFunctor.map φq.fst := by
                  have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G X).X.Hom Y.X}
                      (ht : t₁ = t₂) {p₁ p₂} (ψ : p₁ ⟶ p₂),
                      (t₁.app ⟨b⟩).toFunctor.map ψ ≫
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
                          (t₂.app ⟨b⟩).toFunctor.map ψ := by
                    intro t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
                  exact aux hSnd (Ψ.map φq)
                rw [← Category.assoc, hmap, Category.assoc, φq.w]
                exact (Category.assoc _ _ _).symm)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact TwoCartesianSquareAt.mk sq rfl HEq.rfl HEq.rfl

/-- A nodal scheme chart for `f₁` transports along a fibrewise equivalence
`e : X₂ ⟶ X₁` with `e ≫ f₁ ≅ f₂` to a nodal scheme chart for `f₂`, with the
same base, curve and family. -/
noncomputable def NodalSchemeChart.of_equiv {X₁ X₂ S : StackInGroupoids.{0}}
    {f₁ : StackInGroupoids.Hom X₁ S} {f₂ : StackInGroupoids.Hom X₂ S}
    (e : StackInGroupoids.Hom X₂ X₁) (he : e.IsFiberwiseEquiv)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X₂.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp e f₁) f₂)
    (A : HodgeAtoms.NodalSchemeChart f₁) : HodgeAtoms.NodalSchemeChart f₂ := by
  classical
  haveI : ∀ a, (e.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).1 he a.as.unop
  let E := e.equivalenceOfIsEquivalence
  let ē : X₁.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor := E.inv
  have hUcart : IsTwoCartesian A.toCurve (schemeStackMap A.family) f₁ A.toBase :=
    ⟨A.cartesian.square, A.cartesian.apex_eq, A.cartesian.fst_heq, A.cartesian.snd_heq⟩
  have hUcart' := isTwoCartesian_swap hUcart
  let cL : (schemeStack A.curve).toSchPseudofunctor ⟶ X₁.toSchPseudofunctor := A.toCurve
  let cE : X₁.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor := ē
  let eL : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor := e
  let w : (𝟙 (schemeStack A.curve).toSchPseudofunctor ≫ cL) ≅ ((cL ≫ cE) ≫ eL) :=
    (Pseudofunctor.StrongTrans.leftUnitor cL) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor cL).symm ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cL E.counit.symm) ≪≫
      (Pseudofunctor.StrongTrans.associator cL cE eL).symm
  have hapex : IsTwoCartesian (𝟙 (schemeStack A.curve).toSchPseudofunctor)
      (A.toCurve ≫ ē) A.toCurve e := by
    let sq : TwoCartesianSquare
        (A.toCurve : (schemeStack A.curve).toSchPseudofunctor ⟶ X₁.toSchPseudofunctor)
        (e : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor) :=
      { isGroupoidValued_source := (schemeStack A.curve).isGroupoid
        isGroupoidValued_target := X₁.isGroupoid
        isGroupoidValued_base := X₂.isGroupoid
        apex := (schemeStack A.curve).toSchPseudofunctor
        fst := 𝟙 (schemeStack A.curve).toSchPseudofunctor
        snd := A.toCurve ≫ ē
        comm := w
        isEquivalence := fun b => by
          let Fb := ((A.toCurve : StackInGroupoids.Hom (schemeStack A.curve) X₁).app ⟨b⟩).toFunctor
          let Gb := (e.app ⟨b⟩).toFunctor
          let idU := ((𝟙 (schemeStack A.curve).toSchPseudofunctor :
              (schemeStack A.curve).toSchPseudofunctor ⟶
                (schemeStack A.curve).toSchPseudofunctor).app ⟨b⟩).toFunctor
          have hU : idU = 𝟭 ↑((schemeStack A.curve).toSchPseudofunctor.obj ⟨b⟩) := by
            change ((Pseudofunctor.StrongTrans.id
              (schemeStack A.curve).toSchPseudofunctor).app ⟨b⟩).toFunctor = 𝟭 _
            exact Cat.Hom.id_toFunctor
          letI : Gb.IsEquivalence :=
            inferInstanceAs ((e.app ⟨b⟩).toFunctor.IsEquivalence)
          letI : (CategoricalPullback.π₁ Fb Gb).IsEquivalence :=
            CategoricalPullback.isEquivalence_π₁ Fb Gb
          have key : ∀ Ψ : ↑((schemeStack A.curve).toSchPseudofunctor.obj ⟨b⟩) ⥤
                CategoricalPullback Fb Gb,
              Ψ ⋙ CategoricalPullback.π₁ Fb Gb = idU → Ψ.IsEquivalence := by
            intro Ψ hΨ
            letI : (Ψ ⋙ CategoricalPullback.π₁ Fb Gb).IsEquivalence := by
              rw [hΨ, hU]
              infer_instance
            exact Functor.isEquivalence_of_comp_right Ψ (CategoricalPullback.π₁ Fb Gb)
          exact key _ rfl }
    exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩
  have hpaste : IsTwoCartesian
      (𝟙 (schemeStack A.curve).toSchPseudofunctor ≫ schemeStackMap A.family)
      (A.toCurve ≫ ē) A.toBase (Pseudofunctor.StrongTrans.vcomp e f₁) :=
    isTwoCartesian_paste_left
      (top' := 𝟙 (schemeStack A.curve).toSchPseudofunctor ≫ schemeStackMap A.family)
      (bottom' := Pseudofunctor.StrongTrans.vcomp e f₁) (hcart := hUcart') (hapex := hapex)
      (htop := by rfl) (hbot := by rfl)
  let eTop : (𝟙 (schemeStack A.curve).toSchPseudofunctor ≫ schemeStackMap A.family) ≅
      schemeStackMap A.family :=
    Pseudofunctor.StrongTrans.leftUnitor (schemeStackMap A.family)
  have hpaste2 : IsTwoCartesian (schemeStackMap A.family) (A.toCurve ≫ ē) A.toBase f₂ :=
    isTwoCartesian_of_iso_top_bot
      (top := 𝟙 (schemeStack A.curve).toSchPseudofunctor ≫ schemeStackMap A.family)
      (top' := schemeStackMap A.family) (bot := Pseudofunctor.StrongTrans.vcomp e f₁)
      (bot' := f₂) eTop α hpaste
  let Q := (isTwoCartesian_swap hpaste2).choose
  obtain ⟨ha, hf2, hs2⟩ := (isTwoCartesian_swap hpaste2).choose_spec
  let A' : HodgeAtoms.NodalSchemeChart f₂ := {
    base := A.base
    baseCompact := A.baseCompact
    baseQuasiSeparated := A.baseQuasiSeparated
    curve := A.curve
    toBase := A.toBase
    toCurve := A.toCurve ≫ ē
    family := A.family
    prestable := A.prestable
    cartesian := TwoCartesianSquareAt.mk Q ha hf2 hs2 }
  exact A'

end HodgeAtoms.Stack
