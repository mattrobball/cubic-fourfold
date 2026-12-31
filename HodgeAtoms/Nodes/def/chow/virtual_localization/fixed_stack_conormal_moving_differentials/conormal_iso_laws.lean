module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_pasting_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.descent_compare
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-!
# Unit and cocycle laws for a conjugated conormal linearization
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- Precomposing a pullback-comparison equation along `m` and `r` with an isomorphism `eCon` on the
base module preserves the comparison equation. -/
private theorem conj_compare_iso {F D T : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hD : IsDeligneMumford D) (hT : IsDeligneMumford T)
    (q : StackInGroupoids.Hom D F) (m r : StackInGroupoids.Hom T D)
    (ev : m.vcomp q = r.vcomp q)
    {C N : Mod(F)} {M₁ : Mod(D)} {M₂ : Mod(T)}
    (eCon : C ≅ N)
    (u₁ u₂ : (dmModulePullback q hF hD).obj C ⟶ M₁)
    (d₁ : (dmModulePullback m hD hT).obj M₁ ⟶ M₂)
    (d₂ : (dmModulePullback r hD hT).obj M₁ ⟶ M₂)
    (hcomp : (dmModulePullbackComp m q hT hD hF).inv.app C ≫
        (dmModulePullback m hD hT).map u₁ ≫ d₁ =
      (dmModulePullbackCongr hF hT ev).hom.app C ≫
        (dmModulePullbackComp r q hT hD hF).inv.app C ≫
        (dmModulePullback r hD hT).map u₂ ≫ d₂) :
    (dmModulePullbackComp m q hT hD hF).inv.app N ≫
        (dmModulePullback m hD hT).map ((dmModulePullback q hF hD).map eCon.inv ≫ u₁) ≫ d₁ =
      (dmModulePullbackCongr hF hT ev).hom.app N ≫
        (dmModulePullbackComp r q hT hD hF).inv.app N ≫
        (dmModulePullback r hD hT).map ((dmModulePullback q hF hD).map eCon.inv ≫ u₂) ≫ d₂ := by
  have hm1 := (dmModulePullbackComp m q hT hD hF).inv.naturality eCon.inv
  have hr1 := (dmModulePullbackComp r q hT hD hF).inv.naturality eCon.inv
  have hc1 := (dmModulePullbackCongr hF hT ev).hom.naturality eCon.inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hm1 hr1
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hm1, ← reassoc_of% hr1, ← reassoc_of% hc1, hcomp]

/-- The unit law for the quotient of two base changes of conormal modules conjugated along an
isomorphism `eCon : dmConormalModule i hX hF ≅ N`, for an action that is the projection. -/
theorem twoTermUnitLaw_of_dmConormalBaseChange_iso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X') (i : StackInGroupoids.Hom F X)
    {N : Mod(F)} (eCon : dmConormalModule i hX hF ≅ N)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj N ≅
      (dmModulePullback action.smul hF hD).obj N)
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {v : StackInGroupoids.Hom F (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hv : v = action.unitMap) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (uX : StackInGroupoids.Hom X X') (cu : Cell(F, X'; v.vcomp j, i.vcomp uX))
    {o : StackInGroupoids.Hom X X} (ηp : Cell(X, X; uX.vcomp p, o)) (ηa : Cell(X, X; uX.vcomp a, o))
    (hunit : pasteSquareCells before cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηp =
      pasteSquareCells after cu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηa)
    [IsIso (dmConormalBaseChange hF hX hD hX' i p q j before)]
    [IsIso (dmConormalBaseChange hF hX hD hX' i a q j after)]
    [IsIso (dmConormalBaseChange hD hX' hF hX j uX v i cu)]
    (hlin : HEq lin.hom
      (((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i p q j before)) ≪≫
        ((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom) :
    twoTermUnitLaw S G hF action hD lin := by
  have hMapC := map_dmConormalBaseChange_quotient_eq_id hF hX hD hX' hF hX i q j p a before after
    v uX i cu (ηa ≪≫ ηp.symm)
    (cell_whisker_quotient i (pasteSquareCells before cu) (pasteSquareCells after cu) ηp ηa hunit)
  have hMapN : (dmModulePullback v hD hF).map
      (((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i p q j before)) ≪≫
        ((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom = 𝟙 _ := by
    have hθ : (((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i p q j before)) ≪≫
        ((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom =
        (dmModulePullback q hF hD).map eCon.inv ≫
          (asIso (dmConormalBaseChange hF hX hD hX' i p q j before) ≪≫
            (asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom ≫
          (dmModulePullback q hF hD).map eCon.hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    rw [hθ, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hMapC,
      Category.id_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      eCon.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  subst hv
  exact twoTermUnitLaw_of_map_eq_id hF action hD lin hs hq _ hlin hMapN

/-- The cocycle law for the quotient of two base changes of conormal modules conjugated along an
isomorphism `eCon : dmConormalModule i hX hF ≅ N`, for an action that is the projection. -/
theorem twoTermCocycleLaw_of_dmConormalBaseChange_iso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' X'' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X')
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X)
    {N : Mod(F)} (eCon : dmConormalModule i hX hF ≅ N)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj N ≅
      (dmModulePullback action.smul hF hD).obj N)
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {m b r : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hm : m = action.mulWhisker) (hb : b = action.assoc.vcomp action.actWhisker)
    (hr : r = action.faceDrop) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (i'' : StackInGroupoids.Hom (tripDom (G := G) toBase) X'')
    {mX bX rX : StackInGroupoids.Hom X'' X'}
    (cm : Cell(tripDom (G := G) toBase, X'; m.vcomp j, i''.vcomp mX))
    (cb : Cell(tripDom (G := G) toBase, X'; b.vcomp j, i''.vcomp bX))
    (cr : Cell(tripDom (G := G) toBase, X'; r.vcomp j, i''.vcomp rX))
    (e₁ : m.vcomp q = r.vcomp q) (e₂ : m.vcomp q = b.vcomp q) (e₃ : b.vcomp q = r.vcomp q)
    (η₁ : Cell(X'', X; mX.vcomp p, rX.vcomp p)) (η₂ : Cell(X'', X; mX.vcomp a, bX.vcomp a))
    (η₃ : Cell(X'', X; bX.vcomp p, rX.vcomp a))
    (hcell₁ : eqToIso (congrArg (fun k => k.vcomp i) e₁.symm) ≪≫ pasteSquareCells before cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₁ = pasteSquareCells before cr)
    (hcell₂ : eqToIso (congrArg (fun k => k.vcomp i) e₂.symm) ≪≫ pasteSquareCells after cm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₂ = pasteSquareCells after cb)
    (hcell₃ : eqToIso (congrArg (fun k => k.vcomp i) e₃.symm) ≪≫ pasteSquareCells before cb ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η₃ = pasteSquareCells after cr)
    [IsIso (dmConormalBaseChange hF hX hD hX' i p q j before)]
    [IsIso (dmConormalBaseChange hF hX hD hX' i a q j after)]
    [IsIso (dmConormalBaseChange hD hX' hT hX'' j rX r i'' cr)]
    (hlin : HEq lin.inv
      (((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i p q j before)) ≪≫
        ((dmModulePullback q hF hD).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).inv) :
    twoTermCocycleLaw S G hF action hD hT lin :=
  twoTermCocycleLaw_of_common_target hF action hD hT lin hm hb hr hs hq _ _ hlin
    (dmConormalBaseChange hD hX' hT hX'' j mX m i'' cm)
    (dmConormalBaseChange hD hX' hT hX'' j bX b i'' cb)
    (dmConormalBaseChange hD hX' hT hX'' j rX r i'' cr) e₁ e₂ e₃
    (conj_compare_iso hF hD hT q m r e₁ eCon _ _ _ _
      (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j before before i'' cm cr e₁ η₁ hcell₁))
    (conj_compare_iso hF hD hT q m b e₂ eCon _ _ _ _
      (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j after after i'' cm cb e₂ η₂ hcell₂))
    (conj_compare_iso hF hD hT q b r e₃ eCon _ _ _ _
      (dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j before after i'' cb cr e₃ η₃ hcell₃))

end HodgeAtoms
