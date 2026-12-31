module

public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.section_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.cech_rigidity.orbit
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] CategoryTheory.uliftCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Two cells on the kernel pair of a split torus torsor agree if they agree on
a section of its first projection. -/
theorem torsor_cell_eq_of_diagonal
    {E B : Over Sₖ} [ModObj (Tgrp).X E] (π : E ⟶ B) [IsFppfGTorsor (G := (Tgrp).X) π]
    {Z : StackInGroupoids.{0}} (z : StackInGroupoids.Hom Z (schemeStack B.left))
    {Y : StackOver Sₖ} (hY : IsDeligneMumford Y.X)
    (hs : dmFiniteTypeProperStacks.IsSeparatedStack Y) :
    let P := twoFibreProductStack z (schemeStackMap π.left)
    let q : StackInGroupoids.Hom P Z := TauCeti.Stack.twoFiberProduct.fst.{1, 0} z (schemeStackMap π.left)
    let R := twoFibreProductStack q q
    ∀ (u v : StackInGroupoids.Hom R Y.X)
      (α β : @Iso (R.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory u v)
      (d : StackInGroupoids.Hom P R)
      (_ : d.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} q q) =
        Pseudofunctor.StrongTrans.id P.toSchPseudofunctor),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d β → α = β := by
  intro P q R u v α β d hd he
  let G := (Tgrp).X
  let a : StackInGroupoids.Hom P (schemeStack E.left) :=
    (d.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} q q)).vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{1,0} z (schemeStackMap π.left))
  have fst_d (V) (x : P.toSchPseudofunctor.obj V) : ((d.app V).toFunctor.obj x).fst = x :=
    congrArg (fun l : StackInGroupoids.Hom P P => (l.app V).toFunctor.obj x) hd
  have coord (V) (x : R.toSchPseudofunctor.obj V) :
      x.snd.snd.down.as ≫ π.left = (((q.vcomp z).app V).toFunctor.obj x.fst).down.as :=
    (Discrete.eq_of_hom x.snd.iso.inv).trans
      (Discrete.eq_of_hom ((z.app V).toFunctor.map x.iso.inv))
  have ha : a.vcomp (schemeStackMap π.left) = q.vcomp z := by
    apply strongTrans_eq_of_pt (P := yoneda.obj B.left)
    intro V x
    have h := coord _ ((d.app _).toFunctor.obj x)
    rw [fst_d] at h
    exact h
  let t := a.vcomp (schemeStackMap E.hom)
  let W := (groupSchemeActionProduct G ⟨P, t⟩).X
  obtain ⟨L, hL⟩ := torsor_translate_overlap (G := G) π z a ha
  let unit := t.vcomp (schemeStackMap η[G].left)
  have hc : unit.vcomp (schemeStackMap G.hom) =
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor).vcomp t := by
    apply strongTrans_eq_of_pt (P := yoneda.obj Sₖ)
    intro V x
    change ((((t.app _).toFunctor.obj x).down.as ≫ η[G].left) ≫ G.hom) = _
    rw [Category.assoc, Over.w]
    exact Category.comp_id _
  let w : StackInGroupoids.Hom P W := TauCeti.Stack.twoFiberProduct.lift.{1,0}
    (schemeStackMap G.hom) t unit (Pseudofunctor.StrongTrans.id _) (eqToIso hc)
  have transport (V) (x y : R.toSchPseudofunctor.obj V) (i : x ≅ y)
      (h : ((α.hom.as.app V).toNatTrans.app x) = ((β.hom.as.app V).toNatTrans.app x)) :
      ((α.hom.as.app V).toNatTrans.app y) = ((β.hom.as.app V).toNatTrans.app y) := by
    apply (cancel_epi ((u.app V).toFunctor.map i.hom)).mp
    rw [(α.hom.as.app V).toNatTrans.naturality i.hom,
      (β.hom.as.app V).toNatTrans.naturality i.hom, h]
  have agree : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) L α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) L β := by
    refine splitTorus_cell_eq_of_section (k := k) (r := r) (toBase := t) w
      (twoFiberProductLift_fst _ _ _ _ (eqToIso hc))
      (twoFiberProductLift_snd _ _ _ _ (eqToIso hc)) hY hs _ _ ?_
    apply strongTrans_iso_ext
    intro V x
    let y := (w.app V).toFunctor.obj x
    let A := Over.mk (((a.app V).toFunctor.obj x).down.as ≫ E.hom)
    let e : A ⟶ E := Over.homMk (((a.app V).toFunctor.obj x).down.as) rfl
    let g : A ⟶ G := 1
    have hy := (hL V y).2 (lift g e).left (congrArg Over.Hom.left (lift_fst g e))
      (congrArg Over.Hom.left (lift_snd g e))
    have hu : (lift g e).left ≫ γ[G,E].left = e.left := congrArg Over.Hom.left (one_smul (A ⟶ G) e)
    obtain ⟨i⟩ := torsor_overlap_iso π z V ((d.app V).toFunctor.obj x) ((L.app V).toFunctor.obj y)
      ((fst_d V x).trans (hL V y).1.symm) (hy.trans hu).symm
    exact transport V _ _ i (congrArg (fun c => (c.hom.as.app V).toNatTrans.app x) he)
  apply strongTrans_iso_ext
  intro V x
  let e := ((a.app V).toFunctor.obj x.fst).down.as
  have heq : x.snd.snd.down.as ≫ π.left = e ≫ π.left :=
    (coord V x).trans (congrArg (fun l : StackInGroupoids.Hom P (schemeStack B.left) =>
      ((l.app V).toFunctor.obj x.fst).down.as) ha.symm)
  let h := (inferInstance : IsFppfGTorsor (G := G) π)
  let σ := fppfTorsorMap π h.actOver
  let m := pullback.lift _ _ heq
  let l := m ≫ inv σ
  have recover : l ≫ σ = m := by simp [l]
  have h₁ : l ≫ γ[G,E].left = x.snd.snd.down.as := by
    have ht : σ ≫ pullback.fst π.left π.left = γ[G,E].left := pullback.lift_fst _ _ _
    rw [← ht, ← Category.assoc, recover]
    exact pullback.lift_fst _ _ _
  have h₂ : l ≫ (snd G E).left = e := by
    have ht : σ ≫ pullback.snd π.left π.left = (snd G E).left := pullback.lift_snd _ _ _
    rw [← ht, ← Category.assoc, recover]
    exact pullback.lift_snd _ _ _
  have hb : (l ≫ (fst G E).left) ≫ G.hom = e ≫ E.hom := by
    rw [← h₂, Category.assoc l (fst G E).left, Category.assoc l (snd G E).left, Over.w, Over.w]
  let y : W.toSchPseudofunctor.obj V :=
    ⟨⟨⟨l ≫ (fst G E).left⟩⟩, x.fst, eqToIso (ULift.ext (Discrete.ext hb))⟩
  obtain ⟨i⟩ := torsor_overlap_iso π z V ((L.app V).toFunctor.obj y) x (hL V y).1
    (((hL V y).2 l rfl h₂).trans h₁)
  exact transport V _ _ i (congrArg (fun c => (c.hom.as.app V).toNatTrans.app y) agree)

end HodgeAtoms
