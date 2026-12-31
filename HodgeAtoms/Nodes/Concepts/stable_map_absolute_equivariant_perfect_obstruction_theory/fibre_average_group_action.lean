module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction

import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.action
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Any split torus over `Spec R` is isomorphic as a group scheme over `Spec R` to a coordinate
split torus indexed by `ULift (Fin r)`. -/
theorem exists_coordSplitTorusOver_iso {R : Type u} [CommRing R]
    (T : Grp (Over (Spec (CommRingCat.of R)))) (hT : IsSplitTorusOver T) :
    ∃ r : ℕ, Nonempty (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r)) ≅ T) := by
  obtain ⟨I, hfin, ⟨eT⟩⟩ := hT
  have hfin_equiv : ∃ r : ℕ, Nonempty (I ≃ ULift.{u} (Fin r)) := by
    have : Finite I := hfin
    have : Fintype I := Fintype.ofFinite I
    exact ⟨Fintype.card I, ⟨(Fintype.equivFin I).trans Equiv.ulift.symm⟩⟩
  obtain ⟨r, ⟨σ⟩⟩ := hfin_equiv
  have : Finite I := hfin
  let eChar : TauCeti.SplitTorus.characterGroup I ≅
      TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)) :=
    { hom := TauCeti.FGCommGrpCat.ofHom (Finsupp.domCongr σ).toMultiplicative.toMonoidHom
      inv := TauCeti.FGCommGrpCat.ofHom (Finsupp.domCongr σ.symm).toMultiplicative.toMonoidHom
      hom_inv_id := by
        apply TauCeti.FGCommGrpCat.hom_ext
        ext x
        simp
      inv_hom_id := by
        apply TauCeti.FGCommGrpCat.hom_ext
        ext x
        simp }
  exact ⟨r, ⟨splitTorusOverSpecIso R (ULift.{u} (Fin r)) ≪≫
    (eqToIso (TauCeti.DiagonalizableGroup.schemeFunctor_obj R
      (op (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))))).symm ≪≫
    (TauCeti.DiagonalizableGroup.schemeFunctor R).mapIso eChar.op ≪≫
    eqToIso (TauCeti.DiagonalizableGroup.schemeFunctor_obj R
      (op (TauCeti.SplitTorus.characterGroup I))) ≪≫
    (splitTorusOverSpecIso R I).symm ≪≫
    eT.symm⟩⟩

/-- A group scheme isomorphism `e : G₁ ≅ G₂` over `S` intertwines the stack multiplication maps
of any two `DmStackGroupAction` records on `X` over `S`. -/
theorem groupIsoActionTransport_mulStack {S : Scheme.{u}} (G₁ G₂ : Grp (Over S))
    (e : G₁.X ≅ G₂.X) [IsMonHom e.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (t : DmStackGroupAction (G := G₁.X) X toBase)
    (a₂ : DmStackGroupAction (G := G₂.X) X toBase)
    (eSq : StackInGroupoids.Hom (gSq (G := G₁.X)) (gSq (G := G₂.X)))
    (eSq_fst : eSq.vcomp (gSqFst (G := G₂.X)) =
      (gSqFst (G := G₁.X)).vcomp (schemeStackMap e.hom.left))
    (eSq_snd : eSq.vcomp (gSqSnd (G := G₂.X)) =
      (gSqSnd (G := G₁.X)).vcomp (schemeStackMap e.hom.left)) :
    eSq.vcomp a₂.mulStack = t.mulStack.vcomp (schemeStackMap e.hom.left) := by
  let eS : StackInGroupoids.Hom (schemeStack G₁.X.left) (schemeStack G₂.X.left) :=
    schemeStackMap e.hom.left
  apply strongTrans_eq_of_pt (P := yoneda.obj G₂.X.left)
  intro V x
  let g₁ : Over.mk (x.fst.down.as ≫ G₁.X.hom) ⟶ G₁.X := Over.homMk x.fst.down.as rfl
  let g₂ : Over.mk (x.fst.down.as ≫ G₁.X.hom) ⟶ G₁.X :=
    Over.homMk x.snd.down.as (Discrete.eq_of_hom x.iso.inv)
  let z₁ : (overStack (G₁.X ⊗ G₁.X)).toSchPseudofunctor.obj (.mk (op V)) := ⟨⟨(lift g₁ g₂).left⟩⟩
  let z₂ : (overStack (G₂.X ⊗ G₂.X)).toSchPseudofunctor.obj (.mk (op V)) :=
    ⟨⟨(lift (g₁ ≫ e.hom) (g₂ ≫ e.hom)).left⟩⟩
  have z₁_fst : (lift g₁ g₂).left ≫ (fst G₁.X G₁.X).left = x.fst.down.as := by
    rw [← Over.comp_left, lift_fst]; rfl
  have z₁_snd : (lift g₁ g₂).left ≫ (snd G₁.X G₁.X).left = x.snd.down.as := by
    rw [← Over.comp_left, lift_snd]; rfl
  have z₂_fst : (lift (g₁ ≫ e.hom) (g₂ ≫ e.hom)).left ≫ (fst G₂.X G₂.X).left =
      x.fst.down.as ≫ e.hom.left := by
    rw [← Over.comp_left, lift_fst]; rfl
  have z₂_snd : (lift (g₁ ≫ e.hom) (g₂ ≫ e.hom)).left ≫ (snd G₂.X G₂.X).left =
      x.snd.down.as ≫ e.hom.left := by
    rw [← Over.comp_left, lift_snd]; rfl
  have hext : ∀ {G : Over S} (u v : (gSq (G := G)).toSchPseudofunctor.obj (.mk (op V))),
      u.fst = v.fst → u.snd = v.snd → u = v := by
    intro G u v hu hv
    cases u; cases v; cases hu; cases hv
    congr 1; exact Iso.ext Discrete.hom_eq
  have hz₁ : (t.schemeProdCompare.app (.mk (op V))).toFunctor.obj z₁ = x := by
    refine hext (G := G₁.X) _ _ ?_ ?_
    · have h1 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        t.schemeProdCompare_fst) z₁
      exact h1.trans (ULift.ext (Discrete.ext z₁_fst))
    · have h1 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        t.schemeProdCompare_snd) z₁
      exact h1.trans (ULift.ext (Discrete.ext z₁_snd))
  have hz₂ : (a₂.schemeProdCompare.app (.mk (op V))).toFunctor.obj z₂ =
      (eSq.app (.mk (op V))).toFunctor.obj x := by
    refine hext (G := G₂.X) _ _ ?_ ?_
    · have h1 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        a₂.schemeProdCompare_fst) z₂
      have h2 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        eSq_fst) x
      exact h1.trans ((ULift.ext (Discrete.ext z₂_fst)).trans h2.symm)
    · have h1 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        a₂.schemeProdCompare_snd) z₂
      have h2 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
        eSq_snd) x
      exact h1.trans ((ULift.ext (Discrete.ext z₂_snd)).trans h2.symm)
  have hm₁ : (t.mulStack.app (.mk (op V))).toFunctor.obj x =
      ((overStackMap (μ[G₁.X])).app (.mk (op V))).toFunctor.obj z₁ := by
    have h3 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
      t.mulStack_eq_monoidal) z₁
    exact (congrArg (t.mulStack.app (.mk (op V))).toFunctor.obj hz₁.symm).trans h3
  have hm₂ : (a₂.mulStack.app (.mk (op V))).toFunctor.obj ((eSq.app (.mk (op V))).toFunctor.obj x) =
      ((overStackMap (μ[G₂.X])).app (.mk (op V))).toFunctor.obj z₂ := by
    have h3 := Functor.congr_obj (congrArg (fun k => (k.app (.mk (op V))).toFunctor)
      a₂.mulStack_eq_monoidal) z₂
    exact (congrArg (a₂.mulStack.app (.mk (op V))).toFunctor.obj hz₂.symm).trans h3
  have hL : (((eSq.vcomp a₂.mulStack).app (.mk (op V))).toFunctor.obj x).down.as =
      (lift (g₁ ≫ e.hom) (g₂ ≫ e.hom) ≫ μ[G₂.X]).left :=
    congrArg (fun w : ULift.{u + 1} (Discrete (V ⟶ G₂.X.left)) => w.down.as) hm₂
  have hR : (((t.mulStack.vcomp eS).app (.mk (op V))).toFunctor.obj x).down.as =
      (lift g₁ g₂ ≫ μ[G₁.X] ≫ e.hom).left := by
    have h1 := congrArg (fun w => ((eS.app (.mk (op V))).toFunctor.obj w).down.as) hm₁
    exact h1.trans (by simp only [eS, overStackMap, Over.comp_left]; rfl)
  change (((eSq.vcomp a₂.mulStack).app (.mk (op V))).toFunctor.obj x).down.as =
    (((t.mulStack.vcomp eS).app (.mk (op V))).toFunctor.obj x).down.as
  rw [hL, hR]
  have hl : lift (g₁ ≫ e.hom) (g₂ ≫ e.hom) = lift g₁ g₂ ≫ (e.hom ⊗ₘ e.hom) := by
    ext <;> simp
  rw [hl, Category.assoc, ← IsMonHom.mul_hom e.hom]

/-- Pulling back a `DmStackGroupAction` along an isomorphism of group schemes `gIso : G₁ ≅ G₂`
produces an action of `G₁` reusing the group-multiplication data of a reference action `t`,
together with strict inverse product maps `h, hInv` and a triple-product map `hh` strictly
intertwining all action-groupoid faces. -/
theorem exists_groupIsoActionTransport {S : Scheme.{u}} (G₁ G₂ : Grp (Over S))
    (gIso : G₁ ≅ G₂)
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (t : DmStackGroupAction (G := G₁.X) X toBase)
    (a₂ : DmStackGroupAction (G := G₂.X) X toBase) :
    ∃ (a₁ : DmStackGroupAction (G := G₁.X) X toBase)
      (h : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X
        (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X)
      (hInv : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X ⟨X, toBase⟩).X
        (groupSchemeActionProduct G₁.X ⟨X, toBase⟩).X)
      (hh : StackInGroupoids.Hom (tripDom (G := G₁.X) toBase)
        (tripDom (G := G₂.X) toBase)),
      a₁.mulStack = t.mulStack ∧
      h.vcomp hInv = Pseudofunctor.StrongTrans.id _ ∧
      hInv.vcomp h = Pseudofunctor.StrongTrans.id _ ∧
      h.vcomp (groupSchemeActionProjectionPseudofunctor G₂.X ⟨X, toBase⟩) =
        groupSchemeActionProjectionPseudofunctor G₁.X ⟨X, toBase⟩ ∧
      h.vcomp a₂.smul = a₁.smul ∧
      a₁.unitMap.vcomp h = a₂.unitMap ∧
      a₁.faceDrop.vcomp h = hh.vcomp a₂.faceDrop ∧
      a₁.mulWhisker.vcomp h = hh.vcomp a₂.mulWhisker ∧
      (a₁.assoc.vcomp a₁.actWhisker).vcomp h = hh.vcomp (a₂.assoc.vcomp a₂.actWhisker) := by
  have cassoc : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a.vcomp b).vcomp c = a.vcomp (b.vcomp c) :=
    fun a b c => @Category.assoc StackInGroupoids.{u} stackInGroupoidsCategory _ _ _ _ a b c
  have id_vcomp : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor).vcomp f = f :=
    fun f => @Category.id_comp StackInGroupoids.{u} stackInGroupoidsCategory _ _ f
  have vcomp_id : ∀ {A B : StackInGroupoids.{u}} (f : StackInGroupoids.Hom A B),
      f.vcomp (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) = f :=
    fun f => @Category.comp_id StackInGroupoids.{u} stackInGroupoidsCategory _ _ f
  let M : StackOver S := ⟨X, toBase⟩
  let f : G₁.X ⟶ G₂.X := gIso.hom.hom.hom
  let g : G₂.X ⟶ G₁.X := gIso.inv.hom.hom
  let pr₁ : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X M).X X :=
    groupSchemeActionProjectionPseudofunctor G₁.X M
  let pr₂ : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X M).X X :=
    groupSchemeActionProjectionPseudofunctor G₂.X M
  let h : StackInGroupoids.Hom (groupSchemeActionProduct G₁.X M).X
      (groupSchemeActionProduct G₂.X M).X :=
    groupSchemeActionProductChangeGroup f M
  let hInv : StackInGroupoids.Hom (groupSchemeActionProduct G₂.X M).X
      (groupSchemeActionProduct G₁.X M).X :=
    groupSchemeActionProductChangeGroup g M
  have h_fst : h.vcomp (actFst (G := G₂.X) toBase) =
      (actFst (G := G₁.X) toBase).vcomp (schemeStackMap f.left) :=
    groupSchemeActionProductChangeGroup_fst f M
  have h_snd : h.vcomp pr₂ = pr₁ := groupSchemeActionProductChangeGroup_snd f M
  have hInv_fst : hInv.vcomp (actFst (G := G₁.X) toBase) =
      (actFst (G := G₂.X) toBase).vcomp (schemeStackMap g.left) :=
    groupSchemeActionProductChangeGroup_fst g M
  have hInv_snd : hInv.vcomp pr₁ = pr₂ := groupSchemeActionProductChangeGroup_snd g M
  have hf_g : f ≫ g = 𝟙 G₁.X := ((Grp.forget (Over S)).mapIso gIso).hom_inv_id
  have hg_f : g ≫ f = 𝟙 G₂.X := ((Grp.forget (Over S)).mapIso gIso).inv_hom_id
  have h_hInv : h.vcomp hInv = Pseudofunctor.StrongTrans.id _ := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · rw [cassoc h hInv (actFst (G := G₁.X) toBase), hInv_fst,
        ← cassoc h (actFst (G := G₂.X) toBase), h_fst,
        cassoc (actFst (G := G₁.X) toBase), ← schemeStackMap_comp_eq,
        ← Over.comp_left, hf_g, Over.id_left, schemeStackMap_id_eq, vcomp_id, id_vcomp]
    · exact (cassoc h hInv pr₁).trans ((congrArg h.vcomp hInv_snd).trans (h_snd.trans (id_vcomp pr₁).symm))
  have hInv_h : hInv.vcomp h = Pseudofunctor.StrongTrans.id _ := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · rw [cassoc hInv h (actFst (G := G₂.X) toBase), h_fst,
        ← cassoc hInv (actFst (G := G₁.X) toBase), hInv_fst,
        cassoc (actFst (G := G₂.X) toBase), ← schemeStackMap_comp_eq,
        ← Over.comp_left, hg_f, Over.id_left, schemeStackMap_id_eq, vcomp_id, id_vcomp]
    · exact (cassoc hInv h pr₂).trans ((congrArg hInv.vcomp h_snd).trans (hInv_snd.trans (id_vcomp pr₂).symm))
  obtain ⟨a₁, hh, h_smul, h_unit, h_mulWhisker, h_actWhisker, h_faceDrop⟩ :=
    exists_restrictedDmStackGroupAction gIso.hom a₂
  have hmul : a₁.mulStack = t.mulStack := by
    have : IsMonHom (Iso.refl G₁.X).hom := show IsMonHom (𝟙 G₁.X) from inferInstance
    have hid_eq : schemeStackMap (Iso.refl G₁.X).hom.left =
        Pseudofunctor.StrongTrans.id (schemeStack G₁.X.left).toSchPseudofunctor :=
      schemeStackMap_id_eq
    have hmul' := groupIsoActionTransport_mulStack G₁ G₁ (Iso.refl G₁.X) t a₁
      (Pseudofunctor.StrongTrans.id (gSq (G := G₁.X)).toSchPseudofunctor)
      (by rw [id_vcomp, hid_eq, vcomp_id])
      (by rw [id_vcomp, hid_eq, vcomp_id])
    rw [id_vcomp, hid_eq, vcomp_id] at hmul'
    exact hmul'
  exact ⟨a₁, h, hInv, hh, hmul, h_hInv, hInv_h, h_snd, h_smul.symm, h_unit, h_faceDrop,
    h_mulWhisker, h_actWhisker⟩

end HodgeAtoms
