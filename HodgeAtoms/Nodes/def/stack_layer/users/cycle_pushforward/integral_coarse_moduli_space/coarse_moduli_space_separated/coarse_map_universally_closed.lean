module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_atlas_saturated_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

/-!
# Universal closedness of the coarse moduli space map

For a separated finite-type Deligne–Mumford stack `Y` over a scheme `B` and a coarse moduli space
`(M, π)` of `Y`, the coarse map `π : Y ⟶ M` is universally closed for base changes along morphisms
from schemes `h_T ⟶ M` (Keel–Mori, Stacks Project Theorem 106.13.9, Tag 0DUT).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `Y` be a Deligne–Mumford stack, separated and of finite type over a scheme `B`, and let
`(M, π)` be a coarse moduli space of `Y`. Then for every scheme `T` and every morphism
`t : h_T ⟶ M`, the continuous map on point spaces `|Y ×_M h_T| → |h_T|` induced by the second
projection `TauCeti.Stack.twoFiberProduct.snd π t` is a closed map. -/
@[blueprint "coarse_map_universally_closed"]
theorem coarseMap_universallyClosed {B : Scheme.{u}} (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace M)) :
    @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π t))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (Classical.choose (stackPoints_map_continuous
        (X := twoFibreProductStack π t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))) := by
  classical
  open Opposite Limits in
  have _ := hFT
  -- Basic helpers for discrete presheaf stacks and field spectra.
  have discSub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op S⟩) (f g : x ⟶ y), f = g := by
    intro F S x y f g; cases f; cases g; congr
  let mk : ∀ {F : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, F.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨d⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have mkMod : ∀ {X : StackInGroupoids.{u}} {A : AlgSpace.{u}}
      {α β : StackInGroupoids.Hom X (ofAlgSpace A)},
      (∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
        pt A.obj ((α.app ⟨op S⟩).toFunctor.obj x) = pt A.obj ((β.app ⟨op S⟩).toFunctor.obj x)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification α β) := by
    intro X A α β hpt
    refine ⟨{
      app := fun d => Cat.Hom₂.ofNatTrans
        { app := fun x => homOfEq A.obj (hpt d.as.unop x)
          naturality := fun _ _ _ => discSub A.obj d.as.unop _ _ _ _ }
      naturality := fun {a b} f => by
        ext x
        exact discSub A.obj b.as.unop _ _ _ _ }⟩
  have hFieldSub : ∀ {S : Scheme.{u}} (_ : IsSpecOfField S), Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  -- Step 1: Obtain an étale surjective atlas `p : h_U ⟶ Y`.
  obtain ⟨U_sch, p_left, hp_et, hp_surj⟩ := hDM.exists_etale_atlas
  let p_U : yoneda.obj U_sch ⟶ M.obj := homOfStrongTrans (p_left.vcomp π)
  have hpU_pt : ∀ (W : Scheme.{u}) (u : W ⟶ U_sch),
      p_U.app (op W) u =
        pt M.obj ((π.app ⟨op W⟩).toFunctor.obj ((p_left.app ⟨op W⟩).toFunctor.obj (mk u))) :=
    fun _ _ => rfl
  -- Step 2: Set up the evaluation homeomorphism `evT : StackPoints (schemeStack T) → T`.
  let evT : StackPoints (schemeStack T) → T :=
    Quot.lift (fun a =>
        (pt (yoneda.obj T) a.x).base (Classical.choice (hFieldSub a.isSpecOfField).2)) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      let l : L := Classical.choice (hFieldSub hL).2
      have hi : i l = Classical.choice (hFieldSub a.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub a.isSpecOfField).1 _ _
      have hj : j l = Classical.choice (hFieldSub b.isSpecOfField).2 :=
        @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
      have hij : i ≫ pt (yoneda.obj T) a.x = j ≫ pt (yoneda.obj T) b.x := by
        have h1 := (pt_map (yoneda.obj T) i a.x).symm
        have h2 := hom_eq (yoneda.obj T) e.hom
        have h3 := (pt_map (yoneda.obj T) j b.x).symm
        exact h1.symm.trans (h2.trans h3)
      have heq : (i ≫ pt (yoneda.obj T) a.x).base l = (j ≫ pt (yoneda.obj T) b.x).base l :=
        congrArg (fun (k : L ⟶ T) => k.base l) hij
      rw [← hi, ← hj]
      exact heq)
  have hevT_app : ∀ (S : Scheme.{u}) (hS : IsSpecOfField S)
      (x : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) (s : S),
      evT (Quot.mk _ ⟨S, hS, x⟩) = (pt (yoneda.obj T) x).base s := by
    intro S hS x s
    have hs : Classical.choice (hFieldSub hS).2 = s := @Subsingleton.elim _ (hFieldSub hS).1 _ _
    exact congrArg (pt (yoneda.obj T) x).base hs
  have hevT_cont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      inferInstance evT := by
    change @Continuous _ _ (StackPoints.instTopologicalSpace (schemeStack T)) inferInstance evT
    refine continuous_iSup_dom.2 fun S => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    let u' : S ⟶ T := yoneda.preimage (homOfStrongTrans u)
    have hu' : yoneda.map u' = homOfStrongTrans u := yoneda.map_preimage _
    have hfun : evT ∘ StackPoints.ofScheme u = u' := by
      funext s
      let K := Spec (S.residueField s)
      let hK : IsSpecOfField K := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let pt0 : K := Classical.choice (hFieldSub hK).2
      change evT (Quot.mk _ ⟨K, hK,
        ((schemeStack T).toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S)))⟩) = u' s
      rw [hevT_app K hK _ pt0]
      have hmap : pt (yoneda.obj T)
            (((schemeStack T).toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S)))) =
          S.fromSpecResidueField s ≫ u' := by
        have h1 : pt (yoneda.obj T)
              (((schemeStack T).toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S)))) =
            S.fromSpecResidueField s ≫
              pt (yoneda.obj T) ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S))) :=
          (pt_map (yoneda.obj T) (S.fromSpecResidueField s)
            ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S)))).symm
        have h2 : pt (yoneda.obj T) ((u.app ⟨op S⟩).toFunctor.obj (mk (F := yoneda.obj S) (𝟙 S))) =
            u' := by
          have h := congrArg (fun (α : yoneda.obj S ⟶ yoneda.obj T) => α.app (op S) (𝟙 S)) hu'
          exact h.symm.trans (Category.id_comp u')
        exact h1.trans (congrArg (S.fromSpecResidueField s ≫ ·) h2)
      rw [hmap]
      change u' (S.fromSpecResidueField s pt0) = u' s
      rw [Scheme.fromSpecResidueField_apply]
    rw [hfun]
    exact u'.continuous
  have hofSch_evT : ∀ p' : StackPoints (schemeStack T),
      StackPoints.ofScheme (𝟙 (schemeStack T)) (evT p') = p' := by
    intro p'
    induction p' using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, x⟩
      let s₀ : S := Classical.choice (hFieldSub hS).2
      let m : S ⟶ T := pt (yoneda.obj T) x
      let x₀ : T := m s₀
      have hev : evT (Quot.mk _ ⟨S, hS, x⟩) = x₀ := hevT_app S hS x s₀
      rw [hev]
      let L := Spec (S.residueField s₀)
      let hL : IsSpecOfField L := ⟨S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let i : L ⟶ Spec (T.residueField x₀) := Spec.map (m.residueFieldMap s₀)
      let j : L ⟶ S := S.fromSpecResidueField s₀
      refine Quot.sound ⟨L, hL, i, j, ⟨?_⟩⟩
      have hcomm : i ≫ T.fromSpecResidueField x₀ = j ≫ m :=
        m.SpecMap_residueFieldMap_fromSpecResidueField s₀
      let idT : StackInGroupoids.Hom (schemeStack T) (schemeStack T) := 𝟙 (schemeStack T)
      have hl : pt (yoneda.obj T)
            (((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map
                  (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
                ((idT.app ⟨op T⟩).toFunctor.obj
                  (mk (F := yoneda.obj T) (𝟙 T))))) =
          i ≫ T.fromSpecResidueField x₀ := by
        have h1 : pt (yoneda.obj T)
              (((schemeStack T).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map
                    (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
                  ((idT.app ⟨op T⟩).toFunctor.obj
                    (mk (F := yoneda.obj T) (𝟙 T))))) =
            i ≫ pt (yoneda.obj T)
              (((schemeStack T).toSchPseudofunctor.map
                  (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
                ((idT.app ⟨op T⟩).toFunctor.obj
                  (mk (F := yoneda.obj T) (𝟙 T)))) :=
          pt_map (yoneda.obj T) i
            (((schemeStack T).toSchPseudofunctor.map (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
              ((idT.app ⟨op T⟩).toFunctor.obj (mk (F := yoneda.obj T) (𝟙 T))))
        have h2 : pt (yoneda.obj T)
              (((schemeStack T).toSchPseudofunctor.map
                  (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
                ((idT.app ⟨op T⟩).toFunctor.obj
                  (mk (F := yoneda.obj T) (𝟙 T)))) =
            T.fromSpecResidueField x₀ := by
          have hm : pt (yoneda.obj T)
                (((schemeStack T).toSchPseudofunctor.map
                    (T.fromSpecResidueField x₀).op.toLoc).toFunctor.obj
                  (mk (F := yoneda.obj T) (𝟙 T))) =
              T.fromSpecResidueField x₀ ≫ 𝟙 T :=
            (pt_map (yoneda.obj T) (T.fromSpecResidueField x₀) (mk (F := yoneda.obj T) (𝟙 T))).symm
          exact hm.trans (Category.comp_id (T.fromSpecResidueField x₀))
        exact h1.trans (congrArg (i ≫ ·) h2)
      have hr : pt (yoneda.obj T)
            (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x) =
          j ≫ m := (pt_map (yoneda.obj T) j x).symm
      exact ⟨homOfEq (yoneda.obj T) (hl.trans (hcomm.trans hr.symm)),
        homOfEq (yoneda.obj T) (hr.trans (hcomm.symm.trans hl.symm)),
        discSub (yoneda.obj T) L _ _ _ _, discSub (yoneda.obj T) L _ _ _ _⟩
  -- Step 3: Form the scheme fiber product `P = U ×_M T` and lift `liftP : schemeStack P ⟶ Y ×_M T`.
  let fT := Classical.choose (stackPoints_map_continuous
    (X := twoFibreProductStack π t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))
  have hfT_spec := Classical.choose_spec (stackPoints_map_continuous
    (X := twoFibreProductStack π t) (Y := schemeStack T)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))
  let t_hom : yoneda.obj T ⟶ M.obj := homOfStrongTrans t
  have ht_pt : ∀ (S : Scheme.{u}) (x : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩),
      pt M.obj ((t.app ⟨op S⟩).toFunctor.obj x) = t_hom.app (op S) (pt (yoneda.obj T) x) := by
    intro S x
    cases x with
    | up x' =>
      cases x' with
      | mk s' => rfl
  obtain ⟨P, pT, pU_y, hpb_y⟩ :=
    (M.property.representableDiagonal.relativelyRepresentable p_U) t_hom
  let pU : P ⟶ U_sch := yoneda.preimage pU_y
  have hpU_y : yoneda.map pU = pU_y := yoneda.map_preimage pU_y
  have hpb : IsPullback (yoneda.map pU) (yoneda.map pT) p_U t_hom := by
    rw [hpU_y]; exact hpb_y
  let vf_P : StackInGroupoids.Hom (schemeStack P) Y.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pU)).vcomp p_left
  let tb_P : StackInGroupoids.Hom (schemeStack P) (schemeStack T) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map pT)
  have hP_pt : ∀ (D : Scheme.{u}) (z : (schemeStack P).toSchPseudofunctor.obj ⟨op D⟩),
      pt M.obj ((π.app ⟨op D⟩).toFunctor.obj ((vf_P.app ⟨op D⟩).toFunctor.obj z)) =
        pt M.obj ((t.app ⟨op D⟩).toFunctor.obj ((tb_P.app ⟨op D⟩).toFunctor.obj z)) := by
    intro D z
    let d : D ⟶ P := pt (yoneda.obj P) z
    have hz_mk : z = mk (F := yoneda.obj P) d := by
      cases z with | up z' => cases z' with | mk d' => rfl
    rw [hz_mk, ht_pt]
    change p_U.app (op D) (d ≫ pU) = t_hom.app (op D) (d ≫ pT)
    exact congrArg (fun (α : yoneda.obj P ⟶ M.obj) => α.app (op D) d) hpb.w
  let liftPApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (schemeStack P).toSchPseudofunctor.obj b ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).obj b :=
    { obj := fun z =>
        ⟨(vf_P.app b).toFunctor.obj z, (tb_P.app b).toFunctor.obj z,
          ⟨homOfEq M.obj (hP_pt b.as.unop z), homOfEq M.obj (hP_pt b.as.unop z).symm,
            discSub M.obj b.as.unop _ _ _ _, discSub M.obj b.as.unop _ _ _ _⟩⟩
      map := fun k =>
        ⟨(vf_P.app b).toFunctor.map k, (tb_P.app b).toFunctor.map k,
          discSub M.obj b.as.unop _ _ _ _⟩
      map_id := fun z => CategoricalPullback.hom_ext
        ((vf_P.app b).toFunctor.map_id z) ((tb_P.app b).toFunctor.map_id z)
      map_comp := fun k₁ k₂ => CategoricalPullback.hom_ext
        ((vf_P.app b).toFunctor.map_comp k₁ k₂) ((tb_P.app b).toFunctor.map_comp k₁ k₂) }
  let liftPNat {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : a ⟶ b) :
      ((schemeStack P).toSchPseudofunctor.map u).toFunctor ⋙ liftPApp b ≅
        liftPApp a ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map u).toFunctor :=
    NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (vf_P.naturality u)).app z)
        ((Cat.Hom.toNatIso (tb_P.naturality u)).app z)
        (discSub M.obj b.as.unop _ _ _ _))
      (fun {z z'} k => by
        apply CategoricalPullback.hom_ext
        · exact (vf_P.naturality u).hom.toNatTrans.naturality k
        · exact (tb_P.naturality u).hom.toNatTrans.naturality k)
  let liftP : StackInGroupoids.Hom (schemeStack P) (twoFibreProductStack π t) :=
    { app := fun b => (liftPApp b).toCatHom
      naturality := fun u => Cat.Hom.isoMk (liftPNat u)
      naturality_naturality := fun {a b u₁ u₂} η => by
        obtain rfl : u₁ = u₂ := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        simp only [PrelaxFunctor.map₂_id]
        ext z
        apply CategoricalPullback.hom_ext
        · change (vf_P.app b).toFunctor.map (𝟙 _) ≫ (vf_P.naturality u₁).hom.toNatTrans.app z =
            (vf_P.naturality u₁).hom.toNatTrans.app z ≫ 𝟙 _
          simp
        · exact discSub (yoneda.obj T) b.as.unop _ _ _ _
      naturality_id := fun a => by
        ext z
        have hvf := congrArg (fun τ => τ.toNatTrans.app z) (vf_P.naturality_id a)
        apply CategoricalPullback.hom_ext
        · exact (congrArg ((vf_P.naturality (𝟙 a)).hom.toNatTrans.app z ≫ ·)
            (twoFibreProductMapId_app.{u, u + 1} π t a.as ((liftPApp a).obj z)).1).trans hvf
        · exact discSub (yoneda.obj T) a.as.unop _ _ _ _
      naturality_comp := fun {a b c} u₁ u₂ => by
        ext z
        have hvf := congrArg (fun τ => τ.toNatTrans.app z) (vf_P.naturality_comp u₁ u₂)
        apply CategoricalPullback.hom_ext
        · exact (congrArg ((vf_P.naturality (u₁ ≫ u₂)).hom.toNatTrans.app z ≫ ·)
            (twoFibreProductMapComp_app.{u, u + 1} π t u₁.as u₂.as ((liftPApp a).obj z)).1).trans hvf
        · exact discSub (yoneda.obj T) c.as.unop _ _ _ _ }
  -- Helper: for any field-valued point `z : L ⟶ P`, `StackPoints.ofScheme liftP (z ptL)` equals
  -- the stack point `[L, liftP(z)]`.
  have hofSch_liftP : ∀ (L : Scheme.{u}) (hL : IsSpecOfField L) (z : L ⟶ P) (ptL : L),
      StackPoints.ofScheme liftP (z.base ptL) =
        Quot.mk _ ⟨L, hL, (liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z)⟩ := by
    intro L hL z ptL
    let x := z.base ptL
    let L_x := Spec (P.residueField x)
    let c_x : L_x ⟶ P := P.fromSpecResidueField x
    let L' := Spec (L.residueField ptL)
    let hL' : IsSpecOfField L' := ⟨L.residueField ptL, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let r_L : L' ⟶ L := L.fromSpecResidueField ptL
    let r_x : L' ⟶ L_x := Spec.map (z.residueFieldMap ptL)
    have hr_comm : r_x ≫ c_x = r_L ≫ z := z.SpecMap_residueFieldMap_fromSpecResidueField ptL
    refine Quot.sound ⟨L', hL', r_x, r_L, ⟨?_⟩⟩
    let m₁ : L' ⟶ P := r_L ≫ z
    have hOp : c_x.op.toLoc ≫ r_x.op.toLoc = m₁.op.toLoc := by
      have h1 : (r_x ≫ c_x).op.toLoc = m₁.op.toLoc := by rw [hr_comm]
      exact h1
    have hfst_L : ((schemeStack P).toSchPseudofunctor.map m₁.op.toLoc).toFunctor.obj
          (mk (F := yoneda.obj P) (𝟙 P)) =
        ((schemeStack P).toSchPseudofunctor.map r_L.op.toLoc).toFunctor.obj
          (mk (F := yoneda.obj P) z) := by
      apply pt_injective (P := yoneda.obj P)
      exact ((pt_map (yoneda.obj P) m₁ (mk (𝟙 P))).symm.trans (Category.comp_id m₁)).trans
        (pt_map (yoneda.obj P) r_L (mk z))
    let e_fst :
        ((((twoFibreProductStack π t).toSchPseudofunctor.map r_x.op.toLoc).toFunctor.obj
          (((twoFibreProductStack π t).toSchPseudofunctor.map c_x.op.toLoc).toFunctor.obj
            ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))))).fst) ≅
        ((((twoFibreProductStack π t).toSchPseudofunctor.map r_L.op.toLoc).toFunctor.obj
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z))).fst) :=
      (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapComp c_x.op.toLoc r_x.op.toLoc)).symm.app _ ≪≫
      eqToIso (by rw [hOp]; rfl) ≪≫
      (Cat.Hom.toNatIso (vf_P.naturality m₁.op.toLoc)).symm.app (mk (𝟙 P)) ≪≫
      (vf_P.app ⟨op L'⟩).toFunctor.mapIso (eqToIso hfst_L) ≪≫
      (Cat.Hom.toNatIso (vf_P.naturality r_L.op.toLoc)).app (mk z)
    have hsnd_eq : pt (yoneda.obj T)
          ((((twoFibreProductStack π t).toSchPseudofunctor.map r_x.op.toLoc).toFunctor.obj
            (((twoFibreProductStack π t).toSchPseudofunctor.map c_x.op.toLoc).toFunctor.obj
              ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))))).snd) =
        pt (yoneda.obj T)
          ((((twoFibreProductStack π t).toSchPseudofunctor.map r_L.op.toLoc).toFunctor.obj
            ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z))).snd) := by
      have ha := (pt_map (yoneda.obj T) r_x
        (((twoFibreProductStack π t).toSchPseudofunctor.map c_x.op.toLoc).toFunctor.obj
          ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P)))).snd).symm
      have hb := (pt_map (yoneda.obj T) c_x
        ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))).snd).symm
      have hc := (pt_map (yoneda.obj T) r_L
        ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z)).snd).symm
      have hl : pt (yoneda.obj T)
            ((((twoFibreProductStack π t).toSchPseudofunctor.map r_x.op.toLoc).toFunctor.obj
              (((twoFibreProductStack π t).toSchPseudofunctor.map c_x.op.toLoc).toFunctor.obj
                ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))))).snd) =
          (r_x ≫ c_x) ≫ pT :=
        ha.trans ((congrArg (r_x ≫ ·) (hb.trans (by
          change c_x ≫ (𝟙 P ≫ pT) = c_x ≫ pT
          rw [Category.id_comp]))).trans (Category.assoc r_x c_x pT).symm)
      have hr : pt (yoneda.obj T)
            ((((twoFibreProductStack π t).toSchPseudofunctor.map r_L.op.toLoc).toFunctor.obj
              ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z))).snd) =
          (r_L ≫ z) ≫ pT :=
        hc.trans (Category.assoc r_L z pT).symm
      rw [hl, hr, hr_comm]
    let e_snd :
        ((((twoFibreProductStack π t).toSchPseudofunctor.map r_x.op.toLoc).toFunctor.obj
          (((twoFibreProductStack π t).toSchPseudofunctor.map c_x.op.toLoc).toFunctor.obj
            ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))))).snd) ≅
        ((((twoFibreProductStack π t).toSchPseudofunctor.map r_L.op.toLoc).toFunctor.obj
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z))).snd) :=
      ⟨homOfEq (yoneda.obj T) hsnd_eq, homOfEq (yoneda.obj T) hsnd_eq.symm,
        discSub (yoneda.obj T) L' _ _ _ _, discSub (yoneda.obj T) L' _ _ _ _⟩
    exact CategoricalPullback.mkIso e_fst e_snd (discSub M.obj L' _ _ _ _)
  -- Step 6: Prove `IsClosed (fT '' C)` for every closed `C ⊆ StackPoints (twoFibreProductStack π t)`.
  intro C hC
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack π t)) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π t)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  let S_T : Set T := StackPoints.ofScheme (𝟙 (schemeStack T)) ⁻¹' (fT '' C)
  have hpre_eq : fT '' C = evT ⁻¹' S_T := by
    ext q
    show q ∈ fT '' C ↔ StackPoints.ofScheme (𝟙 (schemeStack T)) (evT q) ∈ fT '' C
    rw [hofSch_evT q]
    exact Iff.rfl
  rw [hpre_eq]
  suffices hST_closed : IsClosed S_T from hST_closed.preimage hevT_cont
  let C_P : Set P := StackPoints.ofScheme liftP ⁻¹' C
  have hC_P_closed : IsClosed C_P :=
    hC.preimage (continuous_iSup_rng (i := P) (continuous_iSup_rng (i := liftP) continuous_coinduced_rng))
  have hC_P_sat : ∀ (K : Type u) [Field K] (z₁ z₂ : Spec (.of K) ⟶ P), z₁ ≫ pT = z₂ ≫ pT →
      Nonempty ((p_left.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mk (z₁ ≫ pU)) ≅
        (p_left.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mk (z₂ ≫ pU))) →
      ∀ ptK : Spec (.of K), z₁.base ptK ∈ C_P ↔ z₂.base ptK ∈ C_P := by
    intro K _ z₁ z₂ hzT ⟨eR⟩ ptK
    let L := Spec (.of K)
    have hL : IsSpecOfField L := ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
    have heq_pts : StackPoints.ofScheme liftP (z₁.base ptK) =
        StackPoints.ofScheme liftP (z₂.base ptK) := by
      rw [hofSch_liftP L hL z₁ ptK, hofSch_liftP L hL z₂ ptK]
      refine Quot.sound ⟨L, hL, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
      let e_fst_inner :
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z₁)).fst ≅
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z₂)).fst :=
        eR
      let e_fst :=
        ((Y.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso e_fst_inner)
      let e_snd_inner :
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z₁)).snd ≅
          ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z₂)).snd :=
        eqToIso (congrArg (fun v : L ⟶ T => mk (F := yoneda.obj T) v) hzT)
      let e_snd :=
        ((schemeStack T).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso e_snd_inner
      exact CategoricalPullback.mkIso e_fst e_snd (discSub M.obj L _ _ _ _)
    change StackPoints.ofScheme liftP (z₁.base ptK) ∈ C ↔
      StackPoints.ofScheme liftP (z₂.base ptK) ∈ C
    rw [heq_pts]
  have hS_T_eq : S_T = pT.base '' C_P := by
    ext x
    constructor
    · -- (⊆): Lift a point `w₀ ∈ (Y ×_M T)(S₀)` hitting `x ∈ T` across the étale surjective atlas `p`.
      rintro ⟨z₀, hz₀C, hz₀eq⟩
      induction z₀ using Quot.ind with
      | _ a₀ =>
        rcases a₀ with ⟨S₀, hS₀, w₀⟩
        have hfT_w0 : fT (Quot.mk _ ⟨S₀, hS₀, w₀⟩) = Quot.mk _ ⟨S₀, hS₀, w₀.snd⟩ :=
          hfT_spec.2 ⟨S₀, hS₀, w₀⟩
        rw [hfT_w0] at hz₀eq
        let s₀ : S₀ := Classical.choice (hFieldSub hS₀).2
        have hw0_hit : (pt (yoneda.obj T) w₀.snd).base s₀ = x := by
          have h1 := congrArg evT hz₀eq
          rw [hevT_app S₀ hS₀ w₀.snd s₀] at h1
          have h2 : evT (StackPoints.ofScheme (𝟙 (schemeStack T)) x) = x := by
            let K := Spec (T.residueField x)
            let hK : IsSpecOfField K := ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
            let pt0 : K := Classical.choice (hFieldSub hK).2
            change evT (Quot.mk _ ⟨K, hK,
              ((schemeStack T).toSchPseudofunctor.map
                  (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
                (mk (F := yoneda.obj T) (𝟙 T))⟩) = x
            rw [hevT_app K hK _ pt0]
            have hm : pt (yoneda.obj T)
                  (((schemeStack T).toSchPseudofunctor.map
                      (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
                    (mk (F := yoneda.obj T) (𝟙 T))) =
                T.fromSpecResidueField x := by
              have h1' : pt (yoneda.obj T)
                    (((schemeStack T).toSchPseudofunctor.map
                        (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
                      (mk (F := yoneda.obj T) (𝟙 T))) =
                  T.fromSpecResidueField x ≫ 𝟙 T :=
                (pt_map (yoneda.obj T) (T.fromSpecResidueField x) (mk (𝟙 T))).symm
              exact h1'.trans (Category.comp_id _)
            rw [hm, Scheme.fromSpecResidueField_apply]
          exact h1.trans h2
        let w_hom : StackInGroupoids.Hom (schemeStack S₀) Y.X :=
          pointTrans Y.X.toSchPseudofunctor S₀ w₀.fst
        obtain ⟨R_p, π_p, hpE_surj⟩ := hp_surj.2.2 S₀ w_hom
        let E : Scheme.{u} := π_p.U
        let eE : yoneda.obj E ⟶ R_p.space := π_p.a
        let pE : E ⟶ S₀ := yoneda.preimage (eE ≫ R_p.toBase)
        have hpE_comm : yoneda.map pE = eE ≫ R_p.toBase := yoneda.map_preimage _
        obtain ⟨e₀, he₀⟩ := hpE_surj.surj s₀
        let L := Spec (E.residueField e₀)
        let hL : IsSpecOfField L := ⟨E.residueField e₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cE : L ⟶ E := E.fromSpecResidueField e₀
        let iL : L ⟶ S₀ := cE ≫ pE
        let cR := (R_p.equiv (op L)).obj (mk (eE.app (op L) cE))
        let u_L : L ⟶ U_sch := pt (yoneda.obj U_sch) cR.fst
        have hcR_fst : cR.fst = mk (F := yoneda.obj U_sch) u_L := pt_injective rfl
        have hcR_snd : pt (yoneda.obj S₀) cR.snd = iL := by
          have h1 : R_p.toBase.app (op L) (eE.app (op L) cE) = iL :=
            (congrArg (fun (α : yoneda.obj E ⟶ yoneda.obj S₀) => α.app (op L) cE) hpE_comm).symm
          exact h1
        have hpu_t : p_U.app (op L) u_L = t_hom.app (op L) (iL ≫ pt (yoneda.obj T) w₀.snd) := by
          have h1 : p_U.app (op L) u_L =
              pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((p_left.app ⟨op L⟩).toFunctor.obj cR.fst)) := by
            rw [hcR_fst]; rfl
          have h2 : pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((p_left.app ⟨op L⟩).toFunctor.obj cR.fst)) =
              pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((w_hom.app ⟨op L⟩).toFunctor.obj cR.snd)) :=
            hom_eq M.obj ((π.app ⟨op L⟩).toFunctor.map cR.iso.hom)
          have h3 : pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((w_hom.app ⟨op L⟩).toFunctor.obj cR.snd)) =
              pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((Y.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀.fst)) := by
            change pt M.obj ((π.app ⟨op L⟩).toFunctor.obj
              ((Y.X.toSchPseudofunctor.map (pt (yoneda.obj S₀) cR.snd).op.toLoc).toFunctor.obj w₀.fst)) = _
            rw [hcR_snd]
          have h4 : pt M.obj ((π.app ⟨op L⟩).toFunctor.obj ((Y.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀.fst)) =
              M.obj.map iL.op (pt M.obj ((π.app ⟨op S₀⟩).toFunctor.obj w₀.fst)) :=
            (hom_eq M.obj ((Cat.Hom.toNatIso (π.naturality iL.op.toLoc)).hom.app w₀.fst)).trans
              (pt_map M.obj iL ((π.app ⟨op S₀⟩).toFunctor.obj w₀.fst))
          rw [h1, h2, h3, h4, hom_eq M.obj w₀.iso.hom, ht_pt]
          exact (congrArg (fun α => α (pt (yoneda.obj T) w₀.snd)) (t_hom.naturality iL.op)).symm
        have hcommL : yoneda.map u_L ≫ p_U = yoneda.map (iL ≫ pt (yoneda.obj T) w₀.snd) ≫ t_hom := by
          apply yonedaEquiv.injective
          change p_U.app (op L) (𝟙 L ≫ u_L) = t_hom.app (op L) (𝟙 L ≫ iL ≫ pt (yoneda.obj T) w₀.snd)
          rw [Category.id_comp, Category.id_comp]
          exact hpu_t
        let z_P : L ⟶ P := yoneda.preimage (hpb.lift (yoneda.map u_L)
          (yoneda.map (iL ≫ pt (yoneda.obj T) w₀.snd)) hcommL)
        have hzP_pU : z_P ≫ pU = u_L := by
          apply yoneda.map_injective
          rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_fst]
        have hzP_pT : z_P ≫ pT = iL ≫ pt (yoneda.obj T) w₀.snd := by
          apply yoneda.map_injective
          rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd]
        let ptL : L := Classical.choice (hFieldSub hL).2
        refine ⟨z_P.base ptL, ?_, ?_⟩
        · change StackPoints.ofScheme liftP (z_P.base ptL) ∈ C
          have hpt_eq : StackPoints.ofScheme liftP (z_P.base ptL) = Quot.mk _ ⟨S₀, hS₀, w₀⟩ := by
            rw [hofSch_liftP L hL z_P ptL]
            refine Quot.sound ⟨L, hL, 𝟙 L, iL, ⟨?_⟩⟩
            let e_fst_inner :
                ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P)).fst ≅
                (Y.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀.fst :=
              (p_left.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
                change mk (F := yoneda.obj U_sch) (z_P ≫ pU) = cR.fst
                exact (congrArg (mk (F := yoneda.obj U_sch)) hzP_pU).trans hcR_fst.symm)) ≪≫
              cR.iso ≪≫
              eqToIso (by
                change (Y.X.toSchPseudofunctor.map (pt (yoneda.obj S₀) cR.snd).op.toLoc).toFunctor.obj w₀.fst = _
                rw [hcR_snd])
            let e_fst :
                ((((twoFibreProductStack π t).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
                  ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P))).fst) ≅
                ((((twoFibreProductStack π t).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀).fst) :=
              (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫ e_fst_inner
            have hsnd_eq : pt (yoneda.obj T)
                  ((((twoFibreProductStack π t).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
                    ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P))).snd) =
                pt (yoneda.obj T)
                  ((((twoFibreProductStack π t).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀).snd) := by
              have h1 : pt (yoneda.obj T)
                    ((((twoFibreProductStack π t).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
                      ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P))).snd) =
                  z_P ≫ pT :=
                (pt_map (yoneda.obj T) (𝟙 L)
                  ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P)).snd).trans
                  (Category.id_comp (z_P ≫ pT))
              have h2 : pt (yoneda.obj T)
                    ((((twoFibreProductStack π t).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀).snd) =
                  iL ≫ pt (yoneda.obj T) w₀.snd :=
                (pt_map (yoneda.obj T) iL w₀.snd).symm
              rw [h1, h2, hzP_pT]
            let e_snd :
                ((((twoFibreProductStack π t).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
                  ((liftP.app ⟨op L⟩).toFunctor.obj (mk (F := yoneda.obj P) z_P))).snd) ≅
                ((((twoFibreProductStack π t).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj w₀).snd) :=
              ⟨homOfEq (yoneda.obj T) hsnd_eq, homOfEq (yoneda.obj T) hsnd_eq.symm,
                discSub (yoneda.obj T) L _ _ _ _, discSub (yoneda.obj T) L _ _ _ _⟩
            exact CategoricalPullback.mkIso e_fst e_snd (discSub M.obj L _ _ _ _)
          rw [hpt_eq]
          exact hz₀C
        · change (z_P ≫ pT).base ptL = x
          rw [hzP_pT]
          change (pt (yoneda.obj T) w₀.snd).base (pE.base (cE.base ptL)) = x
          rw [Scheme.fromSpecResidueField_apply, he₀, hw0_hit]
    · -- (⊇): `x = pT z₀` with `StackPoints.ofScheme liftP z₀ ∈ C`.
      rintro ⟨z₀, hz₀C, rfl⟩
      refine ⟨StackPoints.ofScheme liftP z₀, hz₀C, ?_⟩
      have hcomp : fT (StackPoints.ofScheme liftP z₀) =
          StackPoints.ofScheme (liftP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)) z₀ := by
        let K := Spec (P.residueField z₀)
        let hK : IsSpecOfField K := ⟨P.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let cP : K ⟶ P := P.fromSpecResidueField z₀
        have h1 := hfT_spec.2 ⟨K, hK,
          ((twoFibreProductStack π t).toSchPseudofunctor.map cP.op.toLoc).toFunctor.obj
            ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P)))⟩
        change fT (Quot.mk _ ⟨K, hK,
          ((twoFibreProductStack π t).toSchPseudofunctor.map cP.op.toLoc).toFunctor.obj
            ((liftP.app ⟨op P⟩).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P)))⟩) = _
        exact h1.trans (Quot.sound ⟨K, hK, 𝟙 K, 𝟙 K, ⟨(Cat.Hom.toNatIso ((schemeStack T).toSchPseudofunctor.mapId ⟨op K⟩)).app _ ≪≫
          (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t).naturality cP.op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso ((schemeStack T).toSchPseudofunctor.mapId ⟨op K⟩)).symm.app _⟩⟩)
      rw [hcomp]
      rw [← hofSch_evT (StackPoints.ofScheme (liftP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)) z₀)]
      congr 1
      let K := Spec (P.residueField z₀)
      let hK : IsSpecOfField K := ⟨P.residueField z₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let cP : K ⟶ P := P.fromSpecResidueField z₀
      let ptK : K := Classical.choice (hFieldSub hK).2
      change evT (Quot.mk _ ⟨K, hK,
        ((schemeStack T).toSchPseudofunctor.map cP.op.toLoc).toFunctor.obj
          (((liftP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)).app ⟨op P⟩).toFunctor.obj
            (mk (F := yoneda.obj P) (𝟙 P)))⟩) = pT.base z₀
      rw [hevT_app K hK _ ptK]
      have hm : pt (yoneda.obj T)
            (((schemeStack T).toSchPseudofunctor.map cP.op.toLoc).toFunctor.obj
              (((liftP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)).app ⟨op P⟩).toFunctor.obj
                (mk (F := yoneda.obj P) (𝟙 P)))) =
          cP ≫ pT := by
        have h1 := (pt_map (yoneda.obj T) cP
          (((liftP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)).app ⟨op P⟩).toFunctor.obj
            (mk (F := yoneda.obj P) (𝟙 P)))).symm
        exact h1.trans (by
          change cP ≫ (𝟙 P ≫ pT) = cP ≫ pT
          rw [Category.id_comp])
      rw [hm]
      change pT.base (cP.base ptK) = pT.base z₀
      rw [Scheme.fromSpecResidueField_apply]
  rw [hS_T_eq]
  exact coarseAtlas_isClosed_image_of_saturated Y hDM hSep hFT M π hCoarse p_left hp_et hp_surj
    t_hom pU pT hpb C_P hC_P_closed hC_P_sat

end HodgeAtoms.Stack
