module

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_inverse

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.total_endo
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans.api

/-! # Quotient-labelled 2-cell from vertical endomorphisms on the quotient slice

Given a map `t : OnBase F ⟶ OnBase Z` whose total functor compares via a vertical natural
isomorphism `comp` with `CoGrothendieck.map j` for `j : F ⟶ Z`, and a natural multiplicative
family of vertical endomorphisms `T_endo` on `j` in `Z.CoGrothendieck` whose vertical fibers agree
with the label isomorphisms of a quotient transformation `q`, we construct the invertible 2-cell
`p ≫ t ≅ a ≫ t` (for `p` the projection and `a` the trivial `T`-action, via `e : T ≅ G`)
satisfying the `labelled` equation of `StackActionQuotientLabelledCellWitness`. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

private theorem forget_base_of_isHomLift_id {S : Scheme.{u}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {a b : Z.CoGrothendieck} (i : a ≅ b)
    (hi : (Pseudofunctor.CoGrothendieck.forget Z).IsHomLift (𝟙 b.base) i.hom) :
    ∃ h : a.base = b.base, i.hom.base = eqToHom h ∧ i.inv.base = eqToHom h.symm := by
  have := hi
  have hdom : a.base = b.base :=
    CategoryTheory.IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget Z) (𝟙 b.base) i.hom
  have hfac :=
    CategoryTheory.IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget Z) (𝟙 b.base) i.hom
  have hhom : i.hom.base = eqToHom hdom := by
    have hfac' : i.hom.base = eqToHom hdom ≫ 𝟙 b.base ≫ eqToHom rfl := hfac
    simpa only [Category.id_comp, Category.comp_id, eqToHom_refl] using hfac'
  have hcomp : i.hom.base ≫ i.inv.base = 𝟙 a.base := by
    change (i.hom ≫ i.inv).base = 𝟙 a.base
    rw [i.hom_inv_id]
    rfl
  rw [hhom] at hcomp
  have hinv : i.inv.base = eqToHom hdom.symm :=
    (cancel_epi (eqToHom hdom)).1 (hcomp.trans (by simp))
  exact ⟨hdom, hhom, hinv⟩

private theorem verticalFiber_comp_mapId_inv_heq {S : Scheme.{u}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {U : Over S} {y y' : Z.obj ⟨op U⟩} (hy : y' = y)
    (φ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩) (hφ : φ.base = 𝟙 U)
    {α : y' ⟶ y'} (hα : HEq α (verticalFiber φ hφ)) :
    HEq φ.fiber (α ≫ (Z.mapId ⟨op U⟩).inv.toNatTrans.app y') := by
  subst hy
  rcases φ with ⟨b, fib⟩
  dsimp only at hφ
  subst hφ
  have hv : verticalFiber (⟨𝟙 U, fib⟩ : (⟨U, y'⟩ : Z.CoGrothendieck) ⟶ ⟨U, y'⟩) rfl =
      fib ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y' := by
    rw [verticalFiber_eq, eqToHom_refl, Category.id_comp]
  have hαeq : α = fib ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y' := (eq_of_heq hα).trans hv
  apply heq_of_eq
  rw [hαeq, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]
  exact (Category.comp_id fib).symm

private theorem isoApp_trans_eqToIso_val {S : Scheme.{u}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {X : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {α β : X ⟶ sliceExtension Z} (τ : α ≅ α) (h : α = β)
    (V : Scheme.{u}) (x : X.obj ⟨op V⟩) :
    HEq ((Pseudofunctor.StrongTrans.isoApp (τ ≪≫ eqToIso h) ⟨op V⟩).hom.toNatTrans.app x).1
      ((τ.hom.as.app ⟨op V⟩).toNatTrans.app x).1 := by
  subst h
  rw [eqToIso_refl, Iso.trans_refl, Pseudofunctor.StrongTrans.isoApp_hom]

private def conjTotalIso {A B C D E : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E]
    (L : A ⥤ B) (R : B ⥤ C) (LR : A ⥤ C) (hLR : LR = L ⋙ R)
    (S : C ⥤ E) (T₁ : B ⥤ D) (T₂ : D ⥤ E) (comp : R ⋙ S ≅ T₁ ⋙ T₂)
    (ν : (L ⋙ T₁) ⋙ T₂ ≅ (L ⋙ T₁) ⋙ T₂) :
    LR ⋙ S ≅ LR ⋙ S :=
  let eComp := eqToIso (congrArg (· ⋙ S) hLR) ≪≫ Functor.associator L R S ≪≫
    Functor.isoWhiskerLeft L comp ≪≫ (Functor.associator L T₁ T₂).symm
  eComp ≪≫ ν ≪≫ eComp.symm

private theorem conjTotalIso_hom_app {A B C D E : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E]
    (L : A ⥤ B) (R : B ⥤ C) (LR : A ⥤ C) (hLR : LR = L ⋙ R)
    (S : C ⥤ E) (T₁ : B ⥤ D) (T₂ : D ⥤ E) (comp : R ⋙ S ≅ T₁ ⋙ T₂)
    (ν : (L ⋙ T₁) ⋙ T₂ ≅ (L ⋙ T₁) ⋙ T₂) (x : A)
    (hobj : (LR ⋙ S).obj x = (R ⋙ S).obj (L.obj x)) :
    (conjTotalIso L R LR hLR S T₁ T₂ comp ν).hom.app x =
      eqToHom hobj ≫ comp.hom.app (L.obj x) ≫ ν.hom.app x ≫ comp.inv.app (L.obj x) ≫
        eqToHom hobj.symm := by
  subst hLR
  simp [conjTotalIso]

private theorem eqToHom_cancel_left {A B C : Scheme.{u}} (e : A = B) (f : B ⟶ C) (g : A ⟶ C)
    (h : eqToHom e.symm ≫ g = f) : g = eqToHom e ≫ f := by
  subst e
  simpa only [eqToHom_refl, Category.id_comp] using h

private theorem actionGroupPoint_pull_total {S : Scheme.{u}} (T : Grp (Over S))
    (F : FppfSliceStack S)
    {w₁ w₂ : (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor.CoGrothendieck}
    (φ : w₁ ⟶ w₂) :
    let p₀ := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let H := Pseudofunctor.CoGrothendieck.map p₀ ⋙ sliceExtensionTotalComparison F.val
    ((yonedaGrp.obj T).map (H.map φ).base.op).hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 w₂.base w₂.fiber) =
      sliceExtensionActionGroupPoint F.property.1 F.property.2 w₁.base w₁.fiber := by
  intro p₀ H
  have hbase : eqToHom w₁.fiber.snd.2.symm ≫ (H.map φ).base.left ≫ eqToHom w₂.fiber.snd.2 =
      φ.base :=
    sliceExtensionTotalComparison_map_base_left F.val ((Pseudofunctor.CoGrothendieck.map p₀).map φ)
  have hleft : (H.map φ).base.left ≫ eqToHom w₂.fiber.snd.2 = eqToHom w₁.fiber.snd.2 ≫ φ.base :=
    eqToHom_cancel_left w₁.fiber.snd.2 φ.base _ hbase
  have hfst : w₁.fiber.fst.down.as = φ.base ≫ w₂.fiber.fst.down.as :=
    Discrete.eq_of_hom φ.fiber.fst
  apply Over.OverMorphism.ext
  change (H.map φ).base.left ≫ (eqToHom w₂.fiber.snd.2 ≫ w₂.fiber.fst.down.as) =
    eqToHom w₁.fiber.snd.2 ≫ w₁.fiber.fst.down.as
  rw [← Category.assoc, hleft, Category.assoc, ← hfst]

/-- Construct the quotient-labelled 2-cell `p ≫ t ≅ a ≫ t` from a compatible family of vertical
endomorphisms `T_endo` on `j` in `Z.CoGrothendieck` whose vertical fibers agree with the label
isomorphisms of `q`. -/
theorem exists_marked_labelled_cell {S : Scheme.{u}} (G : Grp (Over S))
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hZG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (hZS : Z.IsStack (Scheme.fppfTopology.over S))
    (p a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (hp : p = groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    (ha : a = (trivialDmStackGroupAction T F).smul)
    (t : StackInGroupoids.Hom (OnBase F).X (StackOver.ofSlice Z hZG hZS).X)
    (j : F.val ⟶ Z)
    (comp : Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison Z ≅
      sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map j)
    (hcomp : ∀ x, (Pseudofunctor.CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj x).base) (comp.hom.app x))
    (T_endo : ∀ (U : Over S), (yonedaGrp.obj G).obj (op U) → (x : F.val.obj ⟨op U⟩) →
      (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
        ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩)
    (hBase : ∀ U g x, (T_endo U g x).base = 𝟙 U)
    (hOne : ∀ U x, T_endo U 1 x = 𝟙 _)
    (hMul : ∀ U g h x, T_endo U g x ≫ T_endo U h x = T_endo U (g * h) x)
    (hNat : ∀ {z z' : F.val.CoGrothendieck} (f : z ⟶ z')
      (g' : (yonedaGrp.obj G).obj (op z'.base)),
      T_endo z.base (((yonedaGrp.obj G).map f.base.op).hom g') z.fiber ≫
          (Pseudofunctor.CoGrothendieck.map j).map f =
        (Pseudofunctor.CoGrothendieck.map j).map f ≫ T_endo z'.base g' z'.fiber)
    (q : (trivialCoherentAction (yonedaGrp.obj G) F.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp Z)
    (hObj : ∀ (U : Over S) (x : F.val.obj ⟨op U⟩),
      (q.app ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op U⟩)).toFunctor.obj
          x =
        (j.app ⟨op U⟩).toFunctor.obj x)
    (hLabel : ∀ (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.val.obj ⟨op U⟩),
      HEq (trivialActionLabelIso (yonedaGrp.obj G) F.val Z q U g x).hom
        (verticalFiber (T_endo U g x) (hBase U g x))) :
    ∃ cell : (p ≫ t :
      (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice Z hZG hZS).X.toSchPseudofunctor) ≅ (a ≫ t),
      ∀ (V : Scheme.{u})
          (x : CategoricalPullback
            ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
            ((OnBase F).toBase.app ⟨op V⟩).toFunctor),
        let z : Pseudofunctor.CoGrothendieck (OnBase F).X.toSchPseudofunctor := ⟨V, x.snd⟩
        let gT := sliceExtensionActionGroupPoint F.property.1 F.property.2 V x
        let g := ((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom gT
        let canonical :
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t) ≅
            (trivialDmStackGroupAction T F).smul ≫ t :=
          hp ▸ ha ▸ cell
        let m := ((Pseudofunctor.StrongTrans.isoApp canonical ⟨op V⟩).hom.toNatTrans.app x)
        let m' := m.val
        HEq (comp.inv.app z ≫ m' ≫ comp.hom.app z).fiber
          ((trivialActionLabelIso (yonedaGrp.obj G) F.val Z q
            x.snd.1.base g x.snd.1.fiber).inv ≫
            ((Z.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app _)) := by
  subst hp ha
  let p₀ := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
  let P_act := (groupSchemeActionProduct T.X (OnBase F)).X.toSchPseudofunctor
  let H : P_act.CoGrothendieck ⥤ F.val.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map p₀ ⋙ sliceExtensionTotalComparison F.val
  let gAt (w : P_act.CoGrothendieck) : (yonedaGrp.obj G).obj (op (H.obj w).base) :=
    ((yonedaGrp.map e.hom).app (op (H.obj w).base)).hom
      (sliceExtensionActionGroupPoint F.property.1 F.property.2 w.base w.fiber)
  have hgAt_pull : ∀ {w₁ w₂ : P_act.CoGrothendieck} (φ : w₁ ⟶ w₂),
      ((yonedaGrp.obj G).map (H.map φ).base.op).hom (gAt w₂) = gAt w₁ := by
    intro w₁ w₂ φ
    have hnat_e := congrArg (fun k => k.hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 w₂.base w₂.fiber))
      ((yonedaGrp.map e.hom).naturality (H.map φ).base.op)
    exact hnat_e.symm.trans (congrArg ((yonedaGrp.map e.hom).app (op (H.obj w₁).base)).hom
      (actionGroupPoint_pull_total T F φ))
  let ν : (H ⋙ Pseudofunctor.CoGrothendieck.map j) ≅
      (H ⋙ Pseudofunctor.CoGrothendieck.map j) :=
    NatIso.ofComponents
      (fun w =>
        { hom := T_endo (H.obj w).base (gAt w)⁻¹ (H.obj w).fiber
          inv := T_endo (H.obj w).base (gAt w) (H.obj w).fiber
          hom_inv_id := by
            rw [hMul, inv_mul_cancel, hOne]
            rfl
          inv_hom_id := by
            rw [hMul, mul_inv_cancel, hOne]
            rfl })
      (fun {w₁ w₂} φ => by
        change (Pseudofunctor.CoGrothendieck.map j).map (H.map φ) ≫
            T_endo (H.obj w₂).base (gAt w₂)⁻¹ (H.obj w₂).fiber =
          T_endo (H.obj w₁).base (gAt w₁)⁻¹ (H.obj w₁).fiber ≫
            (Pseudofunctor.CoGrothendieck.map j).map (H.map φ)
        rw [← hgAt_pull φ, ← map_inv ((yonedaGrp.obj G).map (H.map φ).base.op).hom (gAt w₂)]
        exact (hNat (H.map φ) (gAt w₂)⁻¹).symm)
  let eTotal : Pseudofunctor.CoGrothendieck.map (p₀ ≫ t) ⋙ sliceExtensionTotalComparison Z ≅
      Pseudofunctor.CoGrothendieck.map (p₀ ≫ t) ⋙ sliceExtensionTotalComparison Z :=
    conjTotalIso (Pseudofunctor.CoGrothendieck.map p₀)
      (Pseudofunctor.CoGrothendieck.map t) (Pseudofunctor.CoGrothendieck.map (p₀ ≫ t))
      (Pseudofunctor.CoGrothendieck.map_comp_eq p₀ t) (sliceExtensionTotalComparison Z)
      (sliceExtensionTotalComparison F.val) (Pseudofunctor.CoGrothendieck.map j) comp ν
  have heTotal_app : ∀ (V : Scheme.{u}) (x : P_act.obj ⟨op V⟩),
      eTotal.hom.app ⟨V, x⟩ =
        comp.hom.app ⟨V, x.snd⟩ ≫ ν.hom.app ⟨V, x⟩ ≫ comp.inv.app ⟨V, x.snd⟩ := by
    intro V x
    have h := conjTotalIso_hom_app (Pseudofunctor.CoGrothendieck.map p₀)
      (Pseudofunctor.CoGrothendieck.map t) (Pseudofunctor.CoGrothendieck.map (p₀ ≫ t))
      (Pseudofunctor.CoGrothendieck.map_comp_eq p₀ t) (sliceExtensionTotalComparison Z)
      (sliceExtensionTotalComparison F.val) (Pseudofunctor.CoGrothendieck.map j) comp ν ⟨V, x⟩ rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  have heTotal_base : ∀ w : P_act.CoGrothendieck, (eTotal.hom.app w).base = 𝟙 _ := by
    intro w
    rcases w with ⟨V, x⟩
    rw [heTotal_app V x]
    obtain ⟨hc_eq, hc_hom, hc_inv⟩ :=
      forget_base_of_isHomLift_id (comp.app ⟨V, x.snd⟩) (hcomp ⟨V, x.snd⟩)
    change (comp.hom.app ⟨V, x.snd⟩).base = eqToHom hc_eq at hc_hom
    change (comp.inv.app ⟨V, x.snd⟩).base = eqToHom hc_eq.symm at hc_inv
    change (comp.hom.app ⟨V, x.snd⟩).base ≫ (T_endo x.snd.1.base (gAt ⟨V, x⟩)⁻¹ x.snd.1.fiber).base ≫
      (comp.inv.app ⟨V, x.snd⟩).base = 𝟙 _
    rw [hc_hom, hBase, hc_inv]
    change eqToHom hc_eq ≫ 𝟙 _ ≫ eqToHom hc_eq.symm = 𝟙 _
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  obtain ⟨τ, hτ⟩ := exists_sliceExtension_iso_of_total Z (p₀ ≫ t) eTotal heTotal_base
  have hsmul : p₀ ≫ t = (trivialDmStackGroupAction T F).smul ≫ t :=
    congrArg (· ≫ t) (trivialDmStackGroupAction_smul_eq_proj T F).symm
  refine ⟨τ ≪≫ eqToIso hsmul, fun V x => ?_⟩
  let z : Pseudofunctor.CoGrothendieck (OnBase F).X.toSchPseudofunctor := ⟨V, x.snd⟩
  let gT := sliceExtensionActionGroupPoint F.property.1 F.property.2 V x
  let g := ((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom gT
  let m := ((Pseudofunctor.StrongTrans.isoApp (τ ≪≫ eqToIso hsmul) ⟨op V⟩).hom.toNatTrans.app x)
  have hm_eq : m.val = eTotal.hom.app ⟨V, x⟩ :=
    (eq_of_heq (isoApp_trans_eqToIso_val τ hsmul V x)).trans (hτ V x)
  have hconj : comp.inv.app z ≫ m.val ≫ comp.hom.app z = T_endo x.snd.1.base g⁻¹ x.snd.1.fiber := by
    rw [hm_eq, heTotal_app V x]
    change comp.inv.app z ≫ (comp.hom.app z ≫ T_endo x.snd.1.base g⁻¹ x.snd.1.fiber ≫
        comp.inv.app z) ≫ comp.hom.app z = T_endo x.snd.1.base g⁻¹ x.snd.1.fiber
    rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
      Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  change HEq (comp.inv.app z ≫ m.val ≫ comp.hom.app z).fiber
    ((trivialActionLabelIso (yonedaGrp.obj G) F.val Z q
      x.snd.1.base g x.snd.1.fiber).inv ≫
      ((Z.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app _))
  rw [hconj, HodgeAtoms.Stack.trivialActionLabelIso_inv]
  exact verticalFiber_comp_mapId_inv_heq (hObj x.snd.1.base x.snd.1.fiber)
    (T_endo x.snd.1.base g⁻¹ x.snd.1.fiber)
    (hBase x.snd.1.base g⁻¹ x.snd.1.fiber) (hLabel x.snd.1.base g⁻¹ x.snd.1.fiber)

end HodgeAtoms
