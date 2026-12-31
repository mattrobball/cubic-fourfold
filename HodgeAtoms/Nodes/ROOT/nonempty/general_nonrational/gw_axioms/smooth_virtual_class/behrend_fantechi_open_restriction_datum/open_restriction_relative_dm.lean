module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductSquareMap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem comp_naturality_inv_app
    {𝓑 : Type*} [Bicategory 𝓑] {F G H : 𝓑 ⥤ᵖ Cat.{u, u + 1}}
    (η : F ⟶ G) (θ : G ⟶ H) {a b : 𝓑} (v : a ⟶ b)
    (x : F.obj a) :
    ((η ≫ θ).naturality v).inv.toNatTrans.app x =
      (θ.naturality v).inv.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (θ.app b).toFunctor.map ((η.naturality v).inv.toNatTrans.app x) := by
  let T : F.obj a ⟶ F.obj b := F.map v
  let U : G.obj a ⟶ G.obj b := G.map v
  let V : H.obj a ⟶ H.obj b := H.map v
  let ηa : F.obj a ⟶ G.obj a := η.app a
  let ηb : F.obj b ⟶ G.obj b := η.app b
  let θa : G.obj a ⟶ H.obj a := θ.app a
  let θb : G.obj b ⟶ H.obj b := θ.app b
  let m : ηa ≫ U ⟶ T ≫ ηb := (η.naturality v).inv
  let n : θa ≫ V ⟶ U ≫ θb := (θ.naturality v).inv
  have h : ((α_ ηa θa V).hom ≫ ηa ◁ n ≫ (α_ ηa U θb).inv ≫
        m ▷ θb ≫ (α_ T ηb θb).hom).toNatTrans.app x =
      n.toNatTrans.app (ηa.toFunctor.obj x) ≫ θb.toFunctor.map (m.toNatTrans.app x) := by
    simp
  exact (congrArg (fun k => k.toNatTrans.app x)
    (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv η θ v)).trans h

set_option backward.isDefEq.respectTransparency false in
private theorem openImmersion_fibrewise_ff
    {X U : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (b : Scheme.{u}ᵒᵖ) :
    (j.app ⟨b⟩).toFunctor.Faithful ∧ (j.app ⟨b⟩).toFunctor.Full := by
  refine ⟨⟨fun {u₁ u₂} φ₁ φ₂ h => ?_⟩, ⟨fun {u₁ u₂} α => ?_⟩⟩
  · let t₂ := pointTrans X.toSchPseudofunctor b.unop ((j.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨R, _, _, _⟩ := openImmersion.2.2 b.unop t₂
    let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (j.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((j.app ⟨b⟩).toFunctor.obj u₂)
    exact R.map_injective_of_groupoid U.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h
  · have : IsGroupoid (X.toSchPseudofunctor.obj ⟨b⟩) := X.isGroupoid b.unop
    have : IsIso α := IsGroupoid.all_isIso α
    let t₂ := pointTrans X.toSchPseudofunctor b.unop ((j.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 b.unop t₂
    let g : U₀ ⟶ b.unop := yoneda.preimage (eU.inv ≫ R.toBase)
    have : IsOpenImmersion g := hOpen
    have hg_eq : yoneda.map g = eU.inv ≫ R.toBase := yoneda.map_preimage _
    have hR_base_inj : ∀ x y : R.space.obj b, R.toBase.app b x = R.toBase.app b y → x = y := by
      intro x y hxy
      have heq : eU.hom ≫ yoneda.map g = R.toBase := by rw [hg_eq, Iso.hom_inv_id_assoc]
      have hx : (eU.hom.app b x : b.unop ⟶ U₀) ≫ g = R.toBase.app b x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app heq b) x
      have hy : (eU.hom.app b y : b.unop ⟶ U₀) ≫ g = R.toBase.app b y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app heq b) y
      have h_eq : (eU.hom.app b x : b.unop ⟶ U₀) = (eU.hom.app b y : b.unop ⟶ U₀) :=
        (cancel_mono g).1 (hx.trans (hxy.trans hy.symm))
      have h2 := congrArg (eU.inv.app b) h_eq
      have hix : eU.inv.app b (eU.hom.app b x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) x
      have hiy : eU.inv.app b (eU.hom.app b y) = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) y
      exact hix.symm.trans (h2.trans hiy)
    let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (j.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((j.app ⟨b⟩).toFunctor.obj u₂)
    let c₁ : CategoricalPullback (j.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
      ⟨u₁, idB, asIso α ≪≫ η₂⟩
    let c₂ : CategoricalPullback (j.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
      ⟨u₂, idB, η₂⟩
    have hbase : ∀ c : CategoricalPullback (j.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor,
        R.toBase.app b (R.pointOf c) = pt (yoneda.obj b.unop) c.snd := by
      intro c
      obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1 (R.pointOf_objOf _)
      exact hom_eq (yoneda.obj b.unop) e.hom.snd
    have hpt : R.pointOf c₁ = R.pointOf c₂ :=
      hR_base_inj _ _ ((hbase c₁).trans (hbase c₂).symm)
    obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hpt
    refine ⟨e.hom.fst, ?_⟩
    have hsnd : e.hom.snd = 𝟙 idB := Discrete.hom_eq
    have hw := e.hom.w
    rw [hsnd, (t₂.app ⟨b⟩).toFunctor.map_id, Category.comp_id] at hw
    exact (cancel_mono η₂.hom).1 hw

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a morphism of stacks with a representable open immersion preserves the relative
Deligne–Mumford diagonal property (formally unramified and locally of finite type). -/
@[blueprint "smooth_virtual_class_bf_open_restriction_relative_dm"]
theorem openRestriction_relativeDM
    {X U B : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X B)
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (hDM : IsRepresentableWith (HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType))
      (relativeStackDiagonal.{u, u + 1, u, u + 1} p)) :
    IsRepresentableWith (HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType))
      (relativeStackDiagonal.{u, u + 1, u, u + 1} (j.vcomp p)) := by
  let pU : StackInGroupoids.Hom U B := j.vcomp p
  let ΔU : U.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pU pU :=
    relativeStackDiagonal.{u, u + 1, u, u + 1} pU
  let ΔX : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p :=
    relativeStackDiagonal.{u, u + 1, u, u + 1} p
  let π₁U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pU pU
  let π₂U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pU pU
  let π₁X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p
  let π₂X := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p
  have hΔU := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1, u, u + 1} pU pU U.toSchPseudofunctor).1
      (𝟙 U.toSchPseudofunctor) (𝟙 U.toSchPseudofunctor) (Iso.refl _))
  have hΔX := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1, u, u + 1} p p X.toSchPseudofunctor).1
      (𝟙 X.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (Iso.refl _))
  let eU₁ : ΔU ≫ π₁U ≅ 𝟙 U.toSchPseudofunctor := hΔU.choose
  let eU₂ : ΔU ≫ π₂U ≅ 𝟙 U.toSchPseudofunctor := hΔU.choose_spec.choose
  have hcohU := hΔU.choose_spec.choose_spec
  let eX₁ : ΔX ≫ π₁X ≅ 𝟙 X.toSchPseudofunctor := hΔX.choose
  let eX₂ : ΔX ≫ π₂X ≅ 𝟙 X.toSchPseudofunctor := hΔX.choose_spec.choose
  have hcohX := hΔX.choose_spec.choose_spec
  let jj : TauCeti.Stack.twoFiberProduct.{u + 1, u} pU pU ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p := twoFibreProductSquareMap j p
  have hjj_ff : ∀ (b : Scheme.{u}ᵒᵖ),
      (jj.app ⟨b⟩).toFunctor.Faithful ∧ (jj.app ⟨b⟩).toFunctor.Full := fun b => by
    have : (j.app ⟨b⟩).toFunctor.Faithful := (openImmersion_fibrewise_ff j openImmersion b).1
    have : (j.app ⟨b⟩).toFunctor.Full := (openImmersion_fibrewise_ff j openImmersion b).2
    refine ⟨⟨fun {z₁ z₂} k₁ k₂ hk => CategoricalPullback.hom_ext
      ((j.app ⟨b⟩).toFunctor.map_injective (congrArg CategoricalPullback.Hom.fst hk))
      ((j.app ⟨b⟩).toFunctor.map_injective (congrArg CategoricalPullback.Hom.snd hk))⟩,
      ⟨fun {z₁ z₂} m => ?_⟩⟩
    let k₁ := (j.app ⟨b⟩).toFunctor.preimage m.fst
    let k₂ := (j.app ⟨b⟩).toFunctor.preimage m.snd
    refine ⟨⟨k₁, k₂, ?_⟩, CategoricalPullback.hom_ext
      ((j.app ⟨b⟩).toFunctor.map_preimage m.fst) ((j.app ⟨b⟩).toFunctor.map_preimage m.snd)⟩
    change (p.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map k₁) ≫ z₂.iso.hom =
      z₁.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map k₂)
    rw [(j.app ⟨b⟩).toFunctor.map_preimage, (j.app ⟨b⟩).toFunctor.map_preimage]
    exact m.w
  -- Build `θ : ΔU ≫ jj ≅ j ≫ ΔX` componentwise via `eU₁, eU₂, eX₁, eX₂`.
  let eU₁App (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (u : U.toSchPseudofunctor.obj b) :
      ((ΔU.app b).toFunctor.obj u).fst ≅ u :=
    { hom := (eU₁.hom.as.app b).toNatTrans.app u
      inv := (eU₁.inv.as.app b).toNatTrans.app u
      hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app u) eU₁.hom_inv_id
      inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app u) eU₁.inv_hom_id }
  let eU₂App (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (u : U.toSchPseudofunctor.obj b) :
      ((ΔU.app b).toFunctor.obj u).snd ≅ u :=
    { hom := (eU₂.hom.as.app b).toNatTrans.app u
      inv := (eU₂.inv.as.app b).toNatTrans.app u
      hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app u) eU₂.hom_inv_id
      inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app u) eU₂.inv_hom_id }
  let eX₁App (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj b) :
      ((ΔX.app b).toFunctor.obj x).fst ≅ x :=
    { hom := (eX₁.hom.as.app b).toNatTrans.app x
      inv := (eX₁.inv.as.app b).toNatTrans.app x
      hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app x) eX₁.hom_inv_id
      inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app x) eX₁.inv_hom_id }
  let eX₂App (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj b) :
      ((ΔX.app b).toFunctor.obj x).snd ≅ x :=
    { hom := (eX₂.hom.as.app b).toNatTrans.app x
      inv := (eX₂.inv.as.app b).toNatTrans.app x
      hom_inv_id := congrArg (fun η => (η.as.app b).toNatTrans.app x) eX₂.hom_inv_id
      inv_hom_id := congrArg (fun η => (η.as.app b).toNatTrans.app x) eX₂.inv_hom_id }
  let θApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (ΔU.app b).toFunctor ⋙ (jj.app b).toFunctor ≅
        (j.app b).toFunctor ⋙ (ΔX.app b).toFunctor :=
    NatIso.ofComponents
      (fun u => CategoricalPullback.mkIso
        ((j.app b).toFunctor.mapIso (eU₁App b u) ≪≫ (eX₁App b ((j.app b).toFunctor.obj u)).symm)
        ((j.app b).toFunctor.mapIso (eU₂App b u) ≪≫ (eX₂App b ((j.app b).toFunctor.obj u)).symm)
        (by
          have hU := congrArg (fun η => (η.as.app b).toNatTrans.app u) hcohU
          have hX := congrArg (fun η => (η.as.app b).toNatTrans.app ((j.app b).toFunctor.obj u)) hcohX
          change (p.app b).toFunctor.map ((j.app b).toFunctor.map (eU₁App b u).hom) ≫ 𝟙 _ =
            𝟙 _ ≫ ((ΔU.app b).toFunctor.obj u).iso.hom ≫ 𝟙 _ ≫
              (p.app b).toFunctor.map ((j.app b).toFunctor.map (eU₂App b u).hom) at hU
          change (p.app b).toFunctor.map (eX₁App b ((j.app b).toFunctor.obj u)).hom ≫ 𝟙 _ =
            𝟙 _ ≫ ((ΔX.app b).toFunctor.obj ((j.app b).toFunctor.obj u)).iso.hom ≫ 𝟙 _ ≫
              (p.app b).toFunctor.map (eX₂App b ((j.app b).toFunctor.obj u)).hom at hX
          simp only [Category.id_comp, Category.comp_id] at hU hX
          have hX' : (p.app b).toFunctor.map (eX₁App b ((j.app b).toFunctor.obj u)).inv ≫
              ((ΔX.app b).toFunctor.obj ((j.app b).toFunctor.obj u)).iso.hom =
              (p.app b).toFunctor.map (eX₂App b ((j.app b).toFunctor.obj u)).inv := by
            rw [← cancel_epi ((p.app b).toFunctor.map (eX₁App b ((j.app b).toFunctor.obj u)).hom),
              ← (p.app b).toFunctor.map_comp_assoc, Iso.hom_inv_id, (p.app b).toFunctor.map_id,
              Category.id_comp, hX, Category.assoc, ← (p.app b).toFunctor.map_comp,
              Iso.hom_inv_id, (p.app b).toFunctor.map_id, Category.comp_id]
          change (p.app b).toFunctor.map
              ((j.app b).toFunctor.map (eU₁App b u).hom ≫
                (eX₁App b ((j.app b).toFunctor.obj u)).inv) ≫
              ((ΔX.app b).toFunctor.obj ((j.app b).toFunctor.obj u)).iso.hom =
            ((ΔU.app b).toFunctor.obj u).iso.hom ≫
              (p.app b).toFunctor.map
                ((j.app b).toFunctor.map (eU₂App b u).hom ≫
                  (eX₂App b ((j.app b).toFunctor.obj u)).inv)
          rw [(p.app b).toFunctor.map_comp, (p.app b).toFunctor.map_comp, Category.assoc, hX', hU,
            Category.assoc]))
      (fun {u₁ u₂} φ => CategoricalPullback.hom_ext
        (by
          have hnU := (eU₁.hom.as.app b).toNatTrans.naturality φ
          have hnX := (eX₁.inv.as.app b).toNatTrans.naturality ((j.app b).toFunctor.map φ)
          change (j.app b).toFunctor.map (((ΔU.app b).toFunctor.map φ).fst) ≫
              (j.app b).toFunctor.map (eU₁App b u₂).hom ≫
              (eX₁App b ((j.app b).toFunctor.obj u₂)).inv =
            ((j.app b).toFunctor.map (eU₁App b u₁).hom ≫
              (eX₁App b ((j.app b).toFunctor.obj u₁)).inv) ≫
              ((ΔX.app b).toFunctor.map ((j.app b).toFunctor.map φ)).fst
          rw [← (j.app b).toFunctor.map_comp_assoc]
          change (j.app b).toFunctor.map
              ((((ΔU ≫ π₁U).app b).toFunctor.map φ) ≫ (eU₁.hom.as.app b).toNatTrans.app u₂) ≫
              (eX₁App b ((j.app b).toFunctor.obj u₂)).inv = _
          rw [hnU, (j.app b).toFunctor.map_comp, Category.assoc, Category.assoc]
          change (j.app b).toFunctor.map φ ≫ (eX₁App b ((j.app b).toFunctor.obj u₂)).inv =
            (eX₁App b ((j.app b).toFunctor.obj u₁)).inv ≫
              ((ΔX.app b).toFunctor.map ((j.app b).toFunctor.map φ)).fst at hnX
          exact congrArg ((j.app b).toFunctor.map (eU₁App b u₁).hom ≫ ·) hnX)
        (by
          have hnU := (eU₂.hom.as.app b).toNatTrans.naturality φ
          have hnX := (eX₂.inv.as.app b).toNatTrans.naturality ((j.app b).toFunctor.map φ)
          change (j.app b).toFunctor.map (((ΔU.app b).toFunctor.map φ).snd) ≫
              (j.app b).toFunctor.map (eU₂App b u₂).hom ≫
              (eX₂App b ((j.app b).toFunctor.obj u₂)).inv =
            ((j.app b).toFunctor.map (eU₂App b u₁).hom ≫
              (eX₂App b ((j.app b).toFunctor.obj u₁)).inv) ≫
              ((ΔX.app b).toFunctor.map ((j.app b).toFunctor.map φ)).snd
          rw [← (j.app b).toFunctor.map_comp_assoc]
          change (j.app b).toFunctor.map
              ((((ΔU ≫ π₂U).app b).toFunctor.map φ) ≫ (eU₂.hom.as.app b).toNatTrans.app u₂) ≫
              (eX₂App b ((j.app b).toFunctor.obj u₂)).inv = _
          rw [hnU, (j.app b).toFunctor.map_comp, Category.assoc, Category.assoc]
          change (j.app b).toFunctor.map φ ≫ (eX₂App b ((j.app b).toFunctor.obj u₂)).inv =
            (eX₂App b ((j.app b).toFunctor.obj u₁)).inv ≫
              ((ΔX.app b).toFunctor.map ((j.app b).toFunctor.map φ)).snd at hnX
          exact congrArg ((j.app b).toFunctor.map (eU₂App b u₁).hom ≫ ·) hnX))
  let θ : ΔU ≫ jj ≅ j ≫ ΔX :=
    Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (θApp b)) (by
      intro a b v
      ext u
      have h1U := congrArg (fun α => α.toNatTrans.app u) (eU₁.hom.as.naturality v)
      have h2U := congrArg (fun α => α.toNatTrans.app u) (eU₂.hom.as.naturality v)
      have h1X := congrArg (fun α => α.toNatTrans.app ((j.app a).toFunctor.obj u)) (eX₁.inv.as.naturality v)
      have h2X := congrArg (fun α => α.toNatTrans.app ((j.app a).toFunctor.obj u)) (eX₂.inv.as.naturality v)
      have hcomp_jΔX := Pseudofunctor.StrongTrans.comp_naturality_hom_app j ΔX v u
      have hcomp_ΔUjj := Pseudofunctor.StrongTrans.comp_naturality_hom_app ΔU jj v u
      have hnatj1 := (j.naturality v).hom.toNatTrans.naturality (eU₁App a u).hom
      have hnatj2 := (j.naturality v).hom.toNatTrans.naturality (eU₂App a u).hom
      have hnatX1 := (eX₁.inv.as.app b).toNatTrans.naturality ((j.naturality v).hom.toNatTrans.app u)
      have hnatX2 := (eX₂.inv.as.app b).toNatTrans.naturality ((j.naturality v).hom.toNatTrans.app u)
      change (j.naturality v).hom.toNatTrans.app u ≫
          (eX₁App b ((X.toSchPseudofunctor.map v).toFunctor.obj ((j.app a).toFunctor.obj u))).inv =
        (eX₁App b ((j.app b).toFunctor.obj ((U.toSchPseudofunctor.map v).toFunctor.obj u))).inv ≫
          ((ΔX.app b).toFunctor.map ((j.naturality v).hom.toNatTrans.app u)).fst at hnatX1
      change (j.naturality v).hom.toNatTrans.app u ≫
          (eX₂App b ((X.toSchPseudofunctor.map v).toFunctor.obj ((j.app a).toFunctor.obj u))).inv =
        (eX₂App b ((j.app b).toFunctor.obj ((U.toSchPseudofunctor.map v).toFunctor.obj u))).inv ≫
          ((ΔX.app b).toFunctor.map ((j.naturality v).hom.toNatTrans.app u)).snd at hnatX2
      change (j.app b).toFunctor.map ((U.toSchPseudofunctor.map v).toFunctor.map (eU₁App a u).hom) ≫
          (j.naturality v).hom.toNatTrans.app u =
        (j.naturality v).hom.toNatTrans.app ((ΔU.app a).toFunctor.obj u).fst ≫
          (X.toSchPseudofunctor.map v).toFunctor.map ((j.app a).toFunctor.map (eU₁App a u).hom) at hnatj1
      change (j.app b).toFunctor.map ((U.toSchPseudofunctor.map v).toFunctor.map (eU₂App a u).hom) ≫
          (j.naturality v).hom.toNatTrans.app u =
        (j.naturality v).hom.toNatTrans.app ((ΔU.app a).toFunctor.obj u).snd ≫
          (X.toSchPseudofunctor.map v).toFunctor.map ((j.app a).toFunctor.map (eU₂App a u).hom) at hnatj2
      apply CategoricalPullback.hom_ext
      · change ((θApp b).hom.app ((U.toSchPseudofunctor.map v).toFunctor.obj u)).fst ≫
            (((j ≫ ΔX).naturality v).hom.toNatTrans.app u).fst =
          (((ΔU ≫ jj).naturality v).hom.toNatTrans.app u).fst ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v).toFunctor.map ((θApp a).hom.app u)).fst
        rw [congrArg CategoricalPullback.Hom.fst hcomp_jΔX,
            congrArg CategoricalPullback.Hom.fst hcomp_ΔUjj]
        change ((j.app b).toFunctor.map (eU₁App b ((U.toSchPseudofunctor.map v).toFunctor.obj u)).hom ≫
            (eX₁App b ((j.app b).toFunctor.obj ((U.toSchPseudofunctor.map v).toFunctor.obj u))).inv) ≫
            ((ΔX.app b).toFunctor.map ((j.naturality v).hom.toNatTrans.app u)).fst ≫
            ((ΔX.naturality v).hom.toNatTrans.app ((j.app a).toFunctor.obj u)).fst =
          ((j.app b).toFunctor.map ((ΔU.naturality v).hom.toNatTrans.app u).fst ≫
            (j.naturality v).hom.toNatTrans.app ((ΔU.app a).toFunctor.obj u).fst) ≫
            (X.toSchPseudofunctor.map v).toFunctor.map
              ((j.app a).toFunctor.map (eU₁App a u).hom ≫
                (eX₁App a ((j.app a).toFunctor.obj u)).inv)
        simp only [(X.toSchPseudofunctor.map v).toFunctor.map_comp, Category.assoc]
        rw [← reassoc_of% hnatX1]
        have h1X' : (eX₁App b ((X.toSchPseudofunctor.map v).toFunctor.obj ((j.app a).toFunctor.obj u))).inv ≫
            ((ΔX.naturality v).hom.toNatTrans.app ((j.app a).toFunctor.obj u)).fst =
            (X.toSchPseudofunctor.map v).toFunctor.map (eX₁App a ((j.app a).toFunctor.obj u)).inv := by
          simp only [π₁X, TauCeti.Stack.twoFiberProduct.fst] at h1X
          simp at h1X
          first
            | exact h1X.trans (Category.id_comp _)
            | (erw [Category.comp_id] at h1X; exact h1X.trans (Category.id_comp _))
            | (erw [Category.comp_id] at h1X; exact h1X)
        rw [h1X']
        have h1U' : (eU₁App b ((U.toSchPseudofunctor.map v).toFunctor.obj u)).hom =
            ((ΔU.naturality v).hom.toNatTrans.app u).fst ≫
              (U.toSchPseudofunctor.map v).toFunctor.map (eU₁App a u).hom := by
          simp only [π₁U, TauCeti.Stack.twoFiberProduct.fst] at h1U
          simp at h1U
          first
            | exact (Category.comp_id _).symm.trans h1U
            | (erw [Category.comp_id] at h1U; exact (Category.comp_id _).symm.trans h1U)
            | (erw [Category.comp_id] at h1U; exact h1U)
            | (erw [Category.id_comp] at h1U; exact h1U)
            | (erw [Category.id_comp, Category.comp_id] at h1U; exact h1U)
        rw [h1U', (j.app b).toFunctor.map_comp, Category.assoc, reassoc_of% hnatj1]
      · change ((θApp b).hom.app ((U.toSchPseudofunctor.map v).toFunctor.obj u)).snd ≫
            (((j ≫ ΔX).naturality v).hom.toNatTrans.app u).snd =
          (((ΔU ≫ jj).naturality v).hom.toNatTrans.app u).snd ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v).toFunctor.map ((θApp a).hom.app u)).snd
        rw [congrArg CategoricalPullback.Hom.snd hcomp_jΔX,
            congrArg CategoricalPullback.Hom.snd hcomp_ΔUjj]
        change ((j.app b).toFunctor.map (eU₂App b ((U.toSchPseudofunctor.map v).toFunctor.obj u)).hom ≫
            (eX₂App b ((j.app b).toFunctor.obj ((U.toSchPseudofunctor.map v).toFunctor.obj u))).inv) ≫
            ((ΔX.app b).toFunctor.map ((j.naturality v).hom.toNatTrans.app u)).snd ≫
            ((ΔX.naturality v).hom.toNatTrans.app ((j.app a).toFunctor.obj u)).snd =
          ((j.app b).toFunctor.map ((ΔU.naturality v).hom.toNatTrans.app u).snd ≫
            (j.naturality v).hom.toNatTrans.app ((ΔU.app a).toFunctor.obj u).snd) ≫
            (X.toSchPseudofunctor.map v).toFunctor.map
              ((j.app a).toFunctor.map (eU₂App a u).hom ≫
                (eX₂App a ((j.app a).toFunctor.obj u)).inv)
        simp only [(X.toSchPseudofunctor.map v).toFunctor.map_comp, Category.assoc]
        rw [← reassoc_of% hnatX2]
        have h2X' : (eX₂App b ((X.toSchPseudofunctor.map v).toFunctor.obj ((j.app a).toFunctor.obj u))).inv ≫
            ((ΔX.naturality v).hom.toNatTrans.app ((j.app a).toFunctor.obj u)).snd =
            (X.toSchPseudofunctor.map v).toFunctor.map (eX₂App a ((j.app a).toFunctor.obj u)).inv := by
          simp only [π₂X, TauCeti.Stack.twoFiberProduct.snd] at h2X
          simp at h2X
          first
            | exact h2X.trans (Category.id_comp _)
            | (erw [Category.comp_id] at h2X; exact h2X.trans (Category.id_comp _))
            | (erw [Category.comp_id] at h2X; exact h2X)
        rw [h2X']
        have h2U' : (eU₂App b ((U.toSchPseudofunctor.map v).toFunctor.obj u)).hom =
            ((ΔU.naturality v).hom.toNatTrans.app u).snd ≫
              (U.toSchPseudofunctor.map v).toFunctor.map (eU₂App a u).hom := by
          simp only [π₂U, TauCeti.Stack.twoFiberProduct.snd] at h2U
          simp at h2U
          first
            | exact (Category.comp_id _).symm.trans h2U
            | (erw [Category.comp_id] at h2U; exact (Category.comp_id _).symm.trans h2U)
            | (erw [Category.comp_id] at h2U; exact h2U)
            | (erw [Category.id_comp] at h2U; exact h2U)
            | (erw [Category.id_comp, Category.comp_id] at h2U; exact h2U)
        rw [h2U', (j.app b).toFunctor.map_comp, Category.assoc, reassoc_of% hnatj2])
  -- Step 3: Build the representation of `U ×_{U ×_B U} h_T` from `X ×_{X ×_B X} h_T`.
  refine ⟨U.isGroupoid, twoFibreProduct_isGroupoid.{u, u + 1} pU pU U.isGroupoid U.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hDM.2.2 T (t ≫ jj)
  let F (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (ΔU.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (ΔX.app ⟨b⟩).toFunctor ((t ≫ jj).app ⟨b⟩).toFunctor :=
    { obj c :=
        { fst := (j.app ⟨b⟩).toFunctor.obj c.fst
          snd := c.snd
          iso := (θApp ⟨b⟩).symm.app c.fst ≪≫ (jj.app ⟨b⟩).toFunctor.mapIso c.iso }
      map {c₁ c₂} k :=
        { fst := (j.app ⟨b⟩).toFunctor.map k.fst
          snd := k.snd
          w := by
            have hnat := (θApp ⟨b⟩).inv.naturality k.fst
            simp only [Functor.comp_map] at hnat
            have hkw := congrArg ((jj.app ⟨b⟩).toFunctor.map) k.w
            rw [(jj.app ⟨b⟩).toFunctor.map_comp, (jj.app ⟨b⟩).toFunctor.map_comp] at hkw
            change (ΔX.app ⟨b⟩).toFunctor.map ((j.app ⟨b⟩).toFunctor.map k.fst) ≫
                (θApp ⟨b⟩).inv.app c₂.fst ≫ (jj.app ⟨b⟩).toFunctor.map c₂.iso.hom =
              ((θApp ⟨b⟩).inv.app c₁.fst ≫ (jj.app ⟨b⟩).toFunctor.map c₁.iso.hom) ≫
                (jj.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
            rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
            exact congrArg ((θApp ⟨b⟩).inv.app c₁.fst ≫ ·) hkw }
      map_id c := CategoricalPullback.hom_ext ((j.app ⟨b⟩).toFunctor.map_id c.fst) rfl
      map_comp k l := CategoricalPullback.hom_ext ((j.app ⟨b⟩).toFunctor.map_comp k.fst l.fst) rfl }
  have hF_equiv : ∀ b, (F b).IsEquivalence := fun b => by
    have : (j.app ⟨b⟩).toFunctor.Faithful := (openImmersion_fibrewise_ff j openImmersion b).1
    have : (j.app ⟨b⟩).toFunctor.Full := (openImmersion_fibrewise_ff j openImmersion b).2
    have : (jj.app ⟨b⟩).toFunctor.Faithful := (hjj_ff b).1
    have : (jj.app ⟨b⟩).toFunctor.Full := (hjj_ff b).2
    have : (F b).Faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => CategoricalPullback.hom_ext
      ((j.app ⟨b⟩).toFunctor.map_injective (congrArg CategoricalPullback.Hom.fst hk))
      (congrArg (fun m : (F b).obj c₁ ⟶ (F b).obj c₂ => m.snd) hk)⟩
    have : (F b).Full := ⟨fun {c₁ c₂} m => by
      let k₁ := (j.app ⟨b⟩).toFunctor.preimage m.fst
      have hk₁ : (j.app ⟨b⟩).toFunctor.map k₁ = m.fst := (j.app ⟨b⟩).toFunctor.map_preimage m.fst
      have hkw : (ΔU.app ⟨b⟩).toFunctor.map k₁ ≫ c₂.iso.hom =
          c₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := by
        apply (jj.app ⟨b⟩).toFunctor.map_injective
        rw [(jj.app ⟨b⟩).toFunctor.map_comp, (jj.app ⟨b⟩).toFunctor.map_comp]
        have hnat := (θApp ⟨b⟩).inv.naturality k₁
        simp only [Functor.comp_map] at hnat
        have hmw := m.w
        change (ΔX.app ⟨b⟩).toFunctor.map m.fst ≫
            (θApp ⟨b⟩).inv.app c₂.fst ≫ (jj.app ⟨b⟩).toFunctor.map c₂.iso.hom =
          ((θApp ⟨b⟩).inv.app c₁.fst ≫ (jj.app ⟨b⟩).toFunctor.map c₁.iso.hom) ≫
            (jj.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) at hmw
        rw [← hk₁, ← Category.assoc, hnat, Category.assoc] at hmw
        exact (cancel_epi ((θApp ⟨b⟩).inv.app c₁.fst)).1 (hmw.trans (Category.assoc _ _ _))
      exact ⟨⟨k₁, m.snd, hkw⟩, CategoricalPullback.hom_ext hk₁ rfl⟩⟩
    have : (F b).EssSurj := ⟨fun z => by
      let u₀ : U.toSchPseudofunctor.obj ⟨b⟩ := ((t.app ⟨b⟩).toFunctor.obj z.snd).fst
      let δ : z.fst ≅ (j.app ⟨b⟩).toFunctor.obj u₀ :=
        (eX₁App ⟨b⟩ z.fst).symm ≪≫ (π₁X.app ⟨b⟩).toFunctor.mapIso z.iso
      let γ' : (jj.app ⟨b⟩).toFunctor.obj ((ΔU.app ⟨b⟩).toFunctor.obj u₀) ≅
          (jj.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd) :=
        (θApp ⟨b⟩).app u₀ ≪≫ (ΔX.app ⟨b⟩).toFunctor.mapIso δ.symm ≪≫ z.iso
      let β : (ΔU.app ⟨b⟩).toFunctor.obj u₀ ≅ (t.app ⟨b⟩).toFunctor.obj z.snd :=
        (jj.app ⟨b⟩).toFunctor.preimageIso γ'
      refine ⟨⟨u₀, z.snd, β⟩, ⟨CategoricalPullback.mkIso δ.symm (Iso.refl z.snd) ?_⟩⟩
      change (ΔX.app ⟨b⟩).toFunctor.map δ.inv ≫ z.iso.hom =
        ((θApp ⟨b⟩).inv.app u₀ ≫ (jj.app ⟨b⟩).toFunctor.map β.hom) ≫
          (jj.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd))
      have hβ : (jj.app ⟨b⟩).toFunctor.map β.hom = γ'.hom := (jj.app ⟨b⟩).toFunctor.map_preimage γ'.hom
      rw [(t.app ⟨b⟩).toFunctor.map_id, (jj.app ⟨b⟩).toFunctor.map_id, Category.comp_id, hβ]
      simp [γ']⟩
    exact {}
  have hnatF : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔU t).map v.toLoc).toFunctor ⋙ F b' ≅
        F b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔX (t ≫ jj)).map v.toLoc).toFunctor := by
    intro b b' v
    refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (j.naturality v.toLoc)).app c.fst)
      (Iso.refl _)
      (by
        have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} ΔU t v c
        have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} ΔX (t ≫ jj) v ((F b).obj c)
        have hnatθ := congrArg (fun η => η.toNatTrans.app c.fst) (θ.inv.as.naturality v.toLoc)
        have hcomp_tjj := comp_naturality_inv_app t jj v.toLoc c.snd
        have hcomp_jΔX := Pseudofunctor.StrongTrans.comp_naturality_hom_app j ΔX v.toLoc c.fst
        have hcomp_ΔUjj := Pseudofunctor.StrongTrans.comp_naturality_hom_app ΔU jj v.toLoc c.fst
        change (ΔX.app ⟨b'⟩).toFunctor.map ((j.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
            (((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔX (t ≫ jj)).map v.toLoc).toFunctor.obj ((F b).obj c)).iso.hom =
          ((θApp ⟨b'⟩).inv.app ((U.toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
            (jj.app ⟨b'⟩).toFunctor.map
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔU t).map v.toLoc).toFunctor.obj c).iso.hom) ≫
            (jj.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (𝟙 _))
        rw [(t.app ⟨b'⟩).toFunctor.map_id, (jj.app ⟨b'⟩).toFunctor.map_id, Category.comp_id, h1, h2]
        simp only [F, Iso.trans_hom, Functor.mapIso_hom, (jj.app ⟨b'⟩).toFunctor.map_comp,
          Category.assoc, ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map_comp]
        have hnat_jj := (jj.naturality v.toLoc).hom.toNatTrans.naturality c.iso.hom
        change (jj.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU pU).map v.toLoc).toFunctor.map c.iso.hom) ≫
            (jj.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) =
          (jj.naturality v.toLoc).hom.toNatTrans.app ((ΔU.app ⟨b⟩).toFunctor.obj c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((jj.app ⟨b⟩).toFunctor.map c.iso.hom) at hnat_jj
        have hstep_tjj : (jj.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd) =
            (jj.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
              ((t ≫ jj).naturality v.toLoc).inv.toNatTrans.app c.snd := by
          rw [hcomp_tjj]
          have hhi := Cat.Hom.hom_inv_id_toNatTrans_app (jj.naturality v.toLoc) ((t.app ⟨b⟩).toFunctor.obj c.snd)
          rw [← Category.assoc, hhi, Category.id_comp]
        rw [hstep_tjj, reassoc_of% hnat_jj]
        have hstep_θ : (ΔX.app ⟨b'⟩).toFunctor.map ((j.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
            (ΔX.naturality v.toLoc).hom.toNatTrans.app ((j.app ⟨b⟩).toFunctor.obj c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((θApp ⟨b⟩).inv.app c.fst) =
            (θApp ⟨b'⟩).inv.app ((U.toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
              (jj.app ⟨b'⟩).toFunctor.map ((ΔU.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
              (jj.naturality v.toLoc).hom.toNatTrans.app ((ΔU.app ⟨b⟩).toFunctor.obj c.fst) := by
          change (θApp ⟨b'⟩).inv.app ((U.toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
              ((ΔU ≫ jj).naturality v.toLoc).hom.toNatTrans.app c.fst =
            ((j ≫ ΔX).naturality v.toLoc).hom.toNatTrans.app c.fst ≫
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((θApp ⟨b⟩).inv.app c.fst) at hnatθ
          rw [hcomp_ΔUjj, hcomp_jΔX] at hnatθ
          simpa [Category.assoc] using hnatθ.symm
        change (ΔX.app ⟨b'⟩).toFunctor.map ((j.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
            (ΔX.naturality v.toLoc).hom.toNatTrans.app ((j.app ⟨b⟩).toFunctor.obj c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((θApp ⟨b⟩).inv.app c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((jj.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
            ((t ≫ jj).naturality v.toLoc).inv.toNatTrans.app c.snd =
          (θApp ⟨b'⟩).inv.app ((U.toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst) ≫
            (jj.app ⟨b'⟩).toFunctor.map ((ΔU.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
            (jj.naturality v.toLoc).hom.toNatTrans.app ((ΔU.app ⟨b⟩).toFunctor.obj c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} p p).map v.toLoc).toFunctor.map ((jj.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
            ((t ≫ jj).naturality v.toLoc).inv.toNatTrans.app c.snd
        rw [reassoc_of% (reassoc_of% hstep_θ)])) ?_
    intro c₁ c₂ k
    apply CategoricalPullback.hom_ext
    · exact (j.naturality v.toLoc).hom.toNatTrans.naturality k.fst
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  let G (b : Scheme.{u}ᵒᵖ) :=
    letI := hF_equiv b
    (F b).asEquivalence.inverse
  have hG_equiv : ∀ b, (G b).IsEquivalence := fun b => by
    have := hF_equiv b
    exact (F b).asEquivalence.symm.isEquivalence_functor
  have hnatG : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔX (t ≫ jj)).map v.toLoc).toFunctor ⋙ G b' ≅
        G b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔU t).map v.toLoc).toFunctor := fun {b b'} v => by
    letI := hF_equiv b
    letI := hF_equiv b'
    exact Functor.isoWhiskerRight (Functor.leftUnitor _).symm (G b') ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (F b).asEquivalence.counitIso.symm _) (G b') ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) (G b') ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (G b) (hnatF v).symm) (G b') ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm (G b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (G b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ΔU t).map v.toLoc).toFunctor)
        (F b').asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _
  let R' : SpaceRep ΔU t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ G b
      isEquivalence := fun b => by
        have := R.isEquivalence b
        have := hG_equiv b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} v =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality v) (G b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hnatG v) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b x
    have := hF_equiv b
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)
    exact hom_eq (yoneda.obj T) ((F b).asEquivalence.counitIso.app c).hom.snd
  exact ⟨R', htoBase.symm ▸ hR⟩

end HodgeAtoms.Stack
