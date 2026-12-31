module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back an integral closed substack `U ⊆ g⁻¹(V)` along an étale surjective atlas
`q : h_B ⟶ Y ×_Z V` yields a reduced closed subscheme `i : B_U ↪ B` with an étale surjective atlas
`q_U : h_{B_U} ⟶ U` compatible with `q ≫ fst`, lifting every point of `B` over a generic point
image of `U`. -/
@[blueprint "stack_rational_flat_pullback_comp.closed_substack_etale_pullback"]
theorem closed_substack_etale_pullback
    {B0 : Scheme.{u}} {Y Z : StackOver B0}
    (g : StackOver.Hom Y Z)
    (V : IntegralClosedSubstack Z) (U : IntegralClosedSubstack Y)
    (hUV : IsContainedInInverseImage g.left V.W U.W)
    (B : Scheme.{u})
    (q : (schemeStack B).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Z).left))
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q) :
    ∃ (B_U : Scheme.{u}) (i : B_U ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion i)
      (_ : IsReduced B_U)
      (q_U : (schemeStack B_U).toSchPseudofunctor.StrongTrans U.W.toStack.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) q_U ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q_U ∧
      q_U.vcomp (U.W.inclusionOver Y).left =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Z).left)) ∧
      (∃ (R_U : HodgeAtoms.Stack.SpaceRep (U.W.inclusionOver Y).left
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Z).left)))
          (e_U : yoneda.obj B_U ≅ R_U.space),
          e_U.hom ≫ R_U.toBase = yoneda.map i ∧
            (∀ b : Scheme.{u}ᵒᵖ, (R_U.equiv b).IsEquivalence)) ∧
      (∀ b : B, IsSubstackGenericPointImage Y.X U.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X B
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Z).left)) b) →
        ∃ b₀ : B_U, i.base b₀ = b) := by
  classical
  let qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Z).left)
  let PU : Y.X.toSchPseudofunctor.ObjectProperty := U.W.objects
  let PV : Z.X.toSchPseudofunctor.ObjectProperty := V.W.objects
  let : PU.IsClosedUnderMapObj := U.W.isClosedUnderMapObj
  let : PV.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
  let ιU : StackInGroupoids.Hom U.W.toStack Y.X := (U.W.inclusionOver Y).left
  let ιV : StackInGroupoids.Hom V.W.toStack Z.X := (V.W.inclusionOver Z).left
  have hU_closed : IsClosedImmersion (X := U.W.toStack) (Y := Y.X) ιU :=
    U.W.isClosedImmersion
  -- Pull back ιU along qY : h_B ⟶ Y to get a closed subscheme i : B_U ↪ B.
  obtain ⟨R_U, hRU_closed⟩ := hU_closed.2.2 B qY
  obtain ⟨B_U, i, fstU, hpbU⟩ := hRU_closed.1 (𝟙 (yoneda.obj B))
  have hi_closed : AlgebraicGeometry.IsClosedImmersion i :=
    hRU_closed.2 (𝟙 (yoneda.obj B)) fstU i hpbU
  have : IsIso fstU := hpbU.isIso_fst_of_isIso
  let eU : yoneda.obj B_U ≅ R_U.space := asIso fstU
  have heU : eU.hom ≫ R_U.toBase = yoneda.map i := by
    simpa [eU, asIso_hom] using hpbU.w
  let iMap : (schemeStack B_U).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
  let iqY : StackInGroupoids.Hom (schemeStack B_U) Y.X := iMap.vcomp qY
  have hpt_eq : ∀ {S₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S₀).toSchPseudofunctor.obj ⟨b⟩},
      pt (yoneda.obj S₀) x = pt (yoneda.obj S₀) y → x = y := by
    intro S₀ b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun m => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S₀)))) h
  have subScheme : ∀ {S₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack S₀).toSchPseudofunctor.obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro S₀ b x y m₁ m₂
    have hxy : x = y := hpt_eq (hom_eq (yoneda.obj S₀) m₁)
    subst hxy
    cases m₁ with | mk m₁ => cases m₂ with | mk m₂ =>
    cases m₁; cases m₂; rfl
  have hmem_U : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack B_U).toSchPseudofunctor.obj T),
      U.W.objects.prop T ((iqY.app T).toFunctor.obj w) := by
    rintro ⟨b⟩ ⟨⟨k⟩⟩
    have : (PU.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      U.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩
    let c := (R_U.equiv b).obj
      (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from ⟨⟨eU.hom.app b k⟩⟩)
    have hcsnd : c.snd = (iMap.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from ⟨⟨k⟩⟩) := by
      apply hpt_eq
      change R_U.toBase.app b (eU.hom.app b k) = k ≫ i
      have hhe := congrArg (fun η => η.app b k) heU
      simpa using hhe
    have hiso : (ιU.app ⟨b⟩).toFunctor.obj c.fst ≅
        (iqY.app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.unop ⟶ B_U)) from ⟨⟨k⟩⟩) :=
      c.iso ≪≫ (qY.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
    exact (PU.prop ⟨b⟩).prop_of_iso hiso c.fst.property
  let q_U : StackInGroupoids.Hom (schemeStack B_U) U.W.toStack := U.W.lift iqY hmem_U
  have hqU_eq : q_U.vcomp ιU = iqY := U.W.lift_comp_inclusion iqY hmem_U
  -- Build j_U : U.W.toStack ⟶ Y ×_Z V using hUV : U ⊆ g⁻¹(V).
  let jU_app (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      U.W.toStack.toSchPseudofunctor.obj b ⟶ (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ιV).obj b :=
    Cat.Hom.ofFunctor
      { obj := fun u => ⟨u.obj, ⟨(g.left.app b).toFunctor.obj u.obj,
            (isContainedInInverseImage_iff g.left V.W U.W).mp hUV b u.obj u.property⟩,
          Iso.refl _⟩
        map := fun k =>
          ⟨k.hom, ObjectProperty.homMk ((g.left.app b).toFunctor.map k.hom),
            (Category.comp_id _).trans (Category.id_comp _).symm⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · apply (PV.prop b).fullyFaithfulι.map_injective
            exact (g.left.app b).toFunctor.map_id _
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext
          · rfl
          · apply (PV.prop b).fullyFaithfulι.map_injective
            exact (g.left.app b).toFunctor.map_comp _ _ }
  let jU_nat {a₀ b₀ : LocallyDiscrete Scheme.{u}ᵒᵖ} (w : a₀ ⟶ b₀) :
      U.W.toStack.toSchPseudofunctor.map w ≫ jU_app b₀ ≅
        jU_app a₀ ≫ (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ιV).map w :=
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun u => CategoricalPullback.mkIso (Iso.refl _)
        ((PV.prop b₀).fullyFaithfulι.preimageIso
          ((Cat.Hom.toNatIso (g.left.naturality w)).app u.obj))
        (by
          have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} g.left ιV w.as ((jU_app a₀).toFunctor.obj u)
          change (g.left.app b₀).toFunctor.map (𝟙 _) ≫
              (((TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ιV).map w).toFunctor.obj ((jU_app a₀).toFunctor.obj u)).iso.hom =
            𝟙 _ ≫ (g.left.naturality w).hom.toNatTrans.app u.obj
          rw [(g.left.app b₀).toFunctor.map_id, Category.id_comp, Category.id_comp]
          erw [hiso]
          change (g.left.naturality w).hom.toNatTrans.app u.obj ≫
              (Z.X.toSchPseudofunctor.map w).toFunctor.map (𝟙 _) ≫ 𝟙 _ = _
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
          erw [Category.comp_id]))
      (fun {u₁ u₂} k => by
        apply CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · apply (PV.prop b₀).fullyFaithfulι.map_injective
          exact (Cat.Hom.toNatIso (g.left.naturality w)).hom.naturality k.hom))
  let j_U : U.W.toStack.toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ιV) :=
    { app := jU_app
      naturality := @jU_nat
      naturality_naturality := fun {a₀ b₀ w₁ w₂} η => by
        obtain rfl : w₁ = w₂ := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext u
        apply CategoricalPullback.hom_ext
        · simp
        · apply (PV.prop b₀).fullyFaithfulι.map_injective; simp
      naturality_id := fun a₀ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext u
        let ju := (jU_app a₀).toFunctor.obj u
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ ((twoFibreProductMapId.{u, u + 1} g.left ιV a₀.as).hom.app ju).fst =
            (Y.X.toSchPseudofunctor.mapId a₀).hom.toNatTrans.app u.obj ≫ 𝟙 _ ≫ 𝟙 _
          rw [(twoFibreProductMapId_app.{u, u + 1} g.left ιV a₀.as ju).1, Category.id_comp]
          simp only [Category.comp_id]
          rfl
        · apply (PV.prop a₀).fullyFaithfulι.map_injective
          have hg := Pseudofunctor.StrongTrans.naturality_id_hom_app g.left a₀ u.obj
          have h1 : (ιV.app a₀).toFunctor.map
              ((twoFibreProductMapId.{u, u + 1} g.left ιV a₀.as).hom.app ju).snd =
              (Z.X.toSchPseudofunctor.mapId a₀).hom.toNatTrans.app ((g.left.app a₀).toFunctor.obj u.obj) := by
            rw [(twoFibreProductMapId_app.{u, u + 1} g.left ιV a₀.as ju).2.1]; rfl
          change (g.left.naturality (𝟙 a₀)).hom.toNatTrans.app u.obj ≫
              (ιV.app a₀).toFunctor.map ((twoFibreProductMapId.{u, u + 1} g.left ιV a₀.as).hom.app ju).snd =
            (g.left.app a₀).toFunctor.map ((Y.X.toSchPseudofunctor.mapId a₀).hom.toNatTrans.app u.obj) ≫
              𝟙 _ ≫ 𝟙 _
          rw [h1, hg, Category.assoc]
          erw [Cat.Hom.inv_hom_id_toNatTrans_app]
          simp only [Category.comp_id]
          erw [Category.comp_id]
          rfl
      naturality_comp := fun {a₀ b₀ c₀} w₁ w₂ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext u
        let ju := (jU_app a₀).toFunctor.obj u
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} g.left ιV w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app ju).fst =
            (Y.X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app u.obj ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
              (Y.X.toSchPseudofunctor.map w₂).toFunctor.map (𝟙 _) ≫ 𝟙 _
          rw [(twoFibreProductMapComp_app.{u, u + 1} g.left ιV w₁.as w₂.as ju).1,
            CategoryTheory.Functor.map_id, Category.id_comp]
          simp only [Category.comp_id]
          erw [Category.comp_id, Category.comp_id, Category.comp_id, Category.comp_id]
          rfl
        · apply (PV.prop c₀).fullyFaithfulι.map_injective
          have hg := Pseudofunctor.StrongTrans.naturality_comp_hom_app g.left w₁ w₂ u.obj
          have h1 : (ιV.app c₀).toFunctor.map
              ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} g.left ιV w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app ju).snd =
              (Z.X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app
                ((g.left.app a₀).toFunctor.obj u.obj) := by
            rw [(twoFibreProductMapComp_app.{u, u + 1} g.left ιV w₁.as w₂.as ju).2.1]; rfl
          change (g.left.naturality (w₁ ≫ w₂)).hom.toNatTrans.app u.obj ≫
              (ιV.app c₀).toFunctor.map ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} g.left ιV w₁.as w₂.as (w₁.as ≫ w₂.as) rfl).hom.app ju).snd =
            (g.left.app c₀).toFunctor.map ((Y.X.toSchPseudofunctor.mapComp w₁ w₂).hom.toNatTrans.app u.obj) ≫
              𝟙 _ ≫ (g.left.naturality w₂).hom.toNatTrans.app
                ((Y.X.toSchPseudofunctor.map w₁).toFunctor.obj u.obj) ≫
              𝟙 _ ≫ (Z.X.toSchPseudofunctor.map w₂).toFunctor.map
                ((g.left.naturality w₁).hom.toNatTrans.app u.obj) ≫ 𝟙 _
          rw [h1, hg, Category.assoc, Category.assoc, Category.assoc]
          erw [Cat.Hom.inv_hom_id_toNatTrans_app]
          simp only [Category.comp_id, Category.id_comp]
          erw [Category.comp_id]
          rfl }
  -- Transport IsRepresentableWith from q to q_U.
  have hrep_transport : ∀ {Q : BaseHomProperty.{u}},
      IsRepresentableWith Q q → IsRepresentableWith Q q_U := by
    intro Q hQ
    refine ⟨(schemeStack B_U).isGroupoid, U.W.toStack.isGroupoid, fun T t => ?_⟩
    obtain ⟨Rq, hRq⟩ := hQ.2.2 T (t.vcomp j_U)
    have hffU : ∀ b : Scheme.{u}ᵒᵖ, (ιU.app ⟨b⟩).toFunctor.FullyFaithful :=
      fun b => (PU.prop ⟨b⟩).fullyFaithfulι
    have hffV : ∀ b : Scheme.{u}ᵒᵖ, (ιV.app ⟨b⟩).toFunctor.FullyFaithful :=
      fun b => (PV.prop ⟨b⟩).fullyFaithfulι
    let EU (b : Scheme.{u}ᵒᵖ) :=
      let : (R_U.equiv b).IsEquivalence := R_U.isEquivalence b
      (R_U.equiv b).asEquivalence
    let fwdObj (b : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (q_U.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
        CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor :=
      let qc := (q.app ⟨b⟩).toFunctor.obj ((iMap.app ⟨b⟩).toFunctor.obj c.fst)
      ⟨(iMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd,
        CategoricalPullback.mkIso ((ιU.app ⟨b⟩).toFunctor.mapIso c.iso)
          ((hffV b).preimageIso
            (qc.iso.symm ≪≫ (g.left.app ⟨b⟩).toFunctor.mapIso ((ιU.app ⟨b⟩).toFunctor.mapIso c.iso)))
          (by
            change (g.left.app ⟨b⟩).toFunctor.map ((ιU.app ⟨b⟩).toFunctor.map c.iso.hom) ≫ 𝟙 _ =
              qc.iso.hom ≫ (ιV.app ⟨b⟩).toFunctor.map
                ((hffV b).preimage (X := qc.snd)
                  (Y := ((j_U.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd)).snd)
                  (qc.iso.inv ≫ (g.left.app ⟨b⟩).toFunctor.map ((ιU.app ⟨b⟩).toFunctor.map c.iso.hom)))
            rw [(hffV b).map_preimage, Category.comp_id, ← Category.assoc, Iso.hom_inv_id,
              Category.id_comp])⟩
    let forward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q_U.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor :=
      { obj := fwdObj b
        map := fun {c₁ c₂} k =>
          have hfst_w : ((q.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map k.fst)).fst ≫
              (ιU.app ⟨b⟩).toFunctor.map c₂.iso.hom =
            (ιU.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫
              (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := by
            have hw := congrArg (ιU.app ⟨b⟩).toFunctor.map k.w
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hw
            exact hw
          ⟨(iMap.app ⟨b⟩).toFunctor.map k.fst, k.snd, by
            apply CategoricalPullback.hom_ext
            · exact hfst_w
            · apply (hffV b).map_injective
              have h1 := ((q.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map k.fst) ≫
                (fwdObj b c₂).iso.hom).w
              have h2 := ((fwdObj b c₁).iso.hom ≫ ((t.vcomp j_U).app ⟨b⟩).toFunctor.map k.snd).w
              have : IsIso ((q.app ⟨b⟩).toFunctor.obj ((iMap.app ⟨b⟩).toFunctor.obj c₁.fst)).iso.hom :=
                inferInstance
              exact (cancel_epi ((q.app ⟨b⟩).toFunctor.obj ((iMap.app ⟨b⟩).toFunctor.obj c₁.fst)).iso.hom).mp
                (h1.symm.trans ((congrArg (fun m => (g.left.app ⟨b⟩).toFunctor.map m ≫ 𝟙 _) hfst_w).trans h2))⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _ }
    let qObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor) :
        CategoricalPullback (ιU.app ⟨b⟩).toFunctor (qY.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst,
        (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso d.iso.symm⟩
    let rObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_U.space).obj ⟨b⟩ :=
      (EU b).inverse.obj (qObj b d)
    let uBU (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor) :
        (schemeStack B_U).toSchPseudofunctor.obj ⟨b⟩ :=
      ⟨⟨eU.inv.app b (pt R_U.space (rObj b d))⟩⟩
    have hi_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor),
        (iMap.app ⟨b⟩).toFunctor.obj (uBU b d) = d.fst := by
      intro b d
      apply hpt_eq
      change (yoneda.map i).app b (eU.inv.app b (pt R_U.space (rObj b d))) = pt (yoneda.obj B) d.fst
      have hhe := congrArg (fun η => η.app b (eU.inv.app b (pt R_U.space (rObj b d)))) heU.symm
      have hinv : eU.hom.app b (eU.inv.app b (pt R_U.space (rObj b d))) = pt R_U.space (rObj b d) :=
        congrArg (fun η => η.app b (pt R_U.space (rObj b d))) eU.inv_hom_id
      have hcounit : pt (yoneda.obj B) ((R_U.equiv b).obj (rObj b d)).snd = pt (yoneda.obj B) d.fst :=
        hom_eq (yoneda.obj B) ((EU b).counitIso.app (qObj b d)).hom.snd
      have hmk : (⟨⟨pt R_U.space (rObj b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_U.space).obj ⟨b⟩) = rObj b d := by
        rcases rObj b d with ⟨⟨x⟩⟩; rfl
      calc (yoneda.map i).app b (eU.inv.app b (pt R_U.space (rObj b d)))
          = R_U.toBase.app b (eU.hom.app b (eU.inv.app b (pt R_U.space (rObj b d)))) := hhe
        _ = R_U.toBase.app b (pt R_U.space (rObj b d)) := congrArg (R_U.toBase.app b) hinv
        _ = pt (yoneda.obj B) ((R_U.equiv b).obj (rObj b d)).snd :=
            congrArg (fun z => pt (yoneda.obj B) ((R_U.equiv b).obj z).snd) hmk
        _ = pt (yoneda.obj B) d.fst := hcounit
    let backward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (q_U.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun d =>
          ⟨uBU b d, d.snd, (hffU b).preimageIso
            ((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b d)) ≪≫
              (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso d.iso)⟩
        map := fun {d₁ d₂} k =>
          have hkw : (qY.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom.fst =
              d₁.iso.hom.fst ≫ (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := by
            have h := congrArg CategoricalPullback.Hom.fst k.w
            rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at h
            exact h
          have hqObj : qObj b d₁ ⟶ qObj b d₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                show (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv.fst =
                  d₁.iso.inv.fst ≫ (qY.app ⟨b⟩).toFunctor.map k.fst
                have hinv1 : d₁.iso.inv.fst ≫ d₁.iso.hom.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst d₁.iso.inv_hom_id
                have hinv2 : d₂.iso.hom.fst ≫ d₂.iso.inv.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst d₂.iso.hom_inv_id
                calc (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv.fst
                    = (d₁.iso.inv.fst ≫ d₁.iso.hom.fst) ≫
                        (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv.fst := by
                          rw [hinv1, Category.id_comp]
                  _ = d₁.iso.inv.fst ≫ (d₁.iso.hom.fst ≫
                        (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv.fst := by
                          rw [Category.assoc, Category.assoc]
                  _ = d₁.iso.inv.fst ≫ ((qY.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom.fst) ≫ d₂.iso.inv.fst := by
                        rw [← hkw]
                  _ = d₁.iso.inv.fst ≫ (qY.app ⟨b⟩).toFunctor.map k.fst := by
                        rw [Category.assoc, hinv2]; erw [Category.comp_id] }
          have hr : pt R_U.space (rObj b d₁) = pt R_U.space (rObj b d₂) :=
            hom_eq R_U.space ((EU b).inverse.map hqObj)
          have hu : uBU b d₁ = uBU b d₂ := by
            change (⟨⟨eU.inv.app b (pt R_U.space (rObj b d₁))⟩⟩ :
              ULift.{u + 1} (Discrete (b.unop ⟶ B_U))) = ⟨⟨eU.inv.app b (pt R_U.space (rObj b d₂))⟩⟩
            rw [hr]
          { fst := eqToHom hu
            snd := k.snd
            w := (hffU b).map_injective (by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
              rw [(hffU b).map_preimage, (hffU b).map_preimage]
              change (qY.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
                  ((qY.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d₂)) ≫ d₂.iso.hom.fst) =
                ((qY.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d₁)) ≫ d₁.iso.hom.fst) ≫
                  (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
                show (iMap.app ⟨b⟩).toFunctor.map (eqToHom hu) ≫ eqToHom (hi_eq b d₂) =
                    eqToHom (hi_eq b d₁) ≫ k.fst from subScheme _ _,
                CategoryTheory.Functor.map_comp, Category.assoc, hkw, Category.assoc]) }
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _ }
    let pbEquivU (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (q_U.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (q.app ⟨b⟩).toFunctor ((t.vcomp j_U).app ⟨b⟩).toFunctor :=
      { functor := forward b
        inverse := backward b
        unitIso := NatIso.ofComponents (fun c => by
          have hcfst : c.fst = uBU b ((forward b).obj c) := by
            rcases c with ⟨⟨⟨k⟩⟩, s, iso⟩
            let d := (forward b).obj ⟨⟨⟨k⟩⟩, s, iso⟩
            let z := (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from
              ⟨⟨eU.hom.app b k⟩⟩)
            have hzsnd : z.snd = d.fst := by
              apply hpt_eq
              change R_U.toBase.app b (eU.hom.app b k) = k ≫ i
              have hhe := congrArg (fun η => η.app b k) heU
              simpa using hhe
            let m : z ⟶ qObj b d :=
              { fst := (hffU b).preimage
                  (z.iso.hom ≫ (qY.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                    (ιU.app ⟨b⟩).toFunctor.map iso.hom)
                snd := eqToHom hzsnd
                w := by
                  show (ιU.app ⟨b⟩).toFunctor.map ((hffU b).preimage _) ≫
                      (ιU.app ⟨b⟩).toFunctor.map iso.inv =
                    z.iso.hom ≫ (qY.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
                  rw [(hffU b).map_preimage, Category.assoc, Category.assoc,
                    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
                    CategoryTheory.Functor.map_id]
                  erw [Category.comp_id] }
            let m' : (R_U.equiv b).obj (show ULift.{u + 1} (Discrete (R_U.space.obj b)) from
                ⟨⟨eU.hom.app b k⟩⟩) ⟶ (R_U.equiv b).obj (rObj b d) :=
              m ≫ ((EU b).counitIso.app (qObj b d)).inv
            have hreq : eU.hom.app b k = pt R_U.space (rObj b d) :=
              let : (R_U.equiv b).IsEquivalence := R_U.isEquivalence b
              hom_eq R_U.space ((R_U.equiv b).preimage m')
            have hkeq : k = eU.inv.app b (pt R_U.space (rObj b d)) := by
              rw [← hreq]
              exact (congrArg (fun η => η.app b k) eU.hom_inv_id).symm
            exact congrArg (fun m => (⟨⟨m⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ B_U)))) hkeq
          refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
          apply (hffU b).map_injective
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          have hmp := (hffU b).map_preimage
            (X := (q_U.app ⟨b⟩).toFunctor.obj (uBU b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b ((forward b).obj c))) ≪≫
              (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso
                ((forward b).obj c).iso).hom)
          change (qY.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              (ιU.app ⟨b⟩).toFunctor.map ((hffU b).preimage
                (X := (q_U.app ⟨b⟩).toFunctor.obj (uBU b ((forward b).obj c)))
                (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
                (((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b ((forward b).obj c))) ≪≫
                  (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso
                    ((forward b).obj c).iso).hom)) =
            (ιU.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          rw [hmp]
          change (qY.app ⟨b⟩).toFunctor.map ((iMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              ((qY.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b ((forward b).obj c))) ≫
                (ιU.app ⟨b⟩).toFunctor.map c.iso.hom) =
            (ιU.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (ιU.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
            ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            show (iMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst) ≫
                eqToHom (hi_eq b ((forward b).obj c)) = 𝟙 _ from subScheme _ _,
            CategoryTheory.Functor.map_id, Category.id_comp]) (fun _ => by
          apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
        counitIso := NatIso.ofComponents (fun d =>
          CategoricalPullback.mkIso (eqToIso (hi_eq b d)) (Iso.refl _) (by
            have hmpU := (hffU b).map_preimage
              (X := (q_U.app ⟨b⟩).toFunctor.obj (uBU b d))
              (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
              (((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b d)) ≪≫
                (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso
                  d.iso).hom)
            apply CategoricalPullback.hom_ext
            · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
              change ((q.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d))).fst ≫ d.iso.hom.fst =
                (ιU.app ⟨b⟩).toFunctor.map ((hffU b).preimage
                  (X := (q_U.app ⟨b⟩).toFunctor.obj (uBU b d))
                  (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                  (((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b d)) ≪≫
                    (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso
                      d.iso).hom)) ≫
                  (((t.vcomp j_U).app ⟨b⟩).toFunctor.map (𝟙 d.snd)).fst
              rw [hmpU, ((t.vcomp j_U).app ⟨b⟩).toFunctor.map_id]
              exact (Category.comp_id _).symm
            · apply (hffV b).map_injective
              rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd,
                CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              let q_u := (q.app ⟨b⟩).toFunctor.obj ((iMap.app ⟨b⟩).toFunctor.obj (uBU b d))
              have hmpV := (hffV b).map_preimage
                (X := q_u.snd)
                (Y := ((j_U.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj d.snd)).snd)
                ((q_u.iso.symm ≪≫
                  (g.left.app ⟨b⟩).toFunctor.mapIso
                    ((ιU.app ⟨b⟩).toFunctor.mapIso ((backward b).obj d).iso)).hom)
              change (ιV.app ⟨b⟩).toFunctor.map ((q.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d))).snd ≫
                  (ιV.app ⟨b⟩).toFunctor.map d.iso.hom.snd =
                (ιV.app ⟨b⟩).toFunctor.map ((hffV b).preimage
                  (X := q_u.snd)
                  (Y := ((j_U.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj d.snd)).snd)
                  ((q_u.iso.symm ≪≫
                    (g.left.app ⟨b⟩).toFunctor.mapIso
                      ((ιU.app ⟨b⟩).toFunctor.mapIso ((backward b).obj d).iso)).hom)) ≫
                  (ιV.app ⟨b⟩).toFunctor.map (((t.vcomp j_U).app ⟨b⟩).toFunctor.map (𝟙 d.snd)).snd
              rw [hmpV, ((t.vcomp j_U).app ⟨b⟩).toFunctor.map_id]
              change _ = (q_u.iso.inv ≫
                  (g.left.app ⟨b⟩).toFunctor.map
                    ((ιU.app ⟨b⟩).toFunctor.map ((hffU b).preimage
                      (X := (q_U.app ⟨b⟩).toFunctor.obj (uBU b d))
                      (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                      (((qY.app ⟨b⟩).toFunctor.mapIso (eqToIso (hi_eq b d)) ≪≫
                        (CategoricalPullback.π₁ (g.left.app ⟨b⟩).toFunctor (ιV.app ⟨b⟩).toFunctor).mapIso
                          d.iso).hom)))) ≫
                  (ιV.app ⟨b⟩).toFunctor.map (𝟙 (((t.vcomp j_U).app ⟨b⟩).toFunctor.obj d.snd).snd)
              rw [hmpU, CategoryTheory.Functor.map_id]
              erw [Category.comp_id]
              have hqw : (g.left.app ⟨b⟩).toFunctor.map
                  ((qY.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d))) ≫
                  ((q.app ⟨b⟩).toFunctor.obj d.fst).iso.hom =
                q_u.iso.hom ≫
                  (ιV.app ⟨b⟩).toFunctor.map ((q.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d))).snd :=
                ((q.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d))).w
              have hdw : (g.left.app ⟨b⟩).toFunctor.map d.iso.hom.fst ≫ 𝟙 _ =
                  ((q.app ⟨b⟩).toFunctor.obj d.fst).iso.hom ≫ (ιV.app ⟨b⟩).toFunctor.map d.iso.hom.snd :=
                d.iso.hom.w
              have hdw' : (g.left.app ⟨b⟩).toFunctor.map d.iso.hom.fst =
                  ((q.app ⟨b⟩).toFunctor.obj d.fst).iso.hom ≫ (ιV.app ⟨b⟩).toFunctor.map d.iso.hom.snd :=
                (Category.comp_id _).symm.trans hdw
              change _ = q_u.iso.inv ≫ (g.left.app ⟨b⟩).toFunctor.map
                  ((qY.app ⟨b⟩).toFunctor.map (eqToHom (hi_eq b d)) ≫ d.iso.hom.fst)
              rw [CategoryTheory.Functor.map_comp, hdw', ← Category.assoc ((g.left.app ⟨b⟩).toFunctor.map _),
                hqw, Category.assoc, ← Category.assoc q_u.iso.inv, Iso.inv_hom_id, Category.id_comp]))
          (fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
    have hForwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u ⋙ forward b' ≅
          forward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (t.vcomp j_U) u := by
      intro b b' u
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso ((Cat.Hom.toNatIso (iMap.naturality u.toLoc)).app c.fst)
          (Iso.refl _) ?_) (fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
      have hcomp_nat_inv : ∀ (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
          ((t.vcomp j_U).naturality u.toLoc).inv.toNatTrans.app x =
            (j_U.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x) ≫
              (j_U.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x) := by
        intro x
        have hcomp : ((t.vcomp j_U).naturality u.toLoc).hom.toNatTrans.app x =
            (j_U.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x) ≫
              (j_U.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app t j_U u.toLoc x
        have hcan : ((t.vcomp j_U).naturality u.toLoc).hom.toNatTrans.app x ≫
            ((j_U.naturality u.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x) ≫
              (j_U.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x)) = 𝟙 _ := by
          rw [hcomp, Category.assoc, ← Category.assoc ((j_U.naturality u.toLoc).hom.toNatTrans.app _),
            Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp,
            ← CategoryTheory.Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
            CategoryTheory.Functor.map_id]
          rfl
        have : IsIso (((t.vcomp j_U).naturality u.toLoc).hom.toNatTrans.app x) :=
          ⟨⟨((t.vcomp j_U).naturality u.toLoc).inv.toNatTrans.app x,
            Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩⟩
        exact (cancel_epi (((t.vcomp j_U).naturality u.toLoc).hom.toNatTrans.app x)).mp
          ((Cat.Hom.hom_inv_id_toNatTrans_app _ _).trans hcan.symm)
      have h1_fst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (t.vcomp j_U) u).obj ((forward b).obj c)).iso.hom.fst =
          ((q.naturality u.toLoc).hom.toNatTrans.app ((iMap.app ⟨b⟩).toFunctor.obj c.fst)).fst ≫
            (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((ιU.app ⟨b⟩).toFunctor.map c.iso.hom) ≫
            (ιU.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) := by
        have h := congrArg CategoricalPullback.Hom.fst
          (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q (t.vcomp j_U) u ((forward b).obj c))
        rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst, hcomp_nat_inv c.snd,
          CategoricalPullback.comp_fst] at h
        change _ = _ ≫ _ ≫ (𝟙 _ ≫ _) at h
        rwa [Category.id_comp] at h
      have hqU_nat : (ιU.app ⟨b'⟩).toFunctor.map ((q_U.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (qY.app ⟨b'⟩).toFunctor.map ((iMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            ((q.naturality u.toLoc).hom.toNatTrans.app ((iMap.app ⟨b⟩).toFunctor.obj c.fst)).fst := by
        have hl : (ιU.app ⟨b'⟩).toFunctor.map ((q_U.naturality u.toLoc).hom.toNatTrans.app c.fst) =
            (iqY.naturality u.toLoc).hom.toNatTrans.app c.fst := rfl
        have hqY_nat : (qY.naturality u.toLoc).hom.toNatTrans.app ((iMap.app ⟨b⟩).toFunctor.obj c.fst) =
            ((q.naturality u.toLoc).hom.toNatTrans.app ((iMap.app ⟨b⟩).toFunctor.obj c.fst)).fst :=
          (Pseudofunctor.StrongTrans.comp_naturality_hom_app q
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left ιV) u.toLoc _).trans (Category.comp_id _)
        exact hl.trans ((Pseudofunctor.StrongTrans.comp_naturality_hom_app iMap qY u.toLoc c.fst).trans
          (congrArg (_ ≫ ·) hqY_nat))
      have h2fp_qU : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).iso.hom =
          (q_U.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (U.W.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd :=
        twoFibreProduct_map_obj_iso_hom.{u, u + 1} q_U t u c
      have hfst_goal :
          ((q.app ⟨b'⟩).toFunctor.map ((iMap.naturality u.toLoc).hom.toNatTrans.app c.fst)).fst ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (t.vcomp j_U) u).obj ((forward b).obj c)).iso.hom.fst =
          (ιU.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).iso.hom ≫
            (((t.vcomp j_U).app ⟨b'⟩).toFunctor.map (𝟙 _)).fst := by
        rw [((t.vcomp j_U).app ⟨b'⟩).toFunctor.map_id]
        change _ = (ιU.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).iso.hom ≫ 𝟙 _
        rw [Category.comp_id, h1_fst, h2fp_qU,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hqU_nat, Category.assoc]
        rfl
      apply CategoricalPullback.hom_ext
      · exact hfst_goal
      · apply (hffV b').map_injective
        have hiso_eq : ∀ {o₁ o₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left ιV).obj ⟨b'⟩} (α β : o₁ ⟶ o₂),
            α.fst = β.fst → (ιV.app ⟨b'⟩).toFunctor.map α.snd = (ιV.app ⟨b'⟩).toFunctor.map β.snd := by
          intro o₁ o₂ α β hfst
          have hα := α.w
          have hβ := β.w
          have : IsIso o₁.iso.hom := inferInstance
          exact (cancel_epi o₁.iso.hom).mp (hα.symm.trans
            ((congrArg (fun k => (g.left.app ⟨b'⟩).toFunctor.map k ≫ o₂.iso.hom) hfst).trans hβ))
        let lhs : (q.app ⟨b'⟩).toFunctor.obj ((iMap.app ⟨b'⟩).toFunctor.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).fst) ⟶
            ((t.vcomp j_U).app ⟨b'⟩).toFunctor.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).snd :=
          (q.app ⟨b'⟩).toFunctor.map ((iMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (t.vcomp j_U) u).obj ((forward b).obj c)).iso.hom
        let rhs : (q.app ⟨b'⟩).toFunctor.obj ((iMap.app ⟨b'⟩).toFunctor.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).fst) ⟶
            ((t.vcomp j_U).app ⟨b'⟩).toFunctor.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c).snd :=
          ((forward b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u).obj c)).iso.hom ≫
            ((t.vcomp j_U).app ⟨b'⟩).toFunctor.map (𝟙 _)
        exact hiso_eq lhs rhs hfst_goal
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (t.vcomp j_U) u ⋙ backward b' ≅
          backward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u := fun u =>
      (CategoryTheory.Functor.leftUnitor _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (pbEquivU _).counitIso.symm _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (backward _)
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (hForwardNat u).symm (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q_U t u)
              (pbEquivU _).unitIso.symm ≪≫
            CategoryTheory.Functor.rightUnitor _)
    let R' : SpaceRep q_U t :=
      { space := Rq.space
        isAlgebraicSpace := Rq.isAlgebraicSpace
        equiv := fun b => Rq.equiv b ⋙ (pbEquivU b).inverse
        isEquivalence := fun b =>
          let : (Rq.equiv b).IsEquivalence := Rq.isEquivalence b
          ((Rq.equiv b).asEquivalence.trans (pbEquivU b).symm).isEquivalence_functor
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun x =>
              (pbEquivU b').inverse.mapIso ((Rq.naturality u).app x) ≪≫
                (hBackwardNat u).app ((Rq.equiv b).obj x))
            (fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
    have hbase : R'.toBase = Rq.toBase := by ext b x; rfl
    exact ⟨R', hbase.symm ▸ hRq⟩
  have hqUE : IsRepresentableWith (HoldsViaSome @Etale) q_U := hrep_transport hqE
  have hqUS : IsRepresentableWith (HoldsViaSome @Surjective) q_U := hrep_transport hqS
  have hBU_red : IsReduced B_U := U.etaleAtlases_reduced B_U q_U hqUE hqUS
  refine ⟨B_U, i, hi_closed, hBU_red, q_U, hqUE, hqUS, hqU_eq, ?_, ?_⟩
  · refine ⟨R_U, eU, heU, ?_⟩
    intro b
    exact R_U.isEquivalence b
  -- Lift any point b : B with qY(b) a generic point image of U to b₀ : B_U with i(b₀) = b.
  intro b ⟨T, tU, xT, _, ht_eq⟩
  let kb := B.residueField b
  let kT := T.residueField xT
  have hmem_b : U.W.objects.prop ⟨op (Spec kb)⟩
      ((qY.app ⟨op (Spec kb)⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec kb ⟶ B)) from ⟨⟨B.fromSpecResidueField b⟩⟩)) := by
    have hptB : dmFiniteTypeProperStacks.pointOfScheme Y.X B qY b =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨Spec kb, ⟨kb, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (qY.app ⟨op (Spec kb)⟩).toFunctor.obj ⟨⟨B.fromSpecResidueField b⟩⟩⟩) := by
      refine Quot.sound ⟨Spec kb, ⟨kb, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (Cat.Hom.toNatIso (qY.naturality (B.fromSpecResidueField b).op.toLoc)).symm.app ⟨⟨𝟙 B⟩⟩ ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).symm.app _
    have hptT : dmFiniteTypeProperStacks.pointOfScheme Y.X T (tU.vcomp ιU) xT =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨Spec kT, ⟨kT, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            ((tU.vcomp ιU).app ⟨op (Spec kT)⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField xT⟩⟩⟩) := by
      refine Quot.sound ⟨Spec kT, ⟨kT, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).app _ ≪≫
        (Cat.Hom.toNatIso ((tU.vcomp ιU).naturality (T.fromSpecResidueField xT).op.toLoc)).symm.app ⟨⟨𝟙 T⟩⟩ ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId _)).symm.app _
    exact U.W.mem_of_points_eq
      ⟨Spec kb, ⟨kb, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (qY.app ⟨op (Spec kb)⟩).toFunctor.obj ⟨⟨B.fromSpecResidueField b⟩⟩⟩
      ⟨Spec kT, ⟨kT, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ((tU.vcomp ιU).app ⟨op (Spec kT)⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField xT⟩⟩⟩
      (hptB.symm.trans (ht_eq.symm.trans hptT))
      ((tU.app ⟨op (Spec kT)⟩).toFunctor.obj ⟨⟨T.fromSpecResidueField xT⟩⟩).property
  let c_b : CategoricalPullback (ιU.app ⟨op (Spec kb)⟩).toFunctor (qY.app ⟨op (Spec kb)⟩).toFunctor :=
    ⟨⟨(qY.app ⟨op (Spec kb)⟩).toFunctor.obj ⟨⟨B.fromSpecResidueField b⟩⟩, hmem_b⟩,
     ⟨⟨B.fromSpecResidueField b⟩⟩, Iso.refl _⟩
  let : (R_U.equiv (op (Spec kb))).IsEquivalence := R_U.isEquivalence (op (Spec kb))
  let r_bObj := (R_U.equiv (op (Spec kb))).asEquivalence.inverse.obj c_b
  let r_b : R_U.space.obj (op (Spec kb)) := pt R_U.space r_bObj
  have hr_b : R_U.toBase.app (op (Spec kb)) r_b = B.fromSpecResidueField b := by
    have hmk : (⟨⟨r_b⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_U.space).obj ⟨op (Spec kb)⟩) = r_bObj := by
      rcases r_bObj with ⟨⟨x⟩⟩; rfl
    have hcounit := hom_eq (yoneda.obj B)
      ((R_U.equiv (op (Spec kb))).asEquivalence.counitIso.app c_b).hom.snd
    exact (congrArg (fun z => pt (yoneda.obj B) ((R_U.equiv (op (Spec kb))).obj z).snd) hmk).trans hcounit
  let f_b : Spec kb ⟶ B_U := eU.inv.app (op (Spec kb)) r_b
  have hf_b : f_b ≫ i = B.fromSpecResidueField b := by
    have hhe := congrArg (fun η => η.app (op (Spec kb)) f_b) heU.symm
    have hinv : eU.hom.app (op (Spec kb)) f_b = r_b :=
      congrArg (fun η => η.app (op (Spec kb)) r_b) eU.inv_hom_id
    change (yoneda.map i).app (op (Spec kb)) f_b = B.fromSpecResidueField b
    rw [hhe]
    change R_U.toBase.app (op (Spec kb)) (eU.hom.app (op (Spec kb)) f_b) = B.fromSpecResidueField b
    rw [hinv, hr_b]
  let pt0 : Spec kb := ⟨IsLocalRing.maximalIdeal kb, (IsLocalRing.maximalIdeal.isMaximal kb).isPrime⟩
  refine ⟨f_b.base pt0, ?_⟩
  have h1 : i.base (f_b.base pt0) = (B.fromSpecResidueField b).base pt0 := by
    change (f_b ≫ i).base pt0 = _
    rw [hf_b]
  rw [h1]
  have hmem := Set.mem_range_self (f := (B.fromSpecResidueField b).base) pt0
  rw [Scheme.range_fromSpecResidueField] at hmem
  exact hmem

end HodgeAtoms.Stack
