module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.spaceRepPullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

section Helpers

open Opposite Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

/-- An étale presentation `π` of a presheaf `F` induces a representable étale and surjective
morphism of stacks `h_{π.U} ⟶ F`. -/
theorem etalePresentation_representable {F : SchemePresheaf.{u}} (π : EtalePresentation F) :
    IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.ofPresheafMap.{u + 1} π.a) ∧
      IsRepresentableWith (HoldsViaSome @Surjective)
        (Pseudofunctor.ofPresheafMap.{u + 1} π.a) := by
  let hπ : (schemeStack π.U).toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F) :=
    Pseudofunctor.ofPresheafMap.{u + 1} π.a
  have hsub : ∀ {G : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro G b; obtain ⟨T⟩ := b; exact fun _ _ => Subsingleton.elim _ _
  have hrep : ∀ (S : Scheme.{u})
      (s : (schemeStack S).toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F)),
      ∃ R : SpaceRep hπ s, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro S s
    let gs : yoneda.obj S ⟶ F := homOfStrongTrans s
    let hr := π.isEtaleAtlas.relativelyRepresentable
    have hrep_aux : ∀ (W : Scheme.{u}) (pU : W ⟶ π.U) (pS : W ⟶ S)
        (hpb : IsPullback (yoneda.map pU) (yoneda.map pS) π.a gs),
        Etale pS → Surjective pS →
        ∃ R : SpaceRep hπ s, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      intro W pU pS hpb hpSE hpSS
      let E (b : Scheme.{u}ᵒᵖ) : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨b⟩ ⥤
          CategoricalPullback (hπ.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
        { obj := fun x =>
            let f : b.unop ⟶ W := pt (yoneda.obj W) x
            have hw : π.a.app b (f ≫ pU) = pt F ((s.app ⟨b⟩).toFunctor.obj ⟨⟨f ≫ pS⟩⟩) :=
              congrArg (fun η => η.app b f) hpb.w
            ⟨⟨⟨f ≫ pU⟩⟩, ⟨⟨f ≫ pS⟩⟩,
              ⟨homOfEq F hw, homOfEq F hw.symm, hsub _ _, hsub _ _⟩⟩
          map := fun {x₁ x₂} k =>
            have hEq : pt (yoneda.obj W) x₁ = pt (yoneda.obj W) x₂ := hom_eq (yoneda.obj W) k
            ⟨homOfEq (yoneda.obj π.U) (congrArg (· ≫ pU) hEq),
              homOfEq (yoneda.obj S) (congrArg (· ≫ pS) hEq),
              hsub _ _⟩
          map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _
          map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
      have hcomm_obj : ∀ {b : Scheme.{u}ᵒᵖ}
          (z : CategoricalPullback (hπ.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor),
          yoneda.map (pt (yoneda.obj π.U) z.fst) ≫ π.a =
            yoneda.map (pt (yoneda.obj S) z.snd) ≫ gs := by
        intro b z
        ext c h
        have h1 : π.a.app b (pt (yoneda.obj π.U) z.fst) =
            pt F ((s.app ⟨b⟩).toFunctor.obj ⟨⟨pt (yoneda.obj S) z.snd⟩⟩) :=
          hom_eq F z.iso.hom
        have h2 : π.a.app c (h ≫ pt (yoneda.obj π.U) z.fst) =
            F.map h.op (π.a.app b (pt (yoneda.obj π.U) z.fst)) :=
          NatTrans.naturality_apply π.a h.op (pt (yoneda.obj π.U) z.fst)
        have h3 : gs.app c (h ≫ pt (yoneda.obj S) z.snd) =
            F.map h.op (gs.app b (pt (yoneda.obj S) z.snd)) :=
          NatTrans.naturality_apply gs h.op (pt (yoneda.obj S) z.snd)
        change π.a.app c (h ≫ pt (yoneda.obj π.U) z.fst) = gs.app c (h ≫ pt (yoneda.obj S) z.snd)
        rw [h2, h3, h1]; rfl
      have hE_eq : ∀ b : Scheme.{u}ᵒᵖ, (E b).IsEquivalence := fun b =>
        { faithful := ⟨fun _ => hsub _ _⟩
          full := ⟨fun {x₁ x₂} k =>
            have hfst : pt (yoneda.obj W) x₁ ≫ pU = pt (yoneda.obj W) x₂ ≫ pU :=
              hom_eq (yoneda.obj π.U) k.fst
            have hsnd : pt (yoneda.obj W) x₁ ≫ pS = pt (yoneda.obj W) x₂ ≫ pS :=
              hom_eq (yoneda.obj S) k.snd
            have hEq : pt (yoneda.obj W) x₁ = pt (yoneda.obj W) x₂ := by
              apply yoneda.map_injective
              apply hpb.hom_ext
              · rw [← yoneda.map_comp, ← yoneda.map_comp, hfst]
              · rw [← yoneda.map_comp, ← yoneda.map_comp, hsnd]
            ⟨homOfEq (yoneda.obj W) hEq, by apply CategoricalPullback.hom_ext <;> exact hsub _ _⟩⟩
          essSurj := ⟨fun z => by
            let l := hpb.lift (yoneda.map (pt (yoneda.obj π.U) z.fst))
              (yoneda.map (pt (yoneda.obj S) z.snd)) (hcomm_obj z)
            let f : b.unop ⟶ W := yoneda.preimage l
            have hfst : f ≫ pU = pt (yoneda.obj π.U) z.fst := by
              apply yoneda.map_injective
              rw [yoneda.map_comp, yoneda.map_preimage l, hpb.lift_fst]
            have hsnd : f ≫ pS = pt (yoneda.obj S) z.snd := by
              apply yoneda.map_injective
              rw [yoneda.map_comp, yoneda.map_preimage l, hpb.lift_snd]
            exact ⟨⟨⟨f⟩⟩, ⟨CategoricalPullback.mkIso
              ⟨homOfEq (yoneda.obj π.U) hfst, homOfEq (yoneda.obj π.U) hfst.symm,
                hsub _ _, hsub _ _⟩
              ⟨homOfEq (yoneda.obj S) hsnd, homOfEq (yoneda.obj S) hsnd.symm,
                hsub _ _, hsub _ _⟩
              (hsub _ _)⟩⟩⟩ }
      let R : SpaceRep hπ s :=
        { space := yoneda.obj W
          isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj W
          equiv := E
          isEquivalence := hE_eq
          naturality := fun {b b'} u =>
            NatIso.ofComponents
              (fun x => CategoricalPullback.mkIso
                ⟨homOfEq (yoneda.obj π.U) (Category.assoc u.unop (pt (yoneda.obj W) x) pU),
                  homOfEq (yoneda.obj π.U) (Category.assoc u.unop (pt (yoneda.obj W) x) pU).symm,
                  hsub _ _, hsub _ _⟩
                ⟨homOfEq (yoneda.obj S) (Category.assoc u.unop (pt (yoneda.obj W) x) pS),
                  homOfEq (yoneda.obj S) (Category.assoc u.unop (pt (yoneda.obj W) x) pS).symm,
                  hsub _ _, hsub _ _⟩
                (hsub _ _))
              (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _) }
      have hbase : R.toBase = yoneda.map pS := by ext b f; rfl
      let πW : EtalePresentation R.space := ⟨W, 𝟙 (yoneda.obj W), EtaleAtlas.of_isIso (𝟙 _)⟩
      have hpre : yoneda.preimage (πW.a ≫ R.toBase) = pS := by
        rw [hbase, Category.id_comp, yoneda.preimage_map]
      exact ⟨R, ⟨πW, hpre.symm ▸ hpSE⟩, ⟨πW, hpre.symm ▸ hpSS⟩⟩
    exact hrep_aux (hr.pullback gs) (hr.fst' gs) (hr.snd gs) (hr.isPullback' gs)
      (π.isEtaleAtlas.etale_snd gs) (π.isEtaleAtlas.surjective_snd gs)
  exact ⟨⟨fun T => HodgeAtoms.Stack.isGroupoid (yoneda.obj π.U) T,
      fun T => HodgeAtoms.Stack.isGroupoid F T,
      fun S s => let ⟨R, hE, _⟩ := hrep S s; ⟨R, hE⟩⟩,
    ⟨fun T => HodgeAtoms.Stack.isGroupoid (yoneda.obj π.U) T,
      fun T => HodgeAtoms.Stack.isGroupoid F T,
      fun S s => let ⟨R, _, hS⟩ := hrep S s; ⟨R, hS⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Any two algebraic-space representations of the same 2-fibre product `F ×_G h_T` are isomorphic
over `h_T`, so surjectivity on one étale presentation implies surjectivity on any other. -/
theorem etalePresentation_surjective_of_spaceRep {F G : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R₁ R₂ : SpaceRep f t) (π₁ : EtalePresentation R₁.space) (π₂ : EtalePresentation R₂.space)
    (h₂ : Surjective (yoneda.preimage (π₂.a ≫ R₂.toBase))) :
    Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) := by
  let e21 (b : Scheme.{u}ᵒᵖ) :=
    let : (R₁.equiv b).IsEquivalence := R₁.isEquivalence b
    (R₂.equiv b) ⋙ (R₁.equiv b).inv
  let inv_app (b : Scheme.{u}ᵒᵖ) (y : R₂.space.obj b) : R₁.space.obj b :=
    pt R₁.space ((e21 b).obj ⟨⟨y⟩⟩)
  let ψ : R₂.space ⟶ R₁.space :=
    { app := fun b => TypeCat.ofHom (inv_app b)
      naturality := fun b b' u => by
        ext y
        let : (R₁.equiv b).IsEquivalence := R₁.isEquivalence b
        let : (R₁.equiv b').IsEquivalence := R₁.isEquivalence b'
        have hiso : (R₁.equiv b').obj ⟨⟨inv_app b' (R₂.space.map u y)⟩⟩ ≅
            (R₁.equiv b').obj ⟨⟨R₁.space.map u (inv_app b y)⟩⟩ :=
          (R₁.equiv b').asEquivalence.counitIso.app ((R₂.equiv b').obj ⟨⟨R₂.space.map u y⟩⟩) ≪≫
            (R₂.naturality u).app ⟨⟨y⟩⟩ ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).mapIso
              ((R₁.equiv b).asEquivalence.counitIso.symm.app ((R₂.equiv b).obj ⟨⟨y⟩⟩)) ≪≫
            (R₁.naturality u).symm.app ⟨⟨inv_app b y⟩⟩
        exact hom_eq R₁.space ((R₁.equiv b').preimage hiso.hom) }
  have hbase : ψ ≫ R₁.toBase = R₂.toBase := by
    ext b y
    let : (R₁.equiv b).IsEquivalence := R₁.isEquivalence b
    exact hom_eq (yoneda.obj T)
      ((R₁.equiv b).asEquivalence.counitIso.app ((R₂.equiv b).obj ⟨⟨y⟩⟩)).hom.snd
  let g : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ ψ
  let hr := π₁.isEtaleAtlas.relativelyRepresentable
  let p₁ : hr.pullback g ⟶ π₁.U := hr.fst' g
  let p₂ : hr.pullback g ⟶ π₂.U := hr.snd g
  have hp₂ : Surjective p₂ := π₁.isEtaleAtlas.surjective_snd g
  let w₁ : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let w₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hcomm : p₁ ≫ w₁ = p₂ ≫ w₂ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, w₁, w₂, yoneda.map_preimage, ← Category.assoc]
    rw [(hr.isPullback' g).w, Category.assoc, Category.assoc, hbase, ← Category.assoc]
  exact (surjective_iff w₁).mpr (Function.Surjective.of_comp (g := ⇑p₁) (by
    change Function.Surjective ⇑(p₁ ≫ w₁)
    rw [hcomm]
    exact h₂.surj.comp hp₂.surj))

set_option backward.isDefEq.respectTransparency false in
/-- The induced morphism `spaceRepPullbackMap p q t u A R₁ : R₁.space ⟶ X ×_Y h_U` is
representable by algebraic spaces with smooth projections and with surjective projections. -/
theorem spaceRepPullbackMap_rep {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) Z)
    {U : Scheme.{u}} (u : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t))
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) t))
    (R₁ : SpaceRep u (A.map.vcomp (twoFibreProductCompMap p q t))) :
    IsRepresentableWith (HoldsViaSome @Smooth) (spaceRepPullbackMap p q t u A R₁) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (spaceRepPullbackMap p q t u A R₁) := by
  let aY := A.map.vcomp (twoFibreProductCompMap p q t)
  let y := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
  let c := spaceRepPullbackMap p q t u A R₁
  have hsub : ∀ {G : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro G b; obtain ⟨S⟩ := b; exact fun _ _ => Subsingleton.elim _ _
  have htransfer : ∀ (P : MorphismProperty Scheme.{u}) (S : Scheme.{u})
      (s : (schemeStack S).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} p y))
      (RA : SpaceRep A.map (s.vcomp (twoFibreProductPullbackMap p q t u))),
      HoldsViaSome P RA.toBase → ∃ RA' : SpaceRep c s, HoldsViaSome P RA'.toBase := by
    intro P S s RA ⟨πA, hP⟩
    let s' := s.vcomp (twoFibreProductPullbackMap p q t u)
    let mkR (b : Scheme.{u}ᵒᵖ)
        (z : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (s'.app ⟨b⟩).toFunctor) :
        CategoricalPullback (u.app ⟨b⟩).toFunctor (aY.app ⟨b⟩).toFunctor :=
      ⟨((s.app ⟨b⟩).toFunctor.obj z.snd).snd, z.fst,
        CategoricalPullback.mkIso
          (((s.app ⟨b⟩).toFunctor.obj z.snd).iso.symm ≪≫
            (p.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₁ _ _).mapIso z.iso.symm))
          ((CategoricalPullback.π₂ _ _).mapIso z.iso.symm)
          (by
            have hzw := z.iso.inv.w
            change (q.app ⟨b⟩).toFunctor.map
                (((s.app ⟨b⟩).toFunctor.obj z.snd).iso.inv ≫
                  (p.app ⟨b⟩).toFunctor.map z.iso.inv.fst) ≫
                ((A.map.app ⟨b⟩).toFunctor.obj z.fst).iso.hom =
              ((u.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj z.snd).snd).iso.hom ≫
                (t.app ⟨b⟩).toFunctor.map z.iso.inv.snd
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
            erw [hzw]
            change (q.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.inv ≫
                ((q.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom ≫
                  ((u.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj z.snd).snd).iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map z.iso.inv.snd = _
            rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
              Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp])⟩
    let F (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (A.map.app ⟨b⟩).toFunctor (s'.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (c.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
      let : (R₁.equiv b).IsEquivalence := R₁.isEquivalence b
      { obj := fun z =>
          let r := mkR b z
          let x := (R₁.equiv b).inv.obj r
          let ε := (R₁.equiv b).asEquivalence.counitIso.app r
          ⟨x, z.snd,
            CategoricalPullback.mkIso
              ((CategoricalPullback.π₁ _ _).mapIso
                  ((A.map.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso ε)) ≪≫
                (CategoricalPullback.π₁ _ _).mapIso z.iso)
              ((CategoricalPullback.π₁ _ _).mapIso ε)
              (by
                have hε := congrArg CategoricalPullback.Hom.fst ε.hom.w
                rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hε
                have hi1 : ((R₁.equiv b).obj x).iso.inv.fst ≫
                    ((R₁.equiv b).obj x).iso.hom.fst = 𝟙 _ :=
                  congrArg CategoricalPullback.Hom.fst ((R₁.equiv b).obj x).iso.inv_hom_id
                have hzf : (p.app ⟨b⟩).toFunctor.map z.iso.inv.fst ≫
                    (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst = 𝟙 _ := by
                  rw [← CategoryTheory.Functor.map_comp]
                  have := congrArg CategoricalPullback.Hom.fst z.iso.inv_hom_id
                  exact (congrArg (p.app ⟨b⟩).toFunctor.map this).trans
                    ((p.app ⟨b⟩).toFunctor.map_id _)
                change (p.app ⟨b⟩).toFunctor.map
                    (((A.map.app ⟨b⟩).toFunctor.map ε.hom.snd).fst ≫ z.iso.hom.fst) ≫
                    ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
                  ((R₁.equiv b).obj x).iso.inv.fst ≫ ((u.app ⟨b⟩).toFunctor.map ε.hom.fst).fst
                rw [CategoryTheory.Functor.map_comp, Category.assoc]
                calc
                  (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map ε.hom.snd).fst ≫
                      (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                      ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom
                      = (((R₁.equiv b).obj x).iso.inv.fst ≫ ((R₁.equiv b).obj x).iso.hom.fst) ≫
                          (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map ε.hom.snd).fst ≫
                          (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                          ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by rw [hi1, Category.id_comp]
                  _ = ((R₁.equiv b).obj x).iso.inv.fst ≫
                        (((R₁.equiv b).obj x).iso.hom.fst ≫
                          (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map ε.hom.snd).fst) ≫
                        (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                        ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by simp only [Category.assoc]
                  _ = ((R₁.equiv b).obj x).iso.inv.fst ≫
                        (((u.app ⟨b⟩).toFunctor.map ε.hom.fst).fst ≫
                          (((s.app ⟨b⟩).toFunctor.obj z.snd).iso.inv ≫
                            (p.app ⟨b⟩).toFunctor.map z.iso.inv.fst)) ≫
                        (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst ≫
                        ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by erw [← hε]; rfl
                  _ = ((R₁.equiv b).obj x).iso.inv.fst ≫
                        ((u.app ⟨b⟩).toFunctor.map ε.hom.fst).fst ≫
                        ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.inv ≫
                        ((p.app ⟨b⟩).toFunctor.map z.iso.inv.fst ≫
                          (p.app ⟨b⟩).toFunctor.map z.iso.hom.fst) ≫
                        ((s.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by simp only [Category.assoc]
                  _ = ((R₁.equiv b).obj x).iso.inv.fst ≫
                        ((u.app ⟨b⟩).toFunctor.map ε.hom.fst).fst := by
                        erw [hzf, Category.id_comp, Iso.inv_hom_id, Category.comp_id])⟩
        map := fun {z₁ z₂} k =>
          let r₁ := mkR b z₁
          let r₂ := mkR b z₂
          let kr : r₁ ⟶ r₂ :=
            ⟨((s.app ⟨b⟩).toFunctor.map k.snd).snd, k.fst, by
              apply CategoricalPullback.hom_ext
              · have hks := ((s.app ⟨b⟩).toFunctor.map k.snd).w
                have hkz := congrArg CategoricalPullback.Hom.fst k.w
                rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hkz
                have hkz' : (p.app ⟨b⟩).toFunctor.map z₁.iso.inv.fst ≫
                    (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map k.fst).fst =
                    (p.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map k.snd).fst ≫
                      (p.app ⟨b⟩).toFunctor.map z₂.iso.inv.fst := by
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                  congr 1
                  have hi1 := congrArg CategoricalPullback.Hom.fst z₁.iso.inv_hom_id
                  have hi2 := congrArg CategoricalPullback.Hom.fst z₂.iso.hom_inv_id
                  rw [CategoricalPullback.comp_fst] at hi1 hi2
                  calc
                    z₁.iso.inv.fst ≫ ((A.map.app ⟨b⟩).toFunctor.map k.fst).fst
                        = z₁.iso.inv.fst ≫ ((A.map.app ⟨b⟩).toFunctor.map k.fst).fst ≫
                            (z₂.iso.hom.fst ≫ z₂.iso.inv.fst) := by erw [hi2, Category.comp_id]
                    _ = z₁.iso.inv.fst ≫ (((A.map.app ⟨b⟩).toFunctor.map k.fst).fst ≫
                          z₂.iso.hom.fst) ≫ z₂.iso.inv.fst := by simp only [Category.assoc]
                    _ = z₁.iso.inv.fst ≫ (z₁.iso.hom.fst ≫
                          ((s.app ⟨b⟩).toFunctor.map k.snd).fst) ≫ z₂.iso.inv.fst := by erw [hkz]; rfl
                    _ = ((s.app ⟨b⟩).toFunctor.map k.snd).fst ≫ z₂.iso.inv.fst := by
                          erw [← Category.assoc, ← Category.assoc, hi1, Category.id_comp]
                change ((u.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.map k.snd).snd).fst ≫
                    (((s.app ⟨b⟩).toFunctor.obj z₂.snd).iso.inv ≫
                      (p.app ⟨b⟩).toFunctor.map z₂.iso.inv.fst) =
                  (((s.app ⟨b⟩).toFunctor.obj z₁.snd).iso.inv ≫
                    (p.app ⟨b⟩).toFunctor.map z₁.iso.inv.fst) ≫
                    (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map k.fst).fst
                rw [Category.assoc, hkz', ← Category.assoc, ← Category.assoc]
                congr 1
                rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
                exact hks.symm
              · exact hsub _ _⟩
          ⟨(R₁.equiv b).inv.map kr, k.snd, by
            apply CategoricalPullback.hom_ext
            · have hnat := congrArg CategoricalPullback.Hom.snd
                ((R₁.equiv b).asEquivalence.counitIso.hom.naturality kr)
              have hkz := congrArg CategoricalPullback.Hom.fst k.w
              rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst] at hkz
              change ((A.map.app ⟨b⟩).toFunctor.map
                  ((R₁.equiv b).map ((R₁.equiv b).inv.map kr)).snd).fst ≫
                  (((A.map.app ⟨b⟩).toFunctor.map
                    ((R₁.equiv b).asEquivalence.counitIso.hom.app r₂).snd).fst ≫
                    z₂.iso.hom.fst) =
                (((A.map.app ⟨b⟩).toFunctor.map
                    ((R₁.equiv b).asEquivalence.counitIso.hom.app r₁).snd).fst ≫
                    z₁.iso.hom.fst) ≫ ((s.app ⟨b⟩).toFunctor.map k.snd).fst
              rw [← Category.assoc, ← CategoricalPullback.comp_fst,
                ← CategoryTheory.Functor.map_comp, ← CategoricalPullback.comp_snd]
              erw [hnat]
              rw [CategoricalPullback.comp_snd, CategoryTheory.Functor.map_comp,
                CategoricalPullback.comp_fst, Category.assoc]
              dsimp only [CategoryTheory.Functor.id_map]
              erw [hkz]
              rw [← Category.assoc]
              rfl
            · exact hsub _ _⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    let G (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (c.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (A.map.app ⟨b⟩).toFunctor (s'.app ⟨b⟩).toFunctor :=
      { obj := fun w =>
          let r := (R₁.equiv b).obj w.fst
          ⟨r.snd, w.snd,
            CategoricalPullback.mkIso
              ((CategoricalPullback.π₁ _ _).mapIso w.iso)
              ((CategoricalPullback.π₂ (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso
                  r.iso.symm ≪≫
                (CategoricalPullback.π₂ (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso
                  ((u.app ⟨b⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso w.iso)))
              (by
                have hw := w.iso.hom.w
                have hu := ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).w
                have hrw := r.iso.inv.w
                change (q.app ⟨b⟩).toFunctor.map ((p.app ⟨b⟩).toFunctor.map w.iso.hom.fst) ≫
                    ((q.app ⟨b⟩).toFunctor.map ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.hom ≫
                      ((u.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj w.snd).snd).iso.hom) =
                  ((A.map.app ⟨b⟩).toFunctor.obj r.snd).iso.hom ≫
                    (t.app ⟨b⟩).toFunctor.map
                      (r.iso.inv.snd ≫ ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).snd)
                rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                erw [hw]
                rw [CategoryTheory.Functor.map_comp, Category.assoc]
                erw [hu]
                rw [← Category.assoc]
                erw [hrw]
                rw [Category.assoc, CategoryTheory.Functor.map_comp]
                rfl)⟩
        map := fun {w₁ w₂} k =>
          ⟨((R₁.equiv b).map k.fst).snd, k.snd, by
            apply CategoricalPullback.hom_ext
            · have hk := congrArg CategoricalPullback.Hom.fst k.w
              exact hk
            · exact hsub _ _⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    let e (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (A.map.app ⟨b⟩).toFunctor (s'.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (c.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
      let : (R₁.equiv b).IsEquivalence := R₁.isEquivalence b
      CategoryTheory.Equivalence.mk (F b) (G b)
        (NatIso.ofComponents
          (fun z =>
            let r := mkR b z
            let ε := (R₁.equiv b).asEquivalence.counitIso.app r
            CategoricalPullback.mkIso
              ((CategoricalPullback.π₂ _ _).mapIso ε.symm)
              (Iso.refl _)
              (by
                apply CategoricalPullback.hom_ext
                · change ((A.map.app ⟨b⟩).toFunctor.map ε.inv.snd).fst ≫
                      (((A.map.app ⟨b⟩).toFunctor.map ε.hom.snd).fst ≫ z.iso.hom.fst) =
                    z.iso.hom.fst ≫ ((s'.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).fst
                  rw [← Category.assoc, ← CategoricalPullback.comp_fst,
                    ← CategoryTheory.Functor.map_comp, ← CategoricalPullback.comp_snd,
                    ε.inv_hom_id]
                  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
                  exact (Category.id_comp _).trans (Category.comp_id _).symm
                · exact hsub _ _))
          (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _))
        (NatIso.ofComponents
          (fun w =>
            let z := (G b).obj w
            let r := mkR b z
            let rw_obj := (R₁.equiv b).obj w.fst
            let θ : rw_obj ≅ r :=
              CategoricalPullback.mkIso
                ((CategoricalPullback.π₂ _ _).mapIso w.iso)
                (Iso.refl _)
                (by
                  apply CategoricalPullback.hom_ext
                  · have hw := w.iso.hom.w
                    have hri : rw_obj.iso.hom.fst ≫ rw_obj.iso.inv.fst = 𝟙 _ :=
                      congrArg CategoricalPullback.Hom.fst rw_obj.iso.hom_inv_id
                    have hwi : (p.app ⟨b⟩).toFunctor.map w.iso.hom.fst ≫
                        (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst = 𝟙 _ := by
                      rw [← CategoryTheory.Functor.map_comp]
                      have := congrArg CategoricalPullback.Hom.fst w.iso.hom_inv_id
                      exact (congrArg (p.app ⟨b⟩).toFunctor.map this).trans
                        ((p.app ⟨b⟩).toFunctor.map_id _)
                    change ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).fst ≫
                        (((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv ≫
                          (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst) =
                      rw_obj.iso.hom.fst ≫
                        (p.app ⟨b⟩).toFunctor.map ((A.map.app ⟨b⟩).toFunctor.map (𝟙 rw_obj.snd)).fst
                    rw [CategoryTheory.Functor.map_id]
                    erw [CategoryTheory.Functor.map_id, Category.comp_id]
                    calc
                      ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).fst ≫
                          (((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv ≫
                            (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst)
                          = (rw_obj.iso.hom.fst ≫ rw_obj.iso.inv.fst) ≫
                              ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).fst ≫
                              ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv ≫
                              (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst := by
                            erw [hri, Category.id_comp]
                      _ = rw_obj.iso.hom.fst ≫
                            (rw_obj.iso.inv.fst ≫ ((u.app ⟨b⟩).toFunctor.map w.iso.hom.snd).fst) ≫
                            ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv ≫
                            (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst := by simp only [Category.assoc]
                      _ = rw_obj.iso.hom.fst ≫
                            ((p.app ⟨b⟩).toFunctor.map w.iso.hom.fst ≫
                              ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.hom) ≫
                            ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv ≫
                            (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst := by erw [← hw]
                      _ = rw_obj.iso.hom.fst ≫
                            (p.app ⟨b⟩).toFunctor.map w.iso.hom.fst ≫
                            (((s.app ⟨b⟩).toFunctor.obj w.snd).iso.hom ≫
                              ((s.app ⟨b⟩).toFunctor.obj w.snd).iso.inv) ≫
                            (p.app ⟨b⟩).toFunctor.map w.iso.inv.fst := by simp only [Category.assoc]
                      _ = rw_obj.iso.hom.fst := by
                            erw [Iso.hom_inv_id, Category.id_comp, hwi, Category.comp_id]
                  · exact hsub _ _)
            let η : (R₁.equiv b).inv.obj r ≅ w.fst :=
              (R₁.equiv b).inv.mapIso θ.symm ≪≫ (R₁.equiv b).asEquivalence.unitIso.symm.app w.fst
            CategoricalPullback.mkIso η (Iso.refl _) (by
              apply CategoricalPullback.hom_ext
              · have hmapη : (R₁.equiv b).map η.hom =
                    (R₁.equiv b).asEquivalence.counitIso.hom.app r ≫ θ.inv := by
                  dsimp only [η, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom]
                  rw [CategoryTheory.Functor.map_comp]
                  have hnat := (R₁.equiv b).asEquivalence.counitIso.hom.naturality θ.inv
                  have htri := (R₁.equiv b).asEquivalence.functor_unitIso_comp w.fst
                  have htri' : (R₁.equiv b).asEquivalence.counitIso.inv.app rw_obj ≫
                      (R₁.equiv b).map ((R₁.equiv b).asEquivalence.unitIso.inv.app w.fst) = 𝟙 _ := by
                    rw [← Iso.app_inv, Iso.inv_comp_eq, Category.comp_id]
                    have h1 := congrArg (fun f => (R₁.equiv b).map
                      ((R₁.equiv b).asEquivalence.unitIso.inv.app w.fst) ≫ f) htri
                    dsimp at h1
                    rw [Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
                      Iso.inv_hom_id_app] at h1
                    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
                    exact h1.symm
                  calc
                    (R₁.equiv b).map ((R₁.equiv b).inv.map θ.inv) ≫
                        (R₁.equiv b).map ((R₁.equiv b).asEquivalence.unitIso.inv.app w.fst)
                        = ((R₁.equiv b).map ((R₁.equiv b).inv.map θ.inv) ≫
                            (R₁.equiv b).asEquivalence.counitIso.hom.app rw_obj) ≫
                            ((R₁.equiv b).asEquivalence.counitIso.inv.app rw_obj ≫
                              (R₁.equiv b).map ((R₁.equiv b).asEquivalence.unitIso.inv.app w.fst)) := by
                          simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
                    _ = ((R₁.equiv b).asEquivalence.counitIso.hom.app r ≫ θ.inv) ≫ 𝟙 _ := by
                          erw [htri', ← hnat]; rfl
                    _ = (R₁.equiv b).asEquivalence.counitIso.hom.app r ≫ θ.inv := Category.comp_id _
                change ((A.map.app ⟨b⟩).toFunctor.map ((R₁.equiv b).map η.hom).snd).fst ≫
                    w.iso.hom.fst =
                  (((A.map.app ⟨b⟩).toFunctor.map
                    ((R₁.equiv b).asEquivalence.counitIso.hom.app r).snd).fst ≫ w.iso.hom.fst) ≫
                    ((s.app ⟨b⟩).toFunctor.map (𝟙 w.snd)).fst
                rw [hmapη, CategoricalPullback.comp_snd]
                have hθ : θ.inv.snd = 𝟙 _ := rfl
                erw [hθ, Category.comp_id, CategoryTheory.Functor.map_id]
                exact (Category.comp_id _).symm
              · exact hsub _ _))
          (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _))
    let natG {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
        G b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map s' w ≅ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c s w ⋙ G b' :=
      NatIso.ofComponents
        (fun x =>
          CategoricalPullback.mkIso
            ((CategoricalPullback.π₂ _ _).mapIso ((R₁.naturality w).symm.app x.fst))
            (Iso.refl _)
            (by
              apply CategoricalPullback.hom_ext
              · have hs'_inv : ((s'.naturality w.toLoc).inv.toNatTrans.app x.snd).fst =
                    ((s.naturality w.toLoc).inv.toNatTrans.app x.snd).fst := by
                  have h1 := congrArg CategoricalPullback.Hom.fst
                    (Pseudofunctor.StrongTrans.comp_naturality_hom_app s
                      (twoFibreProductPullbackMap p q t u) w.toLoc x.snd)
                  have hs'_hom : ((s'.naturality w.toLoc).hom.toNatTrans.app x.snd).fst =
                      ((s.naturality w.toLoc).hom.toNatTrans.app x.snd).fst := by
                    dsimp [twoFibreProductPullbackMap] at h1
                    exact h1.trans (Category.comp_id _)
                  have hi1 := congrArg CategoricalPullback.Hom.fst
                    (Cat.Hom.inv_hom_id_toNatTrans_app (s'.naturality w.toLoc) x.snd)
                  have hi2 := congrArg CategoricalPullback.Hom.fst
                    (Cat.Hom.hom_inv_id_toNatTrans_app (s.naturality w.toLoc) x.snd)
                  rw [CategoricalPullback.comp_fst] at hi1 hi2
                  calc
                    ((s'.naturality w.toLoc).inv.toNatTrans.app x.snd).fst
                        = ((s'.naturality w.toLoc).inv.toNatTrans.app x.snd).fst ≫
                            (((s.naturality w.toLoc).hom.toNatTrans.app x.snd).fst ≫
                              ((s.naturality w.toLoc).inv.toNatTrans.app x.snd).fst) := by
                          erw [hi2, Category.comp_id]
                    _ = (((s'.naturality w.toLoc).inv.toNatTrans.app x.snd).fst ≫
                          ((s'.naturality w.toLoc).hom.toNatTrans.app x.snd).fst) ≫
                          ((s.naturality w.toLoc).inv.toNatTrans.app x.snd).fst := by
                          rw [← hs'_hom, Category.assoc]
                    _ = ((s.naturality w.toLoc).inv.toNatTrans.app x.snd).fst := by
                          erw [hi1, Category.id_comp]
                change ((A.map.app ⟨b'⟩).toFunctor.map ((R₁.naturality w).inv.app x.fst).snd).fst ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c s w).obj x).iso.hom.fst =
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map s' w).obj ((G b).obj x)).iso.hom.fst ≫
                    ((s'.app ⟨b'⟩).toFunctor.map (𝟙 _)).fst
                rw [CategoryTheory.Functor.map_id]
                erw [Category.comp_id, twoFibreProduct_map_obj_iso_hom.{u, u + 1} c s w x,
                  twoFibreProduct_map_obj_iso_hom.{u, u + 1} A.map s' w ((G b).obj x),
                  CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
                  CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
                  CategoricalPullback.comp_fst]
                dsimp only [c, spaceRepPullbackMap, G]
                rw [hs'_inv]
                simp only [← Category.assoc]
                congr 2
                have hmap : ((A.map.app ⟨b'⟩).toFunctor.map ((R₁.naturality w).inv.app x.fst).snd ≫
                    (A.map.app ⟨b'⟩).toFunctor.map ((R₁.naturality w).hom.app x.fst).snd).fst =
                    𝟙 _ := by
                  rw [← CategoryTheory.Functor.map_comp, ← CategoricalPullback.comp_snd,
                    Iso.inv_hom_id_app]
                  erw [CategoryTheory.Functor.map_id]
                  rfl
                rw [← CategoricalPullback.comp_fst]
                erw [hmap, Category.id_comp]
                rfl
              · exact hsub _ _))
        (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _)
    let natF {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
        (e b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c s w ≅
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map s' w ⋙ (e b').functor :=
      NatIso.ofComponents
        (fun z =>
          (e b').counitIso.symm.app ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c s w).obj ((e b).functor.obj z)) ≪≫
            (e b').functor.mapIso ((natG w).symm.app ((e b).functor.obj z)) ≪≫
            (e b').functor.mapIso ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map s' w).mapIso ((e b).unitIso.symm.app z)))
        (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _)
    let RA' : SpaceRep c s :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙ (e b).functor
        isEquivalence := fun b =>
          let : (RA.equiv b).IsEquivalence := RA.isEquivalence b
          inferInstance
        naturality := fun {b b'} w =>
          NatIso.ofComponents
            (fun x =>
              (e b').functor.mapIso ((RA.naturality w).app x) ≪≫
                (natF w).symm.app ((RA.equiv b).obj x))
            (fun _ => by apply CategoricalPullback.hom_ext <;> exact hsub _ _) }
    have hbase : RA'.toBase = RA.toBase := by ext b x; rfl
    exact ⟨RA', πA, by rw [hbase]; exact hP⟩
  exact ⟨⟨fun T => HodgeAtoms.Stack.isGroupoid R₁.space T,
      fun T => twoFibreProduct_isGroupoid.{u, u + 1} p y X.isGroupoid
        (HodgeAtoms.Stack.isGroupoid (yoneda.obj U)) T,
      fun S s => by
        obtain ⟨RA, hSm⟩ := A.isSmooth.2.2 S (s.vcomp (twoFibreProductPullbackMap p q t u))
        exact htransfer @Smooth S s RA hSm⟩,
    ⟨fun T => HodgeAtoms.Stack.isGroupoid R₁.space T,
      fun T => twoFibreProduct_isGroupoid.{u, u + 1} p y X.isGroupoid
        (HodgeAtoms.Stack.isGroupoid (yoneda.obj U)) T,
      fun S s => by
        obtain ⟨RA, hSu⟩ := A.isSurjective.2.2 S (s.vcomp (twoFibreProductPullbackMap p q t u))
        exact htransfer @Surjective S s RA hSu⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Relative local finite type (conjunct 2 of `IsProperMorphismDMStacks`) is preserved under
composition of morphisms of Deligne–Mumford stacks. -/
theorem dmStackProperComposition_lft {X Y Z : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : StackInGroupoids.Hom X Y) (q : StackInGroupoids.Hom Y Z)
    (hp_lft : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))))
    (hq_lft : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t))))) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p.vcomp q) t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t)))) := by
  intro T t A
  have hT_dm : IsDeligneMumford (schemeStack T) :=
    ⟨algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj T), T,
      Pseudofunctor.ofPresheafMap.{u + 1} (𝟙 (yoneda.obj T)),
      etalePresentation_representable ⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso (𝟙 _)⟩⟩
  obtain ⟨U, u, huE, huS⟩ :=
    (dmStackFibreProduct_isDeligneMumford q t hY hZ hT_dm).exists_etale_atlas
  let AU : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t) :=
    ⟨U, u,
      ⟨huE.1, huE.2.1, fun S s => by
        obtain ⟨R, π, hE⟩ := huE.2.2 S s
        exact ⟨R, π, inferInstance⟩⟩,
      huS⟩
  let ψ : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
    (u.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t)))
  have hψ : LocallyOfFiniteType ψ := hq_lft T t AU
  let y : StackInGroupoids.Hom (schemeStack U) Y := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t)
  let aY : StackInGroupoids.Hom (schemeStack A.U) (twoFibreProductStack q t) :=
    A.map.vcomp (twoFibreProductCompMap p q t)
  obtain ⟨R₁, π₁, hwA_etale⟩ := huE.2.2 A.U aY
  obtain ⟨R₂, π₂, hwA2_surj⟩ := huS.2.2 A.U aY
  let wA : π₁.U ⟶ A.U := yoneda.preimage (π₁.a ≫ R₁.toBase)
  have hwA_surj : Surjective wA :=
    etalePresentation_surjective_of_spaceRep R₁ R₂ π₁ π₂ hwA2_surj
  let hπ₁ : (schemeStack π₁.U).toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space) :=
    Pseudofunctor.ofPresheafMap.{u + 1} π₁.a
  obtain ⟨hπ₁E, hπ₁S⟩ := etalePresentation_representable π₁
  let c := spaceRepPullbackMap p q t u A R₁
  obtain ⟨hcSm, hcSu⟩ := spaceRepPullbackMap_rep p q t u A R₁
  let AW : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p y) :=
    ⟨π₁.U, hπ₁.vcomp c,
      compositionRepresentableEtaleSmooth hπ₁ c hπ₁E hcSm,
      compositionRepresentableSurjective hπ₁ c hπ₁E hπ₁S hcSu⟩
  let wU : π₁.U ⟶ U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj π₁.U) (Y := yoneda.obj U)
    (AW.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)))
  have hwU : LocallyOfFiniteType wU := hp_lft U y AW
  let φ : A.U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
    (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p.vcomp q) t)))
  have hcomm : wA ≫ φ = wU ≫ ψ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, wA, φ, wU, ψ, yoneda.map_preimage]
    ext b f
    let r := (R₁.equiv b).obj ⟨⟨π₁.a.app b f⟩⟩
    exact (hom_eq (yoneda.obj T) r.iso.hom.snd).symm
  have hcomp_lft : LocallyOfFiniteType (wA ≫ φ) := by
    rw [hcomm]
    exact inferInstance
  exact locallyOfFiniteType_of_etale_surjective_comp π₁.U A.U T wA φ hwA_etale hwA_surj hcomp_lft

end Helpers

end HodgeAtoms.Stack

end
