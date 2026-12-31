module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# Normality of a Deligne–Mumford stack on étale charts

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`etale_chart_normality` (stated there over `Spec ℂ`; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a stack `Y` over `B` that is Deligne–Mumford, separated and of finite type over `B`, with
an integral closed substack that is all of `Y`: every scheme with a representable étale surjective
map to `Y` is normal if and only if every scheme with a representable étale map to `Y` is normal.
Normality is local in the étale topology (Stacks Project, descent of normality). -/
@[blueprint "def.stack_layer.users.chow_quotient.etale_chart_normality"]
theorem etale_chart_normality {B : Scheme.{u}} (Y : StackOver B)
    (I : IntegralSubstack.IntegralClosedSubstack Y) (hwhole : I.W.objects.prop = ⊤) :
    IntegralSubstack.IsNormalDMStack Y.X.toSchPseudofunctor ↔
      ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Y.X),
        IsRepresentableWith (HoldsViaSome @Etale) p → IsNormalScheme U := by
  constructor
  · intro hNorm U p hEt
    have _ := hwhole
    obtain ⟨A, a, haEt, haSurj⟩ := I.isDeligneMumford.exists_etale_atlas
    have hA_norm : IsNormalScheme A := hNorm A a haEt haSurj
    obtain ⟨R₁, π₁, hπ₁_et⟩ := haEt.2.2 U p
    obtain ⟨R₂, π₂, hπ₂_surj⟩ := haSurj.2.2 U p
    obtain ⟨R₃, π₃, hπ₃_et⟩ := hEt.2.2 A a
    -- Isomorphism `e₁₂ : R₂.space ≅ R₁.space` over `yoneda.obj U`.
    have he₁₂_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : R₂.space.obj b),
        R₁.pointOf (R₂.objOf (R₂.space.map v x)) = R₁.space.map v (R₁.pointOf (R₂.objOf x)) := by
      intro b b' v x
      have e : R₂.objOf (R₂.space.map v x) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (R₂.objOf x) :=
        (R₂.naturality v).app (show ULift.{u + 1} (Discrete (R₂.space.obj b)) from ⟨⟨x⟩⟩)
      rw [R₁.pointOf_eq_iff.2 ⟨e⟩, R₁.pointOf_restrict]
    have he₂₁_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (y : R₁.space.obj b),
        R₂.pointOf (R₁.objOf (R₁.space.map v y)) = R₂.space.map v (R₂.pointOf (R₁.objOf y)) := by
      intro b b' v y
      have e : R₁.objOf (R₁.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (R₁.objOf y) :=
        (R₁.naturality v).app (show ULift.{u + 1} (Discrete (R₁.space.obj b)) from ⟨⟨y⟩⟩)
      rw [R₂.pointOf_eq_iff.2 ⟨e⟩, R₂.pointOf_restrict]
    let e₁₂ : R₂.space ≅ R₁.space :=
      { hom :=
          { app := fun _ => TypeCat.ofHom fun x => R₁.pointOf (R₂.objOf x)
            naturality := fun _ _ v => by ext x; exact he₁₂_nat v x }
        inv :=
          { app := fun _ => TypeCat.ofHom fun y => R₂.pointOf (R₁.objOf y)
            naturality := fun _ _ v => by ext y; exact he₂₁_nat v y }
        hom_inv_id := by
          ext b x
          obtain ⟨e⟩ := R₁.pointOf_eq_iff.1 (R₁.pointOf_objOf (R₁.pointOf (R₂.objOf x)))
          exact (R₂.pointOf_eq_iff.2 ⟨e⟩).trans (R₂.pointOf_objOf x)
        inv_hom_id := by
          ext b y
          obtain ⟨e⟩ := R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf (R₂.pointOf (R₁.objOf y)))
          exact (R₁.pointOf_eq_iff.2 ⟨e⟩).trans (R₁.pointOf_objOf y) }
    have he₁₂_base : e₁₂.hom ≫ R₁.toBase = R₂.toBase := by
      ext b x
      obtain ⟨e⟩ := R₁.pointOf_eq_iff.1 (R₁.pointOf_objOf (R₁.pointOf (R₂.objOf x)))
      exact hom_eq (yoneda.obj U) (T := b.unop) e.hom.snd
    -- Exchange functor between `twoFiberProduct a p` and `twoFiberProduct p a`, yielding `R₂.space ≅ R₃.space`.
    let swap23 : ∀ {b : Scheme.{u}ᵒᵖ},
        Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor →
          Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      fun c => ⟨c.snd, c.fst, c.iso.symm⟩
    let swap32 : ∀ {b : Scheme.{u}ᵒᵖ},
        Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor →
          Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
      fun c => ⟨c.snd, c.fst, c.iso.symm⟩
    have swap23_iso : ∀ {b : Scheme.{u}ᵒᵖ}
        {c d : Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor},
        (c ≅ d) → (swap23 c ≅ swap23 d) := by
      intro b c d e
      refine Limits.CategoricalPullback.mkIso
        (Limits.CategoricalPullback.π₂ _ _ |>.mapIso e)
        (Limits.CategoricalPullback.π₁ _ _ |>.mapIso e) ?_
      have hw : (a.app ⟨b⟩).toFunctor.map e.hom.fst ≫ d.iso.hom =
          c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
      change (p.app ⟨b⟩).toFunctor.map e.hom.snd ≫ d.iso.inv =
          c.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map e.hom.fst
      rw [← Category.id_comp ((p.app ⟨b⟩).toFunctor.map e.hom.snd ≫ d.iso.inv),
        ← c.iso.inv_hom_id, Category.assoc,
        ← Category.assoc c.iso.hom, ← hw, Category.assoc,
        d.iso.hom_inv_id, Category.comp_id]
    have swap32_iso : ∀ {b : Scheme.{u}ᵒᵖ}
        {c d : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor},
        (c ≅ d) → (swap32 c ≅ swap32 d) := by
      intro b c d e
      refine Limits.CategoricalPullback.mkIso
        (Limits.CategoricalPullback.π₂ _ _ |>.mapIso e)
        (Limits.CategoricalPullback.π₁ _ _ |>.mapIso e) ?_
      have hw : (p.app ⟨b⟩).toFunctor.map e.hom.fst ≫ d.iso.hom =
          c.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
      change (a.app ⟨b⟩).toFunctor.map e.hom.snd ≫ d.iso.inv =
          c.iso.inv ≫ (p.app ⟨b⟩).toFunctor.map e.hom.fst
      rw [← Category.id_comp ((a.app ⟨b⟩).toFunctor.map e.hom.snd ≫ d.iso.inv),
        ← c.iso.inv_hom_id, Category.assoc,
        ← Category.assoc c.iso.hom, ← hw, Category.assoc,
        d.iso.hom_inv_id, Category.comp_id]
    have swap23_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (c : Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor),
        swap23 ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj c) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj (swap23 c) := by
      intro b b' v c
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      change (p.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj (swap23 c)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj c).iso.inv ≫ (a.app ⟨b'⟩).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
      refine (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj c).iso.hom).1 ?_
      erw [Iso.hom_inv_id]
      have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj c).iso.hom =
          (a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (p.naturality v.toLoc).inv.toNatTrans.app c.snd := by
        exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} a p v c
      have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj (swap23 c)).iso.hom =
          (p.naturality v.toLoc).hom.toNatTrans.app c.snd ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.inv ≫
            (a.naturality v.toLoc).inv.toNatTrans.app c.fst := by
        exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} p a v (swap23 c)
      have hp_inv : (p.naturality v.toLoc).inv.toNatTrans.app c.snd ≫
          (p.naturality v.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ := by simp
      have ha_inv : (a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (a.naturality v.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ := by simp
      have hcomp :
          ((a.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (p.naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
          ((p.naturality v.toLoc).hom.toNatTrans.app c.snd ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.inv ≫
            (a.naturality v.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _ := by
        simp only [Category.assoc]
        rw [← Category.assoc ((p.naturality v.toLoc).inv.toNatTrans.app c.snd), hp_inv,
          Category.id_comp,
          ← Category.assoc ((Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom),
          ← CategoryTheory.Functor.map_comp, c.iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, ha_inv]
      exact (congrArg₂ (· ≫ ·) h1 h2).trans hcomp
    have swap32_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (c : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor),
        swap32 ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj c) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (swap32 c) := by
      intro b b' v c
      refine Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      change (a.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (swap32 c)).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj c).iso.inv ≫ (p.app ⟨b'⟩).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]
      refine (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj c).iso.hom).1 ?_
      erw [Iso.hom_inv_id]
      have h1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj c).iso.hom =
          (p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (a.naturality v.toLoc).inv.toNatTrans.app c.snd := by
        exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} p a v c
      have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (swap32 c)).iso.hom =
          (a.naturality v.toLoc).hom.toNatTrans.app c.snd ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.inv ≫
            (p.naturality v.toLoc).inv.toNatTrans.app c.fst := by
        exact twoFibreProduct_map_obj_iso_hom.{u, u + 1} a p v (swap32 c)
      have ha_inv : (a.naturality v.toLoc).inv.toNatTrans.app c.snd ≫
          (a.naturality v.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ := by simp
      have hp_inv : (p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
          (p.naturality v.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ := by simp
      have hcomp :
          ((p.naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom ≫
            (a.naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
          ((a.naturality v.toLoc).hom.toNatTrans.app c.snd ≫
            (Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.inv ≫
            (p.naturality v.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _ := by
        simp only [Category.assoc]
        rw [← Category.assoc ((a.naturality v.toLoc).inv.toNatTrans.app c.snd), ha_inv,
          Category.id_comp,
          ← Category.assoc ((Y.X.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom),
          ← CategoryTheory.Functor.map_comp, c.iso.hom_inv_id, CategoryTheory.Functor.map_id,
          Category.id_comp, hp_inv]
      exact (congrArg₂ (· ≫ ·) h1 h2).trans hcomp
    let e₂₃ : R₂.space ≅ R₃.space :=
      { hom :=
          { app := fun _ => TypeCat.ofHom fun x => R₃.pointOf (swap23 (R₂.objOf x))
            naturality := fun b b' v => by
              ext x
              have e1 : R₂.objOf (R₂.space.map v x) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a p v).obj (R₂.objOf x) :=
                (R₂.naturality v).app (show ULift.{u + 1} (Discrete (R₂.space.obj b)) from ⟨⟨x⟩⟩)
              exact (R₃.pointOf_eq_iff.2 ⟨swap23_iso e1 ≪≫ swap23_map v (R₂.objOf x)⟩).trans
                (R₃.pointOf_restrict v (swap23 (R₂.objOf x))) }
        inv :=
          { app := fun _ => TypeCat.ofHom fun y => R₂.pointOf (swap32 (R₃.objOf y))
            naturality := fun b b' v => by
              ext y
              have e1 : R₃.objOf (R₃.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p a v).obj (R₃.objOf y) :=
                (R₃.naturality v).app (show ULift.{u + 1} (Discrete (R₃.space.obj b)) from ⟨⟨y⟩⟩)
              exact (R₂.pointOf_eq_iff.2 ⟨swap32_iso e1 ≪≫ swap32_map v (R₃.objOf y)⟩).trans
                (R₂.pointOf_restrict v (swap32 (R₃.objOf y))) }
        hom_inv_id := by
          ext b x
          obtain ⟨e⟩ := R₃.pointOf_eq_iff.1 (R₃.pointOf_objOf (R₃.pointOf (swap23 (R₂.objOf x))))
          exact (R₂.pointOf_eq_iff.2 ⟨swap32_iso e⟩).trans (R₂.pointOf_objOf x)
        inv_hom_id := by
          ext b y
          obtain ⟨e⟩ := R₂.pointOf_eq_iff.1 (R₂.pointOf_objOf (R₂.pointOf (swap32 (R₃.objOf y))))
          exact (R₃.pointOf_eq_iff.2 ⟨swap23_iso e⟩).trans (R₃.pointOf_objOf y) }
    -- Pull back `π₁` and `π₂` over `R₁.space`, then pull back `π₃` over `R₃.space`.
    let g₁ : π₁.U ⟶ U := yoneda.preimage (π₁.a ≫ R₁.toBase)
    let g₂ : π₂.U ⟶ U := yoneda.preimage (π₂.a ≫ R₂.toBase)
    let g₃ : π₃.U ⟶ A := yoneda.preimage (π₃.a ≫ R₃.toBase)
    have : Etale g₁ := hπ₁_et
    have : Surjective g₂ := hπ₂_surj
    have : Etale g₃ := hπ₃_et
    let W₁₂ : Scheme.{u} := π₁.isEtaleAtlas.relativelyRepresentable.pullback (π₂.a ≫ e₁₂.hom)
    let w₂ : W₁₂ ⟶ π₂.U := π₁.isEtaleAtlas.relativelyRepresentable.snd (π₂.a ≫ e₁₂.hom)
    let w₁ : W₁₂ ⟶ π₁.U := yoneda.preimage (π₁.isEtaleAtlas.relativelyRepresentable.fst (π₂.a ≫ e₁₂.hom))
    have pb₁₂ : IsPullback (yoneda.map w₁) (yoneda.map w₂) π₁.a (π₂.a ≫ e₁₂.hom) := by
      simpa [w₁] using π₁.isEtaleAtlas.relativelyRepresentable.isPullback (π₂.a ≫ e₁₂.hom)
    have : Etale w₂ := π₁.isEtaleAtlas.etale_snd (π₂.a ≫ e₁₂.hom)
    have : Surjective w₂ := π₁.isEtaleAtlas.surjective_snd (π₂.a ≫ e₁₂.hom)
    have : Etale w₁ := (π₂.isEtaleAtlas.comp_iso e₁₂).etale.property π₁.a _ _ pb₁₂.flip
    have hw_eq : w₁ ≫ g₁ = w₂ ≫ g₂ := by
      apply yoneda.map_injective
      simp only [yoneda.map_comp, g₁, g₂, yoneda.map_preimage]
      rw [← Category.assoc, pb₁₂.w, Category.assoc, Category.assoc, he₁₂_base]
    let g₁₂ : W₁₂ ⟶ U := w₁ ≫ g₁
    have : Etale g₁₂ := inferInstance
    have : Surjective g₁₂ := by rw [show g₁₂ = w₂ ≫ g₂ from hw_eq]; infer_instance
    let φ₁₂ : yoneda.obj W₁₂ ⟶ R₃.space := yoneda.map w₂ ≫ π₂.a ≫ e₂₃.hom
    have hφ₁₂ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas φ₁₂ :=
      (π₂.isEtaleAtlas.comp_iso e₂₃).yoneda_map_comp w₂
    let W : Scheme.{u} := π₃.isEtaleAtlas.relativelyRepresentable.pullback φ₁₂
    let q₁₂ : W ⟶ W₁₂ := π₃.isEtaleAtlas.relativelyRepresentable.snd φ₁₂
    let q₃ : W ⟶ π₃.U := yoneda.preimage (π₃.isEtaleAtlas.relativelyRepresentable.fst φ₁₂)
    have pb₃ : IsPullback (yoneda.map q₃) (yoneda.map q₁₂) π₃.a φ₁₂ := by
      simpa [q₃] using π₃.isEtaleAtlas.relativelyRepresentable.isPullback φ₁₂
    have : Etale q₁₂ := π₃.isEtaleAtlas.etale_snd φ₁₂
    have : Surjective q₁₂ := π₃.isEtaleAtlas.surjective_snd φ₁₂
    have : Etale q₃ := hφ₁₂.etale.property π₃.a _ _ pb₃.flip
    have hWA : Etale (q₃ ≫ g₃) := inferInstance
    have hWU_et : Etale (q₁₂ ≫ g₁₂) := inferInstance
    have hWU_surj : Surjective (q₁₂ ≫ g₁₂) := inferInstance
    refine isNormalScheme_iff_forall_stalk.mpr fun u => ?_
    obtain ⟨w, hw⟩ := hWU_surj.surj u
    have hW_stalk : IsDomain (W.presheaf.stalk w) ∧ IsIntegrallyClosed (W.presheaf.stalk w) :=
      ((q₃ ≫ g₃).isDomain_and_isIntegrallyClosed_stalk_iff_of_etale w).mp
        (isNormalScheme_iff_forall_stalk.mp hA_norm ((q₃ ≫ g₃) w))
    rw [← hw]
    exact ((q₁₂ ≫ g₁₂).isDomain_and_isIntegrallyClosed_stalk_iff_of_etale w).mpr hW_stalk
  · intro h U p hEt _
    exact h U p hEt

end HodgeAtoms.Stack
