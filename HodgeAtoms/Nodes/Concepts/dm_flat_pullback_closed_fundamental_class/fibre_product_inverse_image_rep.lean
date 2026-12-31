module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Comparing the 2-fibre product `X ×_Y A_Z` (for an étale surjective atlas `p_Z : A_Z → Z`)
and `X ×_Y V` with the scheme-theoretic inverse image closed substacks `f⁻¹(Z)` and `f⁻¹(V)`
yields representable étale surjective morphisms. -/
@[blueprint "dm_flat_pullback_closed_fundamental_class.fibre_product_inverse_image_rep"]
theorem twoFibreProduct_inverseImage_isRepresentableWith {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (Z : ClosedSubstack Y) :
    (∀ (A_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack A_Z) Z.toStack)
        (hpZE : IsRepresentableWith (HoldsViaSome @Etale) p_Z)
        (hpZS : IsRepresentableWith (HoldsViaSome @Surjective) p_Z),
      let PZ : Y.toSchPseudofunctor.ObjectProperty := Z.objects
      let _ : PZ.IsClosedUnderMapObj := Z.isClosedUnderMapObj
      let inclZ : StackInGroupoids.Hom Z.toStack Y := PZ.ι
      let p_ZY : StackInGroupoids.Hom (schemeStack A_Z) Y := p_Z.vcomp inclZ
      let P_inv : StackInGroupoids.{u} := twoFibreProductStack f p_ZY
      let Z_inv : ClosedSubstack X := Z.inverseImage f
      (∃ (h₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P_inv.toSchPseudofunctor.obj T),
          Z_inv.objects.prop T (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p_ZY).app T).toFunctor.obj w)),
        let π_inv : StackInGroupoids.Hom P_inv Z_inv.toStack :=
          Z_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p_ZY) h₁
        IsRepresentableWith (HoldsViaSome @Etale) π_inv ∧
        IsRepresentableWith (HoldsViaSome @Surjective) π_inv)) ∧
    (∀ V : ClosedSubstack Y,
      let PV : Y.toSchPseudofunctor.ObjectProperty := V.objects
      let _ : PV.IsClosedUnderMapObj := V.isClosedUnderMapObj
      let inclV : StackInGroupoids.Hom V.toStack Y := PV.ι
      let P_V : StackInGroupoids.{u} := twoFibreProductStack f inclV
      let V_inv : ClosedSubstack X := V.inverseImage f
      (∃ (h₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P_V.toSchPseudofunctor.obj T),
          V_inv.objects.prop T (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f inclV).app T).toFunctor.obj w)),
        let π_V : StackInGroupoids.Hom P_V V_inv.toStack :=
          V_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f inclV) h₂
        IsRepresentableWith (HoldsViaSome @Etale) π_V ∧
        IsRepresentableWith (HoldsViaSome @Surjective) π_V)) := by
  classical
  have hDiscreteEq : ∀ {A B : Scheme.{u}}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩},
      (x ⟶ y) → x = y := by
    intro A B x y k
    have hpt : pt (yoneda.obj A) x = pt (yoneda.obj A) y := hom_eq (yoneda.obj A) k
    cases x with | up x => cases y with | up y =>
    cases x with | mk x => cases y with | mk y =>
    exact congrArg (fun z => ULift.up (Discrete.mk z)) hpt
  have hDiscreteHomSub : ∀ {A B : Scheme.{u}}
      {x y : (schemeStack A).toSchPseudofunctor.obj ⟨op B⟩} (k₁ k₂ : x ⟶ y), k₁ = k₂ := by
    intro A B x y k₁ k₂
    cases k₁
    cases k₂
    congr
  constructor
  · intro A_Z p_Z hpZE hpZS
    let PZ : Y.toSchPseudofunctor.ObjectProperty := Z.objects
    let _ : PZ.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
    let _ : PZ.IsClosedUnderMapObj := Z.isClosedUnderMapObj
    let inclZ : StackInGroupoids.Hom Z.toStack Y := PZ.ι
    let p_ZY : StackInGroupoids.Hom (schemeStack A_Z) Y := p_Z.vcomp inclZ
    let P_inv : StackInGroupoids.{u} := twoFibreProductStack f p_ZY
    let Z_inv : ClosedSubstack X := Z.inverseImage f
    let P_Zinv : X.toSchPseudofunctor.ObjectProperty := Z_inv.objects
    let _ : P_Zinv.IsClosedUnderIsomorphisms := Z_inv.isClosedUnderIsomorphisms
    let _ : P_Zinv.IsClosedUnderMapObj := Z_inv.isClosedUnderMapObj
    have h₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P_inv.toSchPseudofunctor.obj T),
        Z_inv.objects.prop T (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p_ZY).app T).toFunctor.obj w) := by
      intro T w
      change (Z.inverseImage f).objects.prop T w.fst
      rw [Z.mem_inverseImage_iff f T w.fst]
      have _ := Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (PZ.prop T).prop_of_iso w.iso.symm ((p_Z.app T).toFunctor.obj w.snd).property
    let π_inv : StackInGroupoids.Hom P_inv Z_inv.toStack :=
      Z_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p_ZY) h₁
    have hπ_rep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z_inv.toStack),
        ∃ (t_Z : StackInGroupoids.Hom (schemeStack T) Z.toStack),
          ∀ (R : SpaceRep p_Z t_Z),
            ∃ R' : SpaceRep π_inv t,
              (HoldsViaSome @Etale R.toBase → HoldsViaSome @Etale R'.toBase) ∧
              (HoldsViaSome @Surjective R.toBase → HoldsViaSome @Surjective R'.toBase) := by
      intro T t
      let t_X : StackInGroupoids.Hom (schemeStack T) X := t.vcomp P_Zinv.ι
      have ht_Z_mem : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (w : (schemeStack T).toSchPseudofunctor.obj S),
          Z.objects.prop S (((t_X.vcomp f).app S).toFunctor.obj w) := fun S w =>
        (Z.mem_inverseImage_iff f S ((t.app S).toFunctor.obj w).obj).mp
          ((t.app S).toFunctor.obj w).property
      let t_Z : StackInGroupoids.Hom (schemeStack T) Z.toStack := Z.lift (t_X.vcomp f) ht_Z_mem
      refine ⟨t_Z, fun R => ?_⟩
      let cmp (b : Scheme.{u}ᵒᵖ) :
          CategoricalPullback (p_Z.app ⟨b⟩).toFunctor (t_Z.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (π_inv.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := fun z =>
            { fst := ⟨((t.app ⟨b⟩).toFunctor.obj z.snd).obj, z.fst,
                (ObjectProperty.ι (PZ.prop ⟨b⟩)).mapIso z.iso.symm⟩
              snd := z.snd
              iso := Iso.refl _ }
          map := fun {x y} m =>
            { fst :=
                { fst := ((t.app ⟨b⟩).toFunctor.map m.snd).hom
                  snd := m.fst
                  w := by
                    have hw : ((p_Z.app ⟨b⟩).toFunctor.map m.fst).hom ≫ y.iso.hom.hom =
                        x.iso.hom.hom ≫ ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom :=
                      congrArg InducedCategory.Hom.hom m.w
                    have hinvX : x.iso.inv.hom ≫ x.iso.hom.hom = 𝟙 _ :=
                      congrArg InducedCategory.Hom.hom x.iso.inv_hom_id
                    have hinvY : y.iso.hom.hom ≫ y.iso.inv.hom = 𝟙 _ :=
                      congrArg InducedCategory.Hom.hom y.iso.hom_inv_id
                    change ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom ≫ y.iso.inv.hom =
                      x.iso.inv.hom ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst).hom
                    calc ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom ≫ y.iso.inv.hom
                        = (x.iso.inv.hom ≫ x.iso.hom.hom) ≫
                            ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom ≫ y.iso.inv.hom := by
                          rw [hinvX, Category.id_comp]
                      _ = x.iso.inv.hom ≫ (x.iso.hom.hom ≫ ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom) ≫
                            y.iso.inv.hom := by simp [Category.assoc]
                      _ = x.iso.inv.hom ≫ (((p_Z.app ⟨b⟩).toFunctor.map m.fst).hom ≫ y.iso.hom.hom) ≫
                            y.iso.inv.hom := by rw [← hw]
                      _ = x.iso.inv.hom ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst).hom := by
                          simp [Category.assoc, hinvY] }
              snd := m.snd
              w := by
                apply ObjectProperty.hom_ext
                change ((t.app ⟨b⟩).toFunctor.map m.snd).hom ≫ 𝟙 _ =
                  𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).hom
                simp }
          map_id := fun x => by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · have h := congrArg InducedCategory.Hom.hom ((t.app ⟨b⟩).toFunctor.map_id x.snd)
                exact h
              · rfl
            · rfl
          map_comp := fun m₁ m₂ => by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · have h := congrArg InducedCategory.Hom.hom
                  ((t.app ⟨b⟩).toFunctor.map_comp m₁.snd m₂.snd)
                exact h
              · rfl
            · rfl }
      have hCmpEquiv : ∀ b, (cmp b).IsEquivalence := fun b => by
        have _ : (cmp b).Full := ⟨by
          intro x y m
          have hm1 : m.fst.fst = ((t.app ⟨b⟩).toFunctor.map m.snd).hom := by
            have hw := congrArg InducedCategory.Hom.hom m.w
            change m.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).hom at hw
            simpa using hw
          let pre : x ⟶ y :=
            { fst := m.fst.snd
              snd := m.snd
              w := by
                apply ObjectProperty.hom_ext
                have hfw : ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom ≫ y.iso.inv.hom =
                    x.iso.inv.hom ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom := by
                  have h := m.fst.w
                  change (f.app ⟨b⟩).toFunctor.map m.fst.fst ≫ y.iso.inv.hom =
                    x.iso.inv.hom ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom at h
                  rw [hm1] at h
                  exact h
                have hhomX : x.iso.hom.hom ≫ x.iso.inv.hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom x.iso.hom_inv_id
                have hinvY : y.iso.inv.hom ≫ y.iso.hom.hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom y.iso.inv_hom_id
                change ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom ≫ y.iso.hom.hom =
                  x.iso.hom.hom ≫ ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom
                calc ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom ≫ y.iso.hom.hom
                    = (x.iso.hom.hom ≫ x.iso.inv.hom) ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom ≫
                        y.iso.hom.hom := by rw [hhomX, Category.id_comp]
                  _ = x.iso.hom.hom ≫ (x.iso.inv.hom ≫ ((p_Z.app ⟨b⟩).toFunctor.map m.fst.snd).hom) ≫
                        y.iso.hom.hom := by simp only [Category.assoc]
                  _ = x.iso.hom.hom ≫ (((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom ≫ y.iso.inv.hom) ≫
                        y.iso.hom.hom := by rw [← hfw]
                  _ = x.iso.hom.hom ≫ ((t_Z.app ⟨b⟩).toFunctor.map m.snd).hom := by
                      rw [Category.assoc, hinvY, Category.comp_id] }
          refine ⟨pre, CategoricalPullback.hom_ext (CategoricalPullback.hom_ext hm1.symm rfl) rfl⟩⟩
        have _ : (cmp b).Faithful := ⟨fun h =>
          CategoricalPullback.hom_ext (congrArg (fun k => k.fst.snd) h) (congrArg (fun k => k.snd) h)⟩
        have _ : (cmp b).EssSurj := ⟨by
          intro z
          let isoY : ((p_Z.app ⟨b⟩).toFunctor.obj z.fst.snd).obj ≅
              ((t_Z.app ⟨b⟩).toFunctor.obj z.snd).obj :=
            z.fst.iso.symm ≪≫ (f.app ⟨b⟩).toFunctor.mapIso
              ((ObjectProperty.ι (P_Zinv.prop ⟨b⟩)).mapIso z.iso)
          let x : CategoricalPullback (p_Z.app ⟨b⟩).toFunctor (t_Z.app ⟨b⟩).toFunctor :=
            ⟨z.fst.snd, z.snd, ObjectProperty.isoMk (PZ.prop ⟨b⟩) isoY⟩
          refine ⟨x, ⟨CategoricalPullback.mkIso
            (CategoricalPullback.mkIso
              ((ObjectProperty.ι (P_Zinv.prop ⟨b⟩)).mapIso z.iso.symm)
              (Iso.refl z.fst.snd) (by
                change (f.app ⟨b⟩).toFunctor.map z.iso.inv.hom ≫ z.fst.iso.hom =
                  ((f.app ⟨b⟩).toFunctor.map z.iso.inv.hom ≫ z.fst.iso.hom) ≫
                    (p_ZY.app ⟨b⟩).toFunctor.map (𝟙 z.fst.snd)
                rw [(p_ZY.app ⟨b⟩).toFunctor.map_id, Category.comp_id]))
            (Iso.refl z.snd) (by
              apply ObjectProperty.hom_ext
              change z.iso.inv.hom ≫ z.iso.hom.hom = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).hom
              rw [(t.app ⟨b⟩).toFunctor.map_id]
              change z.iso.inv.hom ≫ z.iso.hom.hom = 𝟙 _ ≫ 𝟙 _
              rw [Category.id_comp]
              exact congrArg InducedCategory.Hom.hom z.iso.inv_hom_id)⟩⟩⟩
        exact {}
      have hCmpNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (a : b ⟶ b'),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a ⋙ cmp b' ≅ cmp b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π_inv t a := by
        intro b b' a
        have hpZ_nat : ∀ (w : (schemeStack A_Z).toSchPseudofunctor.obj ⟨b⟩),
            ((Cat.Hom.toNatIso (p_ZY.naturality a.toLoc)).inv.app w) =
            ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).inv.app w).hom := by
          intro w
          change (((p_Z.vcomp PZ.ι).naturality a.toLoc).inv.toNatTrans.app w) =
            (((p_Z.naturality a.toLoc).inv.toNatTrans.app w).hom)
          simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
            Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv,
            Bicategory.whiskerLeftIso_inv, Cat.Hom.toNatTrans_comp,
            Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
            NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
          change ((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ ((p_Z.naturality a.toLoc).inv.toNatTrans.app w).hom) ≫ 𝟙 _) = _
          simp
        have htZ_nat : ∀ (s : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
            ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).hom.app s).hom =
            (f.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (t.naturality a.toLoc)).hom.app s).hom ≫
              ((Cat.Hom.toNatIso (f.naturality a.toLoc)).hom.app ((t.app ⟨b⟩).toFunctor.obj s).obj) := by
          intro s
          change (((t_X.vcomp f).naturality a.toLoc).hom.toNatTrans.app s) =
            (f.app ⟨b'⟩).toFunctor.map (((t.naturality a.toLoc).hom.toNatTrans.app s).hom) ≫
              ((f.naturality a.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj s).obj)
          simp only [t_X, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
            Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
            Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
            Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
            Bicategory.whiskerLeftIso_hom, Cat.Hom.toNatTrans_comp,
            Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
            NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
          change 𝟙 _ ≫ (f.app ⟨b'⟩).toFunctor.map
              (𝟙 _ ≫ ((t.naturality a.toLoc).hom.toNatTrans.app s).hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
              𝟙 _ ≫ ((f.naturality a.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj s).obj) ≫ 𝟙 _ = _
          simp only [Category.id_comp, Category.comp_id]
          erw [Category.comp_id]
        refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso
          (CategoricalPullback.mkIso
            ((ObjectProperty.ι (P_Zinv.prop ⟨b'⟩)).mapIso
              ((Cat.Hom.toNatIso (t.naturality a.toLoc)).app z.snd))
            (Iso.refl _) (by
              let nt := (Cat.Hom.toNatIso (t.naturality a.toLoc)).app z.snd
              have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f p_ZY a ((cmp b).obj z).fst
              have h2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.hom.hom =
                  ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).hom.app z.fst).hom ≫
                  (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map z.iso.hom.hom ≫
                  ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).inv.app z.snd).hom :=
                congrArg InducedCategory.Hom.hom (twoFibreProduct_map_obj_iso_hom.{u, u + 1} p_Z t_Z a z)
              have h2inv : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.inv.hom =
                  ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).hom.app z.snd).hom ≫
                  (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map z.iso.inv.hom ≫
                  ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).inv.app z.fst).hom := by
                apply (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.hom.hom).1
                have hhi : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.hom.hom ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.inv.hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.hom_inv_id
                have htp : ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).inv.app z.snd).hom ≫
                    ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).hom.app z.snd).hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom ((Cat.Hom.toNatIso (t_Z.naturality a.toLoc)).app z.snd).inv_hom_id
                have hpp : ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).hom.app z.fst).hom ≫
                    ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).inv.app z.fst).hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom ((Cat.Hom.toNatIso (p_Z.naturality a.toLoc)).app z.fst).hom_inv_id
                have hzz : z.iso.hom.hom ≫ z.iso.inv.hom = 𝟙 _ :=
                  congrArg InducedCategory.Hom.hom z.iso.hom_inv_id
                have hInvTriple : ∀ {X₁ X₂ X₃ X₄ : Y.toSchPseudofunctor.obj ⟨b'⟩}
                    (e₁ : X₁ ⟶ X₂) (e₁' : X₂ ⟶ X₁) (e₂ : X₂ ⟶ X₃) (e₂' : X₃ ⟶ X₂)
                    (e₃ : X₃ ⟶ X₄) (e₃' : X₄ ⟶ X₃),
                    e₁ ≫ e₁' = 𝟙 X₁ → e₂ ≫ e₂' = 𝟙 X₂ → e₃ ≫ e₃' = 𝟙 X₃ →
                    (e₁ ≫ e₂ ≫ e₃) ≫ (e₃' ≫ e₂' ≫ e₁') = 𝟙 X₁ := by
                  intro _ _ _ _ e₁ e₁' e₂ e₂' e₃ e₃' h₁' h₂' h₃'
                  calc (e₁ ≫ e₂ ≫ e₃) ≫ (e₃' ≫ e₂' ≫ e₁')
                      = e₁ ≫ e₂ ≫ (e₃ ≫ e₃') ≫ e₂' ≫ e₁' := by simp only [Category.assoc]
                    _ = e₁ ≫ (e₂ ≫ e₂') ≫ e₁' := by rw [h₃', Category.id_comp, Category.assoc]
                    _ = 𝟙 _ := by rw [h₂', Category.id_comp, h₁']
                have hmapzz : (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map z.iso.hom.hom ≫
                    (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map z.iso.inv.hom = 𝟙 _ := by
                  rw [← (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map_comp, hzz,
                    (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map_id]
                rw [hhi, h2]
                exact (hInvTriple _ _ _ _ _ _ hpp hmapzz htp).symm
              simp only [Functor.comp_obj, Iso.refl_hom]
              erw [(p_ZY.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
              change (f.app ⟨b'⟩).toFunctor.map nt.hom.hom ≫
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f p_ZY).map a.toLoc).toFunctor.obj ((cmp b).obj z).fst).iso.hom =
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p_Z t_Z a).obj z).iso.inv.hom
              rw [h1, h2inv, htZ_nat z.snd]
              dsimp only [cmp]
              erw [hpZ_nat z.fst]
              exact (Category.assoc _ _ _).symm))
          (Iso.refl _) (by
            apply ObjectProperty.hom_ext
            have hL := congrArg InducedCategory.Hom.hom
              (twoFibreProduct_map_obj_iso_hom.{u, u + 1} π_inv t a ((cmp b).obj z))
            let nt := (Cat.Hom.toNatIso (t.naturality a.toLoc)).app z.snd
            simp only [Functor.comp_obj, Iso.refl_hom]
            erw [(t.app ⟨b'⟩).toFunctor.map_id]
            change nt.hom.hom ≫
                (((TauCeti.Stack.twoFiberProduct.{u + 1, u} π_inv t).map a.toLoc).toFunctor.obj ((cmp b).obj z)).iso.hom.hom =
              𝟙 _ ≫ 𝟙 _
            rw [hL]
            change nt.hom.hom ≫ 𝟙 _ ≫
                (X.toSchPseudofunctor.map a.toLoc).toFunctor.map (𝟙 _) ≫ nt.inv.hom =
              𝟙 _ ≫ 𝟙 _
            rw [(X.toSchPseudofunctor.map a.toLoc).toFunctor.map_id, Category.id_comp,
              Category.comp_id]
            erw [Category.id_comp]
            exact congrArg InducedCategory.Hom.hom nt.hom_inv_id)) (by
          intro x y m
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · have h := congrArg InducedCategory.Hom.hom
                ((Cat.Hom.toNatIso (t.naturality a.toLoc)).hom.naturality m.snd)
              exact h
            · change ((schemeStack A_Z).toSchPseudofunctor.map a.toLoc).toFunctor.map m.fst ≫ 𝟙 _ =
                𝟙 _ ≫ ((schemeStack A_Z).toSchPseudofunctor.map a.toLoc).toFunctor.map m.fst
              simp
          · change ((schemeStack T).toSchPseudofunctor.map a.toLoc).toFunctor.map m.snd ≫ 𝟙 _ =
              𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map a.toLoc).toFunctor.map m.snd
            simp)
      let R' : SpaceRep π_inv t :=
        { space := R.space
          isAlgebraicSpace := R.isAlgebraicSpace
          equiv := fun b => R.equiv b ⋙ cmp b
          isEquivalence := fun b =>
            @Functor.isEquivalence_trans _ _ _ _ _ _ (R.equiv b) (cmp b)
              (R.isEquivalence b) (hCmpEquiv b)
          naturality := fun {b b'} a =>
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (R.naturality a) (cmp b') ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (R.equiv b) (hCmpNat a) ≪≫
              (Functor.associator _ _ _).symm }
      have hBase : R'.toBase = R.toBase := by
        ext b x; rfl
      exact ⟨R', fun h => hBase.symm ▸ h, fun h => hBase.symm ▸ h⟩
    refine ⟨h₁, ?_, ?_⟩
    · refine ⟨P_inv.isGroupoid, Z_inv.toStack.isGroupoid, fun T t => ?_⟩
      obtain ⟨t_Z, htr⟩ := hπ_rep T t
      obtain ⟨R, hR⟩ := hpZE.2.2 T t_Z
      obtain ⟨R', hE, _⟩ := htr R
      exact ⟨R', hE hR⟩
    · refine ⟨P_inv.isGroupoid, Z_inv.toStack.isGroupoid, fun T t => ?_⟩
      obtain ⟨t_Z, htr⟩ := hπ_rep T t
      obtain ⟨R, hR⟩ := hpZS.2.2 T t_Z
      obtain ⟨R', _, hS⟩ := htr R
      exact ⟨R', hS hR⟩
  · intro V
    let PV : Y.toSchPseudofunctor.ObjectProperty := V.objects
    let _ : PV.IsClosedUnderIsomorphisms := V.isClosedUnderIsomorphisms
    let _ : PV.IsClosedUnderMapObj := V.isClosedUnderMapObj
    let inclV : StackInGroupoids.Hom V.toStack Y := PV.ι
    let P_V : StackInGroupoids.{u} := twoFibreProductStack f inclV
    let V_inv : ClosedSubstack X := V.inverseImage f
    let P_Vinv : X.toSchPseudofunctor.ObjectProperty := V_inv.objects
    let _ : P_Vinv.IsClosedUnderIsomorphisms := V_inv.isClosedUnderIsomorphisms
    let _ : P_Vinv.IsClosedUnderMapObj := V_inv.isClosedUnderMapObj
    have h₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : P_V.toSchPseudofunctor.obj T),
        V_inv.objects.prop T (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f inclV).app T).toFunctor.obj w) := by
      intro T w
      change (V.inverseImage f).objects.prop T w.fst
      rw [V.mem_inverseImage_iff f T w.fst]
      have _ := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (PV.prop T).prop_of_iso w.iso.symm w.snd.property
    let π_V : StackInGroupoids.Hom P_V V_inv.toStack :=
      V_inv.lift (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f inclV) h₂
    have hπV_rep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V_inv.toStack),
        ∃ R : SpaceRep π_V t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      intro T t
      let eqv (b : Scheme.{u}ᵒᵖ) :
          ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) ⥤
            CategoricalPullback (π_V.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj := fun s =>
            { fst := ⟨((t.app ⟨b⟩).toFunctor.obj s).obj,
                ⟨(f.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj s).obj,
                  (V.mem_inverseImage_iff f ⟨b⟩ _).mp ((t.app ⟨b⟩).toFunctor.obj s).property⟩,
                Iso.refl _⟩
              snd := s
              iso := Iso.refl _ }
          map := fun {s₁ s₂} k =>
            { fst := ⟨((t.app ⟨b⟩).toFunctor.map k).hom,
                ObjectProperty.homMk ((f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k).hom),
                by
                  change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k).hom ≫ 𝟙 _ =
                    𝟙 _ ≫ (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k).hom
                  simp⟩
              snd := k
              w := by
                apply ObjectProperty.hom_ext
                change ((t.app ⟨b⟩).toFunctor.map k).hom ≫ 𝟙 _ = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map k).hom
                simp }
          map_id := fun s => by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · have h := congrArg InducedCategory.Hom.hom ((t.app ⟨b⟩).toFunctor.map_id s)
                exact h
              · apply ObjectProperty.hom_ext
                change (f.app ⟨b⟩).toFunctor.map
                  ((t.app ⟨b⟩).toFunctor.map
                    (𝟙 (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from s))).hom = 𝟙 _
                rw [(t.app ⟨b⟩).toFunctor.map_id]
                exact (f.app ⟨b⟩).toFunctor.map_id _
            · rfl
          map_comp := fun {s₁ s₂ s₃} k₁ k₂ => by
            apply CategoricalPullback.hom_ext
            · apply CategoricalPullback.hom_ext
              · have h := congrArg InducedCategory.Hom.hom ((t.app ⟨b⟩).toFunctor.map_comp k₁ k₂)
                exact h
              · apply ObjectProperty.hom_ext
                have h := congrArg InducedCategory.Hom.hom ((t.app ⟨b⟩).toFunctor.map_comp k₁ k₂)
                change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (k₁ ≫ k₂)).hom =
                  (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k₁).hom ≫
                    (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k₂).hom
                rw [h]
                exact (f.app ⟨b⟩).toFunctor.map_comp
                  ((t.app ⟨b⟩).toFunctor.map k₁).hom ((t.app ⟨b⟩).toFunctor.map k₂).hom
            · rfl }
      have hEqvEquiv : ∀ b, (eqv b).IsEquivalence := fun b => by
        have _ : (eqv b).Full := ⟨by
          intro s₁ s₂ m
          have hs : s₁ = s₂ := hDiscreteEq m.snd
          subst hs
          have hms : m.snd = 𝟙 s₁ := hDiscreteHomSub _ _
          have hm1 : m.fst.fst = 𝟙 _ := by
            have hw := congrArg InducedCategory.Hom.hom m.w
            change m.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map m.snd).hom at hw
            erw [hms, (t.app ⟨b⟩).toFunctor.map_id] at hw
            change m.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ at hw
            simpa using hw
          have hm2 : m.fst.snd.hom = 𝟙 _ := by
            have hfw := m.fst.w
            change (f.app ⟨b⟩).toFunctor.map m.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ m.fst.snd.hom at hfw
            rw [hm1, (f.app ⟨b⟩).toFunctor.map_id] at hfw
            simpa using hfw.symm
          refine ⟨𝟙 s₁, ?_⟩
          apply CategoricalPullback.hom_ext
          · apply CategoricalPullback.hom_ext
            · change ((t.app ⟨b⟩).toFunctor.map
                (𝟙 (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from s₁))).hom = m.fst.fst
              rw [(t.app ⟨b⟩).toFunctor.map_id]
              exact hm1.symm
            · apply ObjectProperty.hom_ext
              change (f.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map
                (𝟙 (show (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ from s₁))).hom = m.fst.snd.hom
              rw [(t.app ⟨b⟩).toFunctor.map_id]
              change (f.app ⟨b⟩).toFunctor.map (𝟙 _) = m.fst.snd.hom
              rw [(f.app ⟨b⟩).toFunctor.map_id, hm2]
          · exact hDiscreteHomSub _ _⟩
        have _ : (eqv b).Faithful := ⟨fun _ => hDiscreteHomSub _ _⟩
        have _ : (eqv b).EssSurj := ⟨by
          intro z
          let isoX := (ObjectProperty.ι (P_Vinv.prop ⟨b⟩)).mapIso z.iso
          let isoY : (f.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj z.snd).obj ≅
              z.fst.snd.obj :=
            (f.app ⟨b⟩).toFunctor.mapIso isoX.symm ≪≫ z.fst.iso
          refine ⟨z.snd, ⟨CategoricalPullback.mkIso
            (CategoricalPullback.mkIso isoX.symm (ObjectProperty.isoMk (PV.prop ⟨b⟩) isoY) (by
              change (f.app ⟨b⟩).toFunctor.map isoX.inv ≫ z.fst.iso.hom =
                𝟙 _ ≫ ((f.app ⟨b⟩).toFunctor.map isoX.inv ≫ z.fst.iso.hom)
              simp))
            (Iso.refl z.snd) (by
              apply ObjectProperty.hom_ext
              change z.iso.inv.hom ≫ z.iso.hom.hom = 𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd)).hom
              rw [(t.app ⟨b⟩).toFunctor.map_id]
              change z.iso.inv.hom ≫ z.iso.hom.hom = 𝟙 _ ≫ 𝟙 _
              rw [Category.id_comp]
              exact congrArg InducedCategory.Hom.hom z.iso.inv_hom_id)⟩⟩⟩
        exact {}
      let R_id : SpaceRep π_V t :=
        { space := yoneda.obj T
          isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T
          equiv := eqv
          isEquivalence := hEqvEquiv
          naturality := fun {b b'} a =>
            NatIso.ofComponents (fun s =>
              let nt := (Cat.Hom.toNatIso (t.naturality a.toLoc)).app s
              let nf := (Cat.Hom.toNatIso (f.naturality a.toLoc)).app ((t.app ⟨b⟩).toFunctor.obj s).obj
              CategoricalPullback.mkIso
                (CategoricalPullback.mkIso
                  ((ObjectProperty.ι (P_Vinv.prop ⟨b'⟩)).mapIso nt)
                  (ObjectProperty.isoMk (PV.prop ⟨b'⟩)
                    ((f.app ⟨b'⟩).toFunctor.mapIso
                      ((ObjectProperty.ι (P_Vinv.prop ⟨b'⟩)).mapIso nt) ≪≫ nf))
                  (by
                    have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f PV.ι a ((eqv b).obj s).fst
                    change (f.app ⟨b'⟩).toFunctor.map nt.hom.hom ≫
                        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} f PV.ι).map a.toLoc).toFunctor.obj ((eqv b).obj s).fst).iso.hom =
                      𝟙 _ ≫ ((f.app ⟨b'⟩).toFunctor.map nt.hom.hom ≫ nf.hom)
                    rw [h1]
                    dsimp only [eqv]
                    change (f.app ⟨b'⟩).toFunctor.map nt.hom.hom ≫
                        nf.hom ≫ (Y.toSchPseudofunctor.map a.toLoc).toFunctor.map (𝟙 _) ≫ 𝟙 _ =
                      𝟙 _ ≫ (f.app ⟨b'⟩).toFunctor.map nt.hom.hom ≫ nf.hom
                    rw [(Y.toSchPseudofunctor.map a.toLoc).toFunctor.map_id, Category.comp_id]
                    erw [Category.comp_id, Category.id_comp]))
                (Iso.refl _) (by
                  apply ObjectProperty.hom_ext
                  have hL := congrArg InducedCategory.Hom.hom
                    (twoFibreProduct_map_obj_iso_hom.{u, u + 1} π_V t a ((eqv b).obj s))
                  simp only [Iso.refl_hom]
                  erw [(t.app ⟨b'⟩).toFunctor.map_id]
                  change nt.hom.hom ≫
                      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} π_V t).map a.toLoc).toFunctor.obj ((eqv b).obj s)).iso.hom.hom =
                    𝟙 _ ≫ 𝟙 _
                  rw [hL]
                  change nt.hom.hom ≫ 𝟙 _ ≫
                      (X.toSchPseudofunctor.map a.toLoc).toFunctor.map (𝟙 _) ≫ nt.inv.hom =
                    𝟙 _ ≫ 𝟙 _
                  rw [(X.toSchPseudofunctor.map a.toLoc).toFunctor.map_id, Category.id_comp,
                    Category.comp_id]
                  erw [Category.id_comp]
                  exact congrArg InducedCategory.Hom.hom nt.hom_inv_id))
              (fun {s₁ s₂} k => by
                have hs : s₁ = s₂ := hDiscreteEq k
                subst hs
                have hk : k = 𝟙 s₁ := hDiscreteHomSub _ _
                subst hk
                apply CategoricalPullback.hom_ext
                · apply CategoricalPullback.hom_ext
                  · simp
                  · apply ObjectProperty.hom_ext
                    simp
                · exact hDiscreteHomSub _ _) }
      have hBase : R_id.toBase = 𝟙 (yoneda.obj T) := by
        ext b x; rfl
      refine ⟨R_id, ?_, ?_⟩
      · refine ⟨⟨T, 𝟙 (yoneda.obj T),
          TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))⟩, ?_⟩
        rw [hBase, Category.comp_id]
        change Etale (yoneda.preimage (yoneda.map (𝟙 T)))
        rw [Functor.preimage_map]
        infer_instance
      · refine ⟨⟨T, 𝟙 (yoneda.obj T),
          TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))⟩, ?_⟩
        rw [hBase, Category.comp_id]
        change Surjective (yoneda.preimage (yoneda.map (𝟙 T)))
        rw [Functor.preimage_map]
        infer_instance
    refine ⟨h₂,
      ⟨P_V.isGroupoid, V_inv.toStack.isGroupoid, fun T t =>
        let ⟨R, hE, _⟩ := hπV_rep T t; ⟨R, hE⟩⟩,
      ⟨P_V.isGroupoid, V_inv.toStack.isGroupoid, fun T t =>
        let ⟨R, _, hS⟩ := hπV_rep T t; ⟨R, hS⟩⟩⟩

end HodgeAtoms.Stack
