module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

/-!
# The base change of an étale atlas to a closed substack is an atlas
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `S` be a stack over a scheme `B`, `D` a closed substack of `S`, and `p : h_U ⟶ S` a
representable étale surjective morphism. If `h_Z` is equivalent to the 2-fibre product `D ×_S h_U`,
then the composite of the equivalence with the first projection `D ×_S h_U ⟶ D` is a
representable étale surjective morphism `h_Z ⟶ D`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas_fst"]
theorem closed_chart_atlas_fst {B : Scheme.{u}} (S : StackOver B) (D : ClosedSubstack S.X)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) S.X)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p) (Z : Scheme.{u})
    (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S D).left p)) :
    IsRepresentableWith (HoldsViaSome @Etale)
        (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (ClosedSubstack.inclusionOver S D).left p) ∧
      IsRepresentableWith (HoldsViaSome @Surjective)
        (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (ClosedSubstack.inclusionOver S D).left p) := by
  let i : D.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver S D).left
  let pZ : StackInGroupoids.Hom (schemeStack Z) D.toStack :=
    e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p
  have he_eq : ∀ b : Scheme.{u}ᵒᵖ, (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
    have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
    · simpa using Cat.Hom.toNatIso η
    · simpa using Cat.Hom.toNatIso ε
  let εIso (b : Scheme.{u}ᵒᵖ) :
      (e.inv.app ⟨b⟩).toFunctor ⋙ (e.hom.app ⟨b⟩).toFunctor ≅
        𝟭 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).obj ⟨b⟩) :=
    Cat.Hom.toNatIso
      (Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id))
  have hrep : ∀ (P : BaseHomProperty.{u}),
      IsRepresentableWith P p → IsRepresentableWith P pZ := by
    intro P hp
    refine ⟨?_, ?_, ?_⟩
    · intro T
      exact (schemeStack Z).isGroupoid T
    · intro T
      exact D.toStack.isGroupoid T
    · intro T t
      let tHom : (schemeStack T).toSchPseudofunctor ⟶ D.toStack.toSchPseudofunctor := t
      let ti : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor := tHom ≫ i
      obtain ⟨R, hP⟩ := hp.2.2 T ti
      let wObj (b : Scheme.{u}ᵒᵖ)
          (x : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (ti.app ⟨b⟩).toFunctor) :
          Limits.CategoricalPullback (i.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
        { fst := (t.app ⟨b⟩).toFunctor.obj x.snd
          snd := x.fst
          iso := x.iso.symm }
      let wMap (b : Scheme.{u}ᵒᵖ)
          {x y : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (ti.app ⟨b⟩).toFunctor}
          (φ : x ⟶ y) : wObj b x ⟶ wObj b y :=
        { fst := (t.app ⟨b⟩).toFunctor.map φ.snd
          snd := φ.fst
          w := by
            have hw := φ.w
            change (i.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd) ≫ y.iso.inv =
              x.iso.inv ≫ (p.app ⟨b⟩).toFunctor.map φ.fst
            erw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
            exact hw.symm }
      let Φ (b : Scheme.{u}ᵒᵖ) :
          Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (ti.app ⟨b⟩).toFunctor ⥤
            Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
        { obj x :=
            { fst := (e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)
              snd := x.snd
              iso := (Limits.CategoricalPullback.π₁ _ _).mapIso ((εIso b).app (wObj b x)) }
          map {x y} φ :=
            { fst := (e.inv.app ⟨b⟩).toFunctor.map (wMap b φ)
              snd := φ.snd
              w := by
                have hnat := (εIso b).hom.naturality (wMap b φ)
                exact congrArg Limits.CategoricalPullback.Hom.fst hnat }
          map_id x := by
            apply Limits.CategoricalPullback.hom_ext
            · have hid : wMap b (𝟙 x) = 𝟙 (wObj b x) := by
                apply Limits.CategoricalPullback.hom_ext
                · change (t.app ⟨b⟩).toFunctor.map (𝟙 x.snd) = 𝟙 _
                  exact CategoryTheory.Functor.map_id _ _
                · rfl
              change (e.inv.app ⟨b⟩).toFunctor.map (wMap b (𝟙 x)) = 𝟙 _
              rw [hid]
              exact CategoryTheory.Functor.map_id _ _
            · rfl
          map_comp φ ψ := by
            apply Limits.CategoricalPullback.hom_ext
            · have hcomp : wMap b (φ ≫ ψ) = wMap b φ ≫ wMap b ψ := by
                apply Limits.CategoricalPullback.hom_ext
                · change (t.app ⟨b⟩).toFunctor.map (φ.snd ≫ ψ.snd) = _
                  exact CategoryTheory.Functor.map_comp _ _ _
                · rfl
              change (e.inv.app ⟨b⟩).toFunctor.map (wMap b (φ ≫ ψ)) = _
              rw [hcomp]
              exact CategoryTheory.Functor.map_comp _ _ _
            · rfl }
      have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := by
        intro b
        have : (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := he_eq b
        let heFF := Functor.FullyFaithful.ofFullyFaithful (e.hom.app ⟨b⟩).toFunctor
        let Ψ : Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
            Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (ti.app ⟨b⟩).toFunctor :=
          { obj y :=
              let w' := (e.hom.app ⟨b⟩).toFunctor.obj y.fst
              { fst := w'.snd
                snd := y.snd
                iso := w'.iso.symm ≪≫ (i.app ⟨b⟩).toFunctor.mapIso y.iso }
            map {y₁ y₂} ψ :=
              { fst := ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).snd
                snd := ψ.snd
                w := by
                  have hw1 := ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).w
                  have hsw :
                      (p.app ⟨b⟩).toFunctor.map ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).snd ≫
                        ((e.hom.app ⟨b⟩).toFunctor.obj y₂.fst).iso.inv =
                      ((e.hom.app ⟨b⟩).toFunctor.obj y₁.fst).iso.inv ≫
                        (i.app ⟨b⟩).toFunctor.map ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).fst := by
                    erw [Iso.comp_inv_eq, Category.assoc, hw1, Iso.inv_hom_id_assoc]
                  change (p.app ⟨b⟩).toFunctor.map ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).snd ≫
                      (((e.hom.app ⟨b⟩).toFunctor.obj y₂.fst).iso.inv ≫
                        (i.app ⟨b⟩).toFunctor.map y₂.iso.hom) =
                    (((e.hom.app ⟨b⟩).toFunctor.obj y₁.fst).iso.inv ≫
                        (i.app ⟨b⟩).toFunctor.map y₁.iso.hom) ≫
                      (i.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map ψ.snd)
                  erw [← Category.assoc, hsw, Category.assoc, ← CategoryTheory.Functor.map_comp,
                    Category.assoc, ← CategoryTheory.Functor.map_comp]
                  congr 2
                  exact ψ.w }
            map_id y := by
              apply Limits.CategoricalPullback.hom_ext
              · change ((e.hom.app ⟨b⟩).toFunctor.map (𝟙 y.fst)).snd = 𝟙 _
                rw [CategoryTheory.Functor.map_id]
                rfl
              · rfl
            map_comp ψ₁ ψ₂ := by
              apply Limits.CategoricalPullback.hom_ext
              · change ((e.hom.app ⟨b⟩).toFunctor.map (ψ₁.fst ≫ ψ₂.fst)).snd = _
                rw [CategoryTheory.Functor.map_comp]
                rfl
              · rfl }
        let unitInv : Φ b ⋙ Ψ ≅ 𝟭 _ :=
          NatIso.ofComponents
            (fun x => Limits.CategoricalPullback.mkIso
              ((Limits.CategoricalPullback.π₂ _ _).mapIso ((εIso b).app (wObj b x)))
              (Iso.refl x.snd)
              (by
                have hw := ((εIso b).hom.app (wObj b x)).w
                change (p.app ⟨b⟩).toFunctor.map ((εIso b).hom.app (wObj b x)).snd ≫ x.iso.hom =
                  (((e.hom.app ⟨b⟩).toFunctor.obj ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x))).iso.inv ≫
                    (i.app ⟨b⟩).toFunctor.map ((εIso b).hom.app (wObj b x)).fst) ≫
                    (ti.app ⟨b⟩).toFunctor.map (𝟙 x.snd)
                rw [CategoryTheory.Functor.map_id]
                erw [Category.comp_id, Iso.eq_inv_comp, ← Category.assoc, ← hw]
                erw [Category.assoc]
                change (i.app ⟨b⟩).toFunctor.map ((εIso b).hom.app (wObj b x)).fst ≫
                  x.iso.inv ≫ x.iso.hom = _
                erw [Iso.inv_hom_id, Category.comp_id]))
            (by
              intro x₁ x₂ φ
              apply Limits.CategoricalPullback.hom_ext
              · exact congrArg Limits.CategoricalPullback.Hom.snd ((εIso b).hom.naturality (wMap b φ))
              · change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd
                simp)
        let η' (z : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩) :
            z ≅ (e.inv.app ⟨b⟩).toFunctor.obj ((e.hom.app ⟨b⟩).toFunctor.obj z) :=
          heFF.preimageIso ((εIso b).app ((e.hom.app ⟨b⟩).toFunctor.obj z)).symm
        let θ (y : Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
            (e.hom.app ⟨b⟩).toFunctor.obj y.fst ≅ wObj b (Ψ.obj y) :=
          Limits.CategoricalPullback.mkIso y.iso (Iso.refl _) (by
            change (i.app ⟨b⟩).toFunctor.map y.iso.hom ≫
                ((i.app ⟨b⟩).toFunctor.map y.iso.inv ≫
                  ((e.hom.app ⟨b⟩).toFunctor.obj y.fst).iso.hom) =
              ((e.hom.app ⟨b⟩).toFunctor.obj y.fst).iso.hom ≫ (p.app ⟨b⟩).toFunctor.map (𝟙 _)
            erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
              Category.comp_id])
        let counitInv : 𝟭 _ ≅ Ψ ⋙ Φ b :=
          NatIso.ofComponents
            (fun y => Limits.CategoricalPullback.mkIso
              (η' y.fst ≪≫ (e.inv.app ⟨b⟩).toFunctor.mapIso (θ y))
              (Iso.refl y.snd)
              (by
                change ((e.hom.app ⟨b⟩).toFunctor.map
                    ((η' y.fst).hom ≫ (e.inv.app ⟨b⟩).toFunctor.map (θ y).hom)).fst ≫
                    ((εIso b).hom.app (wObj b (Ψ.obj y))).fst =
                  y.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
                have hkey : (e.hom.app ⟨b⟩).toFunctor.map
                    ((η' y.fst).hom ≫ (e.inv.app ⟨b⟩).toFunctor.map (θ y).hom) ≫
                    (εIso b).hom.app (wObj b (Ψ.obj y)) = (θ y).hom := by
                  rw [CategoryTheory.Functor.map_comp, Category.assoc]
                  erw [(εIso b).hom.naturality (θ y).hom]
                  rw [← Category.assoc]
                  have hη : (e.hom.app ⟨b⟩).toFunctor.map (η' y.fst).hom =
                      (εIso b).inv.app ((e.hom.app ⟨b⟩).toFunctor.obj y.fst) :=
                    heFF.map_preimage _
                  rw [hη, (εIso b).inv_hom_id_app]
                  exact Category.id_comp _
                have hfst := congrArg Limits.CategoricalPullback.Hom.fst hkey
                rw [CategoryTheory.Functor.map_id, Category.comp_id]
                exact hfst))
            (by
              intro y₁ y₂ ψ
              apply Limits.CategoricalPullback.hom_ext
              · apply heFF.map_injective
                change (e.hom.app ⟨b⟩).toFunctor.map
                    (ψ.fst ≫ (η' y₂.fst).hom ≫ (e.inv.app ⟨b⟩).toFunctor.map (θ y₂).hom) =
                  (e.hom.app ⟨b⟩).toFunctor.map
                    (((η' y₁.fst).hom ≫ (e.inv.app ⟨b⟩).toFunctor.map (θ y₁).hom) ≫
                      (e.inv.app ⟨b⟩).toFunctor.map (wMap b (Ψ.map ψ)))
                rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
                  CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
                have hη1 : (e.hom.app ⟨b⟩).toFunctor.map (η' y₁.fst).hom =
                    (εIso b).inv.app ((e.hom.app ⟨b⟩).toFunctor.obj y₁.fst) :=
                  heFF.map_preimage _
                have hη2 : (e.hom.app ⟨b⟩).toFunctor.map (η' y₂.fst).hom =
                    (εIso b).inv.app ((e.hom.app ⟨b⟩).toFunctor.obj y₂.fst) :=
                  heFF.map_preimage _
                rw [hη1, hη2, ← Category.assoc]
                have hnat := (εIso b).inv.naturality ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst)
                change ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst ≫
                    (εIso b).inv.app ((e.hom.app ⟨b⟩).toFunctor.obj y₂.fst)) ≫
                    (e.hom.app ⟨b⟩).toFunctor.map ((e.inv.app ⟨b⟩).toFunctor.map (θ y₂).hom) = _
                erw [hnat, Category.assoc]
                simp only [Category.assoc]
                congr 1
                change (e.hom.app ⟨b⟩).toFunctor.map
                    ((e.inv.app ⟨b⟩).toFunctor.map ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst)) ≫
                    (e.hom.app ⟨b⟩).toFunctor.map ((e.inv.app ⟨b⟩).toFunctor.map (θ y₂).hom) =
                  (e.hom.app ⟨b⟩).toFunctor.map ((e.inv.app ⟨b⟩).toFunctor.map (θ y₁).hom) ≫
                    (e.hom.app ⟨b⟩).toFunctor.map ((e.inv.app ⟨b⟩).toFunctor.map (wMap b (Ψ.map ψ)))
                have h12 : (e.hom.app ⟨b⟩).toFunctor.map ψ.fst ≫ (θ y₂).hom =
                    (θ y₁).hom ≫ wMap b (Ψ.map ψ) := by
                  apply Limits.CategoricalPullback.hom_ext
                  · exact ψ.w
                  · change ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).snd ≫ 𝟙 _ =
                      𝟙 _ ≫ ((e.hom.app ⟨b⟩).toFunctor.map ψ.fst).snd
                    simp
                have h13 := congrArg (fun f => (e.hom.app ⟨b⟩).toFunctor.map
                    ((e.inv.app ⟨b⟩).toFunctor.map f)) h12
                erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
                  CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h13
                exact h13
              · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
                simp)
        exact Functor.IsEquivalence.mk' Ψ unitInv.symm counitInv.symm
      have hΦ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u ⋙ Φ b' ≅ Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pZ t u := by
        intro b b' u
        let τ (x : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (ti.app ⟨b⟩).toFunctor) :
            wObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).obj x) ≅
              ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x) :=
          Limits.CategoricalPullback.mkIso
            ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app x.snd)
            (Iso.refl _)
            (by
              have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} i p u (wObj b x)
              have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} p ti u x
              change (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x)).iso.hom =
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).obj x).iso.inv ≫ (p.app ⟨b'⟩).toFunctor.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, Category.comp_id]
              refine (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).obj x).iso.hom).1 ?_
              erw [Iso.hom_inv_id, h1, h2]
              have hti : (ti.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                  (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                  (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
                  𝟙 _ := by
                have hinv : (ti.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                    (ti.naturality u.toLoc).hom.toNatTrans.app x.snd = 𝟙 _ :=
                  Cat.Hom.inv_hom_id_toNatTrans_app _ _
                have hhom : (ti.naturality u.toLoc).hom.toNatTrans.app x.snd =
                    (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) := by
                  change 𝟙 _ ≫ (i.app ⟨b'⟩).toFunctor.map
                      ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    𝟙 _ ≫ (i.naturality u.toLoc).hom.toNatTrans.app
                      ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫ 𝟙 _ = _
                  simp
                erw [← hhom]
                exact hinv
              change ((p.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                  (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
                  (ti.naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
                (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫
                (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv ≫
                (p.naturality u.toLoc).inv.toNatTrans.app x.fst = 𝟙 _
              have hti_mid : (ti.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                  (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                  (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫
                  (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv ≫
                  (p.naturality u.toLoc).inv.toNatTrans.app x.fst =
                (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv ≫
                  (p.naturality u.toLoc).inv.toNatTrans.app x.fst := by
                have hbr : (ti.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                    (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫
                    (S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv ≫
                    (p.naturality u.toLoc).inv.toNatTrans.app x.fst =
                  ((ti.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
                    (i.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
                    (i.naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd)) ≫
                    ((S.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.inv ≫
                      (p.naturality u.toLoc).inv.toNatTrans.app x.fst) :=
                  ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
                erw [hbr, hti, Category.id_comp]
                rfl
              erw [Category.assoc, Category.assoc, hti_mid,
                ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
                CategoryTheory.Functor.map_id, Category.id_comp]
              exact Cat.Hom.hom_inv_id_toNatTrans_app _ _)
        refine NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso
            ((e.inv.app ⟨b'⟩).toFunctor.mapIso (τ x) ≪≫
              (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)).app (wObj b x))
            (Iso.refl _)
            (by
              have hpZ_map := twoFibreProduct_map_obj_iso_hom.{u, u + 1} pZ t u ((Φ b).obj x)
              change (pZ.app ⟨b'⟩).toFunctor.map
                  ((e.inv.app ⟨b'⟩).toFunctor.map (τ x).hom ≫
                    (e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                  ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pZ t u).obj ((Φ b).obj x)).iso.hom =
                ((εIso b').hom.app (wObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).obj x))).fst ≫
                  (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id]
              erw [Category.comp_id, CategoryTheory.Functor.map_comp, Category.assoc, hpZ_map]
              have hcou := congrArg (fun f => (f.toNatTrans.app (wObj b x)).fst)
                (e.counit.hom.as.naturality u.toLoc)
              have hcou' :
                  ((εIso b').hom.app (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x))).fst =
                  (pZ.app ⟨b'⟩).toFunctor.map
                      ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                    (pZ.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) ≫
                    (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      ((εIso b).hom.app (wObj b x)).fst := by
                have hcou0 :
                    ((εIso b').hom.app (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x))).fst ≫
                      𝟙 _ ≫ 𝟙 _ =
                    (𝟙 _ ≫ (pZ.app ⟨b'⟩).toFunctor.map
                        ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                      𝟙 _ ≫ ((e.hom.naturality u.toLoc).hom.toNatTrans.app
                        ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x))).fst ≫ 𝟙 _) ≫
                      (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((εIso b).hom.app (wObj b x)).fst :=
                  hcou
                have hpZ_nat :
                    (pZ.naturality u.toLoc).hom.toNatTrans.app
                        ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) =
                    ((e.hom.naturality u.toLoc).hom.toNatTrans.app
                        ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x))).fst := by
                  change 𝟙 _ ≫ ((e.hom.naturality u.toLoc).hom.toNatTrans.app _).fst ≫
                    𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
                  simp
                repeat erw [Category.comp_id] at hcou0
                repeat erw [Category.id_comp] at hcou0
                erw [Category.assoc] at hcou0
                rw [hpZ_nat]
                exact hcou0
              change (pZ.app ⟨b'⟩).toFunctor.map ((e.inv.app ⟨b'⟩).toFunctor.map (τ x).hom) ≫
                  (pZ.app ⟨b'⟩).toFunctor.map
                    ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                  (pZ.naturality u.toLoc).hom.toNatTrans.app
                    ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) ≫
                  (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((εIso b).hom.app (wObj b x)).fst ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd = _
              have hmid :
                  (pZ.app ⟨b'⟩).toFunctor.map
                      ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                    (pZ.naturality u.toLoc).hom.toNatTrans.app
                      ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) ≫
                    (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                      ((εIso b).hom.app (wObj b x)).fst ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
                  ((εIso b').hom.app
                      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x))).fst ≫
                    (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                have hbr :
                    (pZ.app ⟨b'⟩).toFunctor.map
                        ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                      (pZ.naturality u.toLoc).hom.toNatTrans.app
                        ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) ≫
                      (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((εIso b).hom.app (wObj b x)).fst ≫
                      (t.naturality u.toLoc).inv.toNatTrans.app x.snd =
                    ((pZ.app ⟨b'⟩).toFunctor.map
                        ((e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                      (pZ.naturality u.toLoc).hom.toNatTrans.app
                        ((e.inv.app ⟨b⟩).toFunctor.obj (wObj b x)) ≫
                      (D.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map
                        ((εIso b).hom.app (wObj b x)).fst) ≫
                      (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                  simp only [Category.assoc]
                erw [hbr, ← hcou']
                rfl
              erw [hmid, ← Category.assoc]
              have hnat' :
                  (pZ.app ⟨b'⟩).toFunctor.map ((e.inv.app ⟨b'⟩).toFunctor.map (τ x).hom) ≫
                    ((εIso b').hom.app (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x))).fst =
                  ((εIso b').hom.app (wObj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).obj x))).fst ≫
                    (t.naturality u.toLoc).hom.toNatTrans.app x.snd :=
                congrArg Limits.CategoricalPullback.Hom.fst ((εIso b').hom.naturality (τ x).hom)
              change (((pZ.app ⟨b'⟩).toFunctor.map
                  ((e.inv.app ⟨b'⟩).toFunctor.map (τ x).hom) ≫
                ((εIso b').hom.app (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i p).map u.toLoc).toFunctor.obj (wObj b x))).fst)) ≫
                  (t.naturality u.toLoc).inv.toNatTrans.app x.snd = _
              rw [hnat']
              erw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]))
          (by
            intro x y φ
            apply Limits.CategoricalPullback.hom_ext
            · change (e.inv.app ⟨b'⟩).toFunctor.map (wMap b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p ti u).map φ)) ≫
                  ((e.inv.app ⟨b'⟩).toFunctor.map (τ y).hom ≫
                    (e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b y)) =
                ((e.inv.app ⟨b'⟩).toFunctor.map (τ x).hom ≫
                    (e.inv.naturality u.toLoc).hom.toNatTrans.app (wObj b x)) ≫
                  ((schemeStack Z).toSchPseudofunctor.map u.toLoc).toFunctor.map
                    ((e.inv.app ⟨b⟩).toFunctor.map (wMap b φ))
              erw [Category.assoc,
                ← (e.inv.naturality u.toLoc).hom.toNatTrans.naturality (wMap b φ),
                ← Category.assoc, ← Category.assoc,
                ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              congr 2
              apply Limits.CategoricalPullback.hom_ext
              · exact (t.naturality u.toLoc).hom.toNatTrans.naturality φ.snd
              · change ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.fst ≫ 𝟙 _ =
                  𝟙 _ ≫ ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.fst
                simp
            · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd ≫ 𝟙 _ =
                𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd
              simp)
      let R' : SpaceRep pZ t :=
        { space := R.space
          isAlgebraicSpace := R.isAlgebraicSpace
          equiv b := R.equiv b ⋙ Φ b
          isEquivalence b :=
            @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) (hΦ_eq b)
          naturality {b b'} u :=
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (R.equiv b) (hΦ_nat u) ≪≫
              (Functor.associator _ _ _).symm }
      have htoBase : R'.toBase = R.toBase := rfl
      exact ⟨R', htoBase ▸ hP⟩
  exact ⟨hrep _ hpe, hrep _ hps⟩

/-- Let `S` be a stack over a scheme `B`, `D` a closed substack of `S`, and `p : h_U ⟶ S` a
representable étale surjective morphism. If `h_Z` is equivalent to the 2-fibre product `D ×_S h_U`,
then there is a representable étale surjective morphism `h_Z ⟶ D`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas"]
theorem closed_chart_atlas {B : Scheme.{u}} (S : StackOver B) (D : ClosedSubstack S.X)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) S.X)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p) (Z : Scheme.{u})
    (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S D).left p)) :
    ∃ pZ : StackInGroupoids.Hom (schemeStack Z) D.toStack,
      IsRepresentableWith (HoldsViaSome @Etale) pZ ∧
        IsRepresentableWith (HoldsViaSome @Surjective) pZ :=
  ⟨e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.inclusionOver S D).left p,
    (closed_chart_atlas_fst S D U p hpe hps Z e).1,
    (closed_chart_atlas_fst S D U p hpe hps Z e).2⟩

end HodgeAtoms.Stack.IntegralSubstack
