module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- Transport of representatives along a summand inclusion induces a morphism of
iso-class presheaves from the summand fibre product to the coproduct fibre product. -/
@[blueprint "coproduct_summand_incl_exists"]
theorem coproductFibreSummandIncl_exists {X : StackInGroupoids.{u}} {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u}) {i : I}
    (qᵢ : (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) qᵢ)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor) :
    ∃ m : coproductFibreIsoPresheaf qᵢ t ⟶ coproductFibreIsoPresheaf qσ t,
      ∀ {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b),
        m.app b (isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t v)
            (fun b => twoFibreProductMapId qᵢ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qᵢ t v w (v ≫ w) rfl) (coproductFibreRepObj r)) =
          isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t v)
            (fun b => twoFibreProductMapId qσ t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ t v w (v ≫ w) rfl)
            (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r)) := by
  let cell : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qᵢ t ≫
      schemeStackMap (Limits.Sigma.ι U i)) ≫ qσ ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qᵢ t ≫ t :=
    (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ η ≪≫ TauCeti.Stack.twoFiberProduct.iso qᵢ t
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} qᵢ t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qσ t :=
    TauCeti.Stack.twoFiberProduct.lift qσ t
      (TauCeti.Stack.twoFiberProduct.fst qᵢ t ≫ schemeStackMap (Limits.Sigma.ι U i))
      (TauCeti.Stack.twoFiberProduct.snd qᵢ t) cell
  have hΦobj : ∀ {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b),
      Nonempty (((Φ.app ⟨b⟩).toFunctor.obj (coproductFibreRepObj r)) ≅
        coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r)) := by
    intro b r
    simp only [coproductFibreSummandRep_def, coproductFibreRepObj_def]
    let c : CategoricalPullback (qᵢ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) b).symm r.1,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm r.2.1, r.2.2⟩
    let h := schemeStackMap_app_obj_point (Limits.Sigma.ι U i) (b := b) r.1
    let q := (qσ.app ⟨b⟩).toFunctor
    refine ⟨CategoricalPullback.mkIso (eqToIso h) (Iso.refl _) ?_⟩
    change q.map (eqToHom h) ≫ eqToHom (congrArg q.obj h).symm ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app c.fst).hom ≫
          c.iso.hom =
      (cell.hom.as.app ⟨b⟩).toNatTrans.app c ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
    erw [eqToHom_map q h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]
    simp [cell, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    rfl
  let classOf {S : Scheme.{u}}
      (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      {b : Scheme.{u}ᵒᵖ} (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (coproductFibreIsoPresheaf a t).obj b :=
    isoClass (fun {_b _b'} w => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w)
      (fun b => twoFibreProductMapId a t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl) c
  let app (b : Scheme.{u}ᵒᵖ) (x : (coproductFibreIsoPresheaf qᵢ t).obj b) :=
    classOf qσ ((Φ.app ⟨b⟩).toFunctor.obj (coproductFibreObjOfIsoClass qᵢ t x))
  have app_class {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (qᵢ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      app b (classOf qᵢ c) = classOf qσ ((Φ.app ⟨b⟩).toFunctor.obj c) := by
    obtain ⟨e⟩ := (isoClass_eq_iff _ _ _).1
      (isoClass_coproductFibreObjOfIsoClass qᵢ t (classOf qᵢ c))
    exact (isoClass_eq_iff _ _ _).2 ⟨(Φ.app ⟨b⟩).toFunctor.mapIso e⟩
  refine ⟨⟨fun b => TypeCat.ofHom (app b), ?_⟩, ?_⟩
  · intro b b' w
    apply ConcreteCategory.hom_ext
    intro x
    let c := coproductFibreObjOfIsoClass qᵢ t x
    have hx : classOf qᵢ c = x := isoClass_coproductFibreObjOfIsoClass qᵢ t x
    have hi : (coproductFibreIsoPresheaf qᵢ t).map w (classOf qᵢ c) =
        classOf qᵢ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qᵢ t w).obj c) :=
      map_isoClass _ _ _ w _
    have hs : (coproductFibreIsoPresheaf qσ t).map w
        (classOf qσ ((Φ.app ⟨b⟩).toFunctor.obj c)) = classOf qσ
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ t w).obj
            ((Φ.app ⟨b⟩).toFunctor.obj c)) :=
      map_isoClass _ _ _ w _
    change app b' ((coproductFibreIsoPresheaf qᵢ t).map w x) =
      (coproductFibreIsoPresheaf qσ t).map w (app b x)
    rw [← hx]
    simp only [hi, app_class, hs]
    exact (isoClass_eq_iff _ _ _).2 ⟨(Cat.Hom.toNatIso (Φ.naturality w.toLoc)).app c⟩
  · intro b r
    change app b (classOf qᵢ (coproductFibreRepObj r)) =
      classOf qσ (coproductFibreRepObj (coproductFibreSummandRep U qᵢ qσ η t r))
    rw [app_class]
    exact (isoClass_eq_iff _ _ _).2 (hΦobj r)

end HodgeAtoms.Stack
