module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_repr_etale_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_target_data_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Two maps into a 2-fibre product with compatible projection isomorphisms are
uniquely isomorphic. -/
private theorem twoFibreProduct_iso_unique_aux
    {F' G' H' K : SchPseudofunctor.{u}} (f' : F' ⟶ G') (g' : H' ⟶ G')
    (L L' : K ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f' g')
    (μA : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g' ≅
      L' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g')
    (μB : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g' ≅
      L' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g')
    (hμ : μA.hom ▷ f' ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
        L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
          (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
        L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
          (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv ≫ μB.hom ▷ g') :
    ∃! ν : L ≅ L',
      ν.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g' = μA.hom ∧
      ν.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g' = μB.hom := by
  obtain ⟨ν_hom, ⟨hνA, hνB⟩, hν_uniq⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f' g' K).2 L L' μA.hom μB.hom hμ
  have hμ_inv :
      μA.inv ▷ f' ≫ (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
          L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
            (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv =
        (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
          L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
            (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv ≫ μB.inv ▷ g' := by
    have h1 : (μA.hom ▷ f') ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
        L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
          (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) ≫
        (μB.inv ▷ g') =
        ((α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
          L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
          (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) := by
      calc (μA.hom ▷ f') ≫ ((α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
            L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
              (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) ≫
            (μB.inv ▷ g')
          = ((μA.hom ▷ f') ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
              L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
                (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) ≫
              (μB.inv ▷ g') := by simp only [Category.assoc]
        _ = ((α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
              L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
                (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv ≫
                  μB.hom ▷ g') ≫ (μB.inv ▷ g') := by rw [hμ]
        _ = (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
              L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
                (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv ≫
                  (μB.hom ≫ μB.inv) ▷ g' := by
              simp only [Category.assoc, comp_whiskerRight]
        _ = _ := by simp only [Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    calc μA.inv ▷ f' ≫ (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
          L ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
            (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv
        = μA.inv ▷ f' ≫ (μA.hom ▷ f') ≫
            ((α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
              L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
                (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) ≫
              (μB.inv ▷ g') := by rw [h1]
      _ = (μA.inv ≫ μA.hom) ▷ f' ≫
            ((α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g') f').hom ≫
              L' ◁ (twoFibreProductComm.{u, u + 1} f' g').hom ≫
                (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g') g').inv) ≫
              (μB.inv ▷ g') := by simp only [← Category.assoc, comp_whiskerRight]
      _ = _ := by simp only [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.assoc]
  obtain ⟨ν_inv, ⟨hνiA, hνiB⟩, _⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f' g' K).2 L' L μA.inv μB.inv hμ_inv
  have h_hom_inv : ν_hom ≫ ν_inv = 𝟙 L := by
    have hid : ∃! τ : L ⟶ L,
        τ ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g' = 𝟙 _ ∧
          τ ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g' = 𝟙 _ :=
      (twoFibreProduct_universal.{u, u + 1} f' g' K).2 L L
        (𝟙 (L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g'))
        (𝟙 (L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g')) (by
          rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
    exact hid.unique
      ⟨by rw [comp_whiskerRight, hνA, hνiA, Iso.hom_inv_id],
       by rw [comp_whiskerRight, hνB, hνiB, Iso.hom_inv_id]⟩
      ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
  have h_inv_hom : ν_inv ≫ ν_hom = 𝟙 L' := by
    have hid : ∃! τ : L' ⟶ L',
        τ ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g' = 𝟙 _ ∧
          τ ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g' = 𝟙 _ :=
      (twoFibreProduct_universal.{u, u + 1} f' g' K).2 L' L'
        (𝟙 (L' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' g'))
        (𝟙 (L' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' g')) (by
          rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
    exact hid.unique
      ⟨by rw [comp_whiskerRight, hνiA, hνA, Iso.inv_hom_id],
       by rw [comp_whiskerRight, hνiB, hνB, Iso.inv_hom_id]⟩
      ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
  refine ⟨⟨ν_hom, ν_inv, h_hom_inv, h_inv_hom⟩, ⟨hνA, hνB⟩, ?_⟩
  intro ν' hν'
  exact Iso.ext (hν_uniq ν'.hom hν')

/-- Base change of a representable étale map along an arbitrary map is representable
étale: the second projection of the 2-fibre product. -/
private theorem snd_reprEtale_aux {A B B' : SchPseudofunctor.{u}} (φ : A ⟶ B) (ψ : B' ⟶ B)
    (hA : IsGroupoidValued A) (hB' : IsGroupoidValued B')
    (hφ : IsRepresentableWith (HoldsViaSome @Etale) φ) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ ψ) := by
  refine ⟨fun T => ⟨fun {x y} k =>
      (CategoryTheory.Limits.CategoricalPullback.isIso_iff _ _ k).mpr
        ⟨(hA T).all_isIso _, (hB' T).all_isIso _⟩⟩,
    hB', ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hφ.2.2 T (Pseudofunctor.StrongTrans.vcomp t ψ)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep φ ψ t R
  refine ⟨R', ?_⟩
  show (fun s : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj T =>
    HoldsViaSome @Etale s.2) ⟨R'.space, R'.toBase⟩
  rw [hR']
  exact hR

set_option backward.isDefEq.respectTransparency false in
/-- The `i`-th projection from an indexed power of a pseudofunctor. -/
private def catPowerProjAux {H : SchPseudofunctor.{u}} (I : Type) (i : I) :
    H.comp (catPower I) ⟶ H where
  app b := Functor.toCatHom
    { obj := fun x => x i
      map := fun f => f i
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro a b k l e
    obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
    obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    rfl
  naturality_id a := by
    ext x
    change 𝟙 _ ≫ (H.mapId a).hom.toNatTrans.app (x i) =
      (((H.comp (catPower I)).mapId a).hom.toNatTrans.app x) i ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    simp only [PrelaxFunctor.comp, catPower]
    change (H.mapId a).hom.toNatTrans.app (x i) =
      (H.mapId a).hom.toNatTrans.app (x i) ≫ 𝟙 _
    simp
  naturality_comp {a b c} k l := by
    ext x
    change 𝟙 _ ≫ (H.mapComp k l).hom.toNatTrans.app (x i) =
      (((H.comp (catPower I)).mapComp k l).hom.toNatTrans.app x) i ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (H.map l).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, Functor.map_id]
    rw [Pseudofunctor.comp_mapComp]
    simp only [Functor.map_id, Category.comp_id, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom,
      Cat.Hom₂.comp_app]
    have h1 : (((catPower I).map₂ (H.mapComp k l).hom).toNatTrans.app x ≫
        ((catPower I).mapComp (H.map k) (H.map l)).hom.toNatTrans.app x) i =
      (H.mapComp k l).hom.toNatTrans.app (x i) ≫ 𝟙 _ := rfl
    rw [h1, Category.comp_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The map into an indexed power induced by a family of maps. -/
private def catPowerLiftAux {K H : SchPseudofunctor.{u}} (I : Type)
    (π : ∀ _i : I, K ⟶ H) : K ⟶ H.comp (catPower I) where
  app := fun b => (Functor.pi' (fun i => ((π i).app b).toFunctor)).toCatHom
  naturality := fun {a₀ b₀} u =>
    Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        { hom := fun i => ((π i).naturality u).hom.toNatTrans.app x
          inv := fun i => ((π i).naturality u).inv.toNatTrans.app x
          hom_inv_id := funext fun i =>
            Cat.Hom.hom_inv_id_toNatTrans_app ((π i).naturality u) x
          inv_hom_id := funext fun i => Cat.Hom.inv_hom_id_toNatTrans_app ((π i).naturality u) x })
      (fun {x y} φ => funext fun i =>
        ((π i).naturality u).hom.toNatTrans.naturality φ))
  naturality_naturality := fun {a₀ b₀ u v} η => by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    ext x
    funext i
    let q := ((π i).naturality u).hom.toNatTrans.app x
    change ((π i).app b₀).toFunctor.map (𝟙 _) ≫ q = q ≫ 𝟙 _
    simp
  naturality_id := fun b₀ => by
    ext x
    funext i
    let p₁ := ((π i).naturality (𝟙 b₀)).hom.toNatTrans.app x
    let q := (H.mapId b₀).hom.toNatTrans.app (((π i).app b₀).toFunctor.obj x)
    let r := (K.mapId b₀).hom.toNatTrans.app x
    change p₁ ≫ (q ≫ 𝟙 _) = ((π i).app b₀).toFunctor.map r ≫ 𝟙 _ ≫ 𝟙 _
    have h := congrArg (fun k => k.toNatTrans.app x) ((π i).naturality_id b₀)
    change p₁ ≫ q = ((π i).app b₀).toFunctor.map r ≫ 𝟙 _ ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  naturality_comp := fun {a₀ b₀ c₀} u v => by
    ext x
    funext i
    let p₁ := ((π i).naturality (u ≫ v)).hom.toNatTrans.app x
    let q := (H.mapComp u v).hom.toNatTrans.app (((π i).app a₀).toFunctor.obj x)
    let r := (K.mapComp u v).hom.toNatTrans.app x
    let s := ((π i).naturality v).hom.toNatTrans.app ((K.map u).toFunctor.obj x)
    let d := (H.map v).toFunctor.map (((π i).naturality u).hom.toNatTrans.app x)
    change p₁ ≫ (q ≫ 𝟙 _) = ((π i).app c₀).toFunctor.map r ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _
    have h := congrArg (fun k => k.toNatTrans.app x) ((π i).naturality_comp u v)
    change p₁ ≫ q = ((π i).app c₀).toFunctor.map r ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism into an indexed power from isomorphisms at every projection. -/
private def catPowerIsoMkAux {K H : SchPseudofunctor.{u}} (I : Type)
    {a b : K ⟶ H.comp (catPower I)}
    (μ : ∀ i : I, a ≫ catPowerProjAux I i ≅ b ≫ catPowerProjAux I i) : a ≅ b :=
  Pseudofunctor.StrongTrans.isoMk
    (fun W => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        { hom := fun i => ((μ i).hom.as.app W).toNatTrans.app x
          inv := fun i => ((μ i).inv.as.app W).toNatTrans.app x
          hom_inv_id := funext fun i =>
            congrArg (fun m => (m.as.app W).toNatTrans.app x) (μ i).hom_inv_id
          inv_hom_id := funext fun i =>
            congrArg (fun m => (m.as.app W).toNatTrans.app x) (μ i).inv_hom_id })
      (fun {x y} φ => funext fun i =>
        ((μ i).hom.as.app W).toNatTrans.naturality φ)))
    (by
      intro W V r
      ext x
      funext i
      have hc2 := congrArg (fun m => m.toNatTrans.app x) ((μ i).hom.as.naturality r)
      convert hc2 using 2
      · simp only [catPowerProjAux, Iso.refl_hom, Category.id_comp, Category.comp_id,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom]
        rfl
      · simp only [catPowerProjAux, Iso.refl_hom, Category.id_comp, Category.comp_id,
          Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        rfl
      · simp [catPowerProjAux, Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.comp_id]
        have hr : ((fun i => ((μ i).hom.as.app V).toNatTrans.app ((K.map r).toFunctor.obj x)) ≫
            (b.naturality r).hom.toNatTrans.app x) i =
          ((μ i).hom.as.app V).toNatTrans.app ((K.map r).toFunctor.obj x) ≫
            (b.naturality r).hom.toNatTrans.app x i := rfl
        rw [hr]
      · simp [catPowerProjAux, Pseudofunctor.StrongTrans.comp_naturality_hom_app, Category.comp_id] <;>
          first | rfl | simp [Category.id_comp, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
/-- A projection of the induced map into an indexed power is the given component map. -/
private def catPowerLiftProjAux {K H : SchPseudofunctor.{u}} (I : Type)
    (π : ∀ _i : I, K ⟶ H) (i : I) :
    catPowerLiftAux I π ≫ catPowerProjAux I i ≅ π i :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro W V r
    ext x
    simp [catPowerLiftAux, catPowerProjAux])

set_option backward.isDefEq.respectTransparency false in
/-- A projection of the indexed power of a map is the map at that projection. -/
private def catPowerPowerHomProjAux {H G : SchPseudofunctor.{u}} (I : Type)
    (t : H ⟶ G) (i : I) :
    relativeCechPowerHom I t ≫ catPowerProjAux I i ≅ catPowerProjAux I i ≫ t :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro W V r
    ext x
    simp [relativeCechPowerHom, catPowerProjAux] <;>
      first
        | exact Category.id_comp _
        | exact Category.id_comp ((t.naturality r).hom.toNatTrans.app (x i))
        | rfl
        | simp)

set_option backward.isDefEq.respectTransparency false in
/-- A projection of the constant diagonal into an indexed power is the identity. -/
private def catPowerDiagProjAux {G : SchPseudofunctor.{u}} (I : Type) (i : I) :
    relativeCechPowerDiagonal I G ≫ catPowerProjAux I i ≅ 𝟙 G :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro W V r
    ext x
    simp [relativeCechPowerDiagonal, catPowerProjAux])

set_option backward.isDefEq.respectTransparency false in
/-- The source Čech level admits an étale map to the product with the target Čech level. -/
@[blueprint "relative_dm_cotangent_presentation_cech_source_map_exists"]
theorem relativeDmCotangentPresentation_cechSourceMap_exists
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    ∃ r : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (twoFibreProductStack f π).toSchPseudofunctor,
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅
        HodgeAtoms.Stack.ofPresheafHom (d.app n).hom) := by
  intro idX idS hIdX hIdS cellF d π
  obtain ⟨r0, ex0, es0, _hcompat, hr0et, _hr0surj⟩ := A.etaleCover
  obtain ⟨r, er1, er2, hcell⟩ := ((twoFibreProduct_universal.{u, u + 1} f π
    (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor)).1
    (relativeCechSourceAugmentation hX idX hIdX A.source n)
    (HodgeAtoms.Stack.ofPresheafHom (d.app n).hom)
    (relativeCechSquareSourceAugmentationCell hS hX idS idX hIdS hIdX f f
      cellF A.base A.source A.chartMap A.chartComm n).symm
  refine ⟨r, ?_, ⟨er2⟩⟩
  exact relativeDmCotangentPresentation_cechSourceMap_reprEtale hX hS A n r er1 er2 hcell

end HodgeAtoms.Stack
