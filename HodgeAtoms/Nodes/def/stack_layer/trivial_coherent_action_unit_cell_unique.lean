module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.trivial_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)

/-- The unit of the slice pseudofunctor gives the unique modification comparing the
projection to the action map of the trivial coherent action. -/
@[blueprint "trivial_coherent_action_unit_cell_unique"]
theorem trivialCoherentActionUnitCellUnique :
    ∃! c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := (OnBase F).X.toSchPseudofunctor))
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
    (coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left,
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F.val
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) := by
  haveI hEquiv : (sliceExtensionTotalComparison F.val).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence F.val
  have hιFaith : ∀ V : Scheme.{u},
      (CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).Faithful := by
    intro V
    refine ⟨fun {X Y f g} h => ?_⟩
    obtain ⟨hbase, hf⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h
    simp only [CoGrothendieck.ι_map_fiber] at hf
    haveI : IsIso (((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).inv.toNatTrans.app Y) :=
      inferInstance
    have hcomp := congrArg
      (· ≫ ((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app Y) hf
    simpa using hcomp
  have hFaith : ∀ V : Scheme.{u},
      ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V) ⋙
        sliceExtensionTotalComparison F.val).Faithful := by
    intro V
    refine ⟨fun {X Y f g} h => (hιFaith V).map_injective ?_⟩
    exact (sliceExtensionTotalComparison F.val).map_injective h
  have hObj : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F.val
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
      total.obj (inc.obj
        ((((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
          ⟨op V⟩).toFunctor.obj z)))
        = (CoGrothendieck.ι F.val y.base).obj
            (((F.val.map (𝟙 ⟨op y.base⟩)).toFunctor).obj y.fiber) :=
    fun V z => coherentActionMorphism_trivial_obj G F V z
  have hUniqStep : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩)
      (w w' : (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z) ⟶
        ((((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
          ⟨op V⟩).toFunctor.obj z))),
      let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F.val
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map w))
        ((CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) →
      HEq (total.map (inc.map w'))
        ((CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) →
      w = w' := by
    intro V z w w' _ _ _ hw hw'
    have heq : (sliceExtensionTotalComparison F.val).map
        ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).map w) =
      (sliceExtensionTotalComparison F.val).map
        ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).map w') :=
      eq_of_heq (hw.trans hw'.symm)
    exact (hFaith V).map_injective heq
  have hHEq1 : ∀ {X Y Z : F.val.CoGrothendieck} (e : X = Y) (φ : Z ⟶ X),
      HEq (φ ≫ eqToHom e) φ := by
    intro X Y Z e φ
    subst e
    exact heq_of_eq (Category.comp_id φ)
  have hw : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      ∃ i : ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z ≅
          ((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
            ⟨op V⟩).toFunctor.obj z,
        let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
        let total := sliceExtensionTotalComparison F.val
        let y := total.obj (inc.obj
          (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
        total.map (inc.map i.hom) =
          ((CoGrothendieck.ι F.val y.base).map
            ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) ≫
            eqToHom (hObj V z).symm := by
    intro V z
    have hself : ∀ (W : Scheme.{u}) (h : W = W), eqToHom h = 𝟙 W := by
      intro W h
      cases h
      rfl
    let projz := ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
      ⟨op V⟩).toFunctor.obj z
    let actz := ((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
      ⟨op V⟩).toFunctor.obj z
    let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
    let total := sliceExtensionTotalComparison F.val
    let y := total.obj (inc.obj projz)
    let φtot : y ⟶ (CoGrothendieck.ι F.val y.base).obj
        (((F.val.map (𝟙 ⟨op y.base⟩)).toFunctor).obj y.fiber) :=
      (CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)
    have hObj' : total.obj (inc.obj actz) =
        (CoGrothendieck.ι F.val y.base).obj
          (((F.val.map (𝟙 ⟨op y.base⟩)).toFunctor).obj y.fiber) :=
      hObj V z
    haveI : IsIso ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber) :=
      (NatTrans.isIso_iff_isIso_app _).mp inferInstance _
    let φ' : y ⟶ total.obj (inc.obj actz) := φtot ≫ eqToHom hObj'.symm
    let m : inc.obj projz ≅ inc.obj actz := total.preimageIso (asIso φ')
    have hmhom : total.map m.hom = φ' := by
      show total.map (total.preimageIso (asIso φ')).hom = φ'
      simp
    have hminv : total.map m.inv = inv φ' := by
      show total.map (total.preimageIso (asIso φ')).inv = inv φ'
      simp
    have hφ'base : φ'.base.left =
        eqToHom (congrArg (fun A : F.val.CoGrothendieck => A.base.left) hObj'.symm) := by
      have e1 : φ'.base =
          eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hObj'.symm) := by
        show (((CoGrothendieck.ι F.val y.base).map
          ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) ≫
          eqToHom hObj'.symm).base = _
        rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.ι_map_base,
          coGrothendieck_eqToHom_base]
        exact Category.id_comp
          (eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hObj'.symm))
      rw [e1, Over.eqToHom_left]
    have hmbase : m.hom.base = 𝟙 V := by
      have hnat : (total.map m.hom).base.left ≫ eqToHom actz.2 =
          eqToHom projz.2 ≫ m.hom.base :=
        (sliceExtensionTotalComparisonProjection F.val).hom.naturality m.hom
      rw [hmhom, hφ'base] at hnat
      have h2 := congrArg (fun t => eqToHom projz.2.symm ≫ t) hnat
      simp only [← Category.assoc, eqToHom_trans, hself, Category.id_comp] at h2
      rw [← h2]
    have hminvbase : m.inv.base = 𝟙 V := by
      have h := congrArg Pseudofunctor.CoGrothendieck.Hom.base m.hom_inv_id
      simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hmbase,
        Category.id_comp] at h
      exact h
    have hHEqPP : ∀ {X Y Z : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩} (e : X = Y)
        (φ : Z ⟶ X), HEq (φ ≫ eqToHom e) φ := by
      intro X Y Z e φ
      subst e
      exact heq_of_eq (Category.comp_id φ)
    let wh : projz ⟶ actz :=
      m.hom.fiber ≫ eqToHom (by rw [hmbase]; rfl) ≫
        (((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app actz)
    let wi : actz ⟶ projz :=
      m.inv.fiber ≫ eqToHom (by rw [hminvbase]; rfl) ≫
        (((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app projz)
    have hιwh : inc.map wh = m.hom := by
      show inc.map (m.hom.fiber ≫ eqToHom (by rw [hmbase]; rfl) ≫
        (((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app actz)) = m.hom
      ext
      · rw [CoGrothendieck.ι_map_base]
        exact hmbase.symm
      · rw [CoGrothendieck.ι_map_fiber]
        simp only [Category.assoc, Cat.Hom.id_toFunctor, Functor.id_obj, ← Cat.Hom₂.comp_app,
          Iso.hom_inv_id, Cat.Hom₂.id_app, Category.comp_id]
    have hιwi : inc.map wi = m.inv := by
      show inc.map (m.inv.fiber ≫ eqToHom (by rw [hminvbase]; rfl) ≫
        (((OnBase F).X.toSchPseudofunctor.mapId ⟨op V⟩).hom.toNatTrans.app projz)) = m.inv
      ext
      · rw [CoGrothendieck.ι_map_base]
        exact hminvbase.symm
      · rw [CoGrothendieck.ι_map_fiber]
        simp only [Category.assoc, Cat.Hom.id_toFunctor, Functor.id_obj, ← Cat.Hom₂.comp_app,
          Iso.hom_inv_id, Cat.Hom₂.id_app, Category.comp_id]
    refine ⟨⟨wh, wi, ?_, ?_⟩, ?_⟩
    · apply (hFaith V).map_injective
      show total.map (inc.map (wh ≫ wi)) = total.map (inc.map (𝟙 projz))
      simp [hιwh, hιwi, hmhom, hminv]
    · apply (hFaith V).map_injective
      show total.map (inc.map (wi ≫ wh)) = total.map (inc.map (𝟙 actz))
      simp [hιwh, hιwi, hmhom, hminv]
    · show total.map (inc.map wh) = φtot ≫ eqToHom hObj'.symm
      rw [hιwh]
      exact hmhom
  choose w hwEq using hw
  have hvert : ∀ (V : Scheme.{u}) {x y : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩} (φ : x ⟶ y),
      (sliceExtensionTotalComparison F.val).map
        ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).map φ) = φ.1 := by
    intro V x y φ
    show (sliceExtensionTotalComparison F.val).map
        (⟨𝟙 V, φ ≫
          (((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension F.val).mapId
            ⟨op V⟩).inv.toNatTrans.app y)⟩ :
          (⟨V, x⟩ : Pseudofunctor.CoGrothendieck
            (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension F.val)) ⟶ ⟨V, y⟩) = _
    exact sliceExtensionTotalComparison_map_vertical F.val _
  have hw1 : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let y := (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
        ⟨op V⟩).toFunctor.obj z).1
      (w V z).hom.1 =
        (CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber) ≫
          eqToHom (coherentActionMorphism_trivial_obj G F V z).symm :=
    fun V z => (hvert V (w V z).hom).symm.trans (hwEq V z)
  have hspec : ∀ (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F.val
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map (w V z).hom))
        ((CoGrothendieck.ι F.val y.base).map
          ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) := by
    intro V z
    dsimp only
    have h := hwEq V z
    dsimp only at h
    rw [h]
    exact hHEq1 _ _
  have hNatZ : ∀ (V : Scheme.{u})
      {z z' : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩}
      (u : z ⟶ z'),
      ((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.map u ≫
        (w V z').hom =
      (w V z).hom ≫
        ((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
          ⟨op V⟩).toFunctor.map u := by
    intro V z z' u
    apply (hFaith V).map_injective
    show (sliceExtensionTotalComparison F.val).map
        ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).map
          (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.map u ≫
            (w V z').hom)) =
      (sliceExtensionTotalComparison F.val).map
        ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).map
          ((w V z).hom ≫
            ((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
              ⟨op V⟩).toFunctor.map u))
    simp only [Functor.map_comp]
    have hz := hwEq V z
    have hz' := hwEq V z'
    dsimp only at hz hz'
    rw [hz, hz', hvert V, hvert V]
    have hEqSymm : ∀ {X Y : F.val.CoGrothendieck} (e : X = Y),
        eqToHom e ≫ eqToHom e.symm = 𝟙 X := by
      intro X Y e
      cases e
      simp
    have hC := coherentActionMorphism_trivial_map G F V u
    calc (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
            ⟨op V⟩).toFunctor.map u).1 ≫
          ((CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z'))).base).map
          ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z'))).base⟩).inv.toNatTrans.app
            ((sliceExtensionTotalComparison F.val).obj
              ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
                (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                  ⟨op V⟩).toFunctor.obj z'))).fiber) ≫ eqToHom (hObj V z').symm)
        = ((((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
            ⟨op V⟩).toFunctor.map u).1 ≫
          (CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z'))).base).map
          ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z'))).base⟩).inv.toNatTrans.app
            ((sliceExtensionTotalComparison F.val).obj
              ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
                (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                  ⟨op V⟩).toFunctor.obj z'))).fiber)) ≫ eqToHom (hObj V z').symm :=
        (Category.assoc _ _ _).symm
      _ = ((CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z))).base).map
          ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z))).base⟩).inv.toNatTrans.app
            ((sliceExtensionTotalComparison F.val).obj
              ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
                (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                  ⟨op V⟩).toFunctor.obj z))).fiber) ≫
          (eqToHom (hObj V z).symm ≫
            (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
              ⟨op V⟩).toFunctor.map u).1 ≫ eqToHom (hObj V z'))) ≫
          eqToHom (hObj V z').symm := by
        rw [hC]
      _ = ((CoGrothendieck.ι F.val ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z))).base).map
          ((F.val.mapId ⟨op ((sliceExtensionTotalComparison F.val).obj
            ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
              (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                ⟨op V⟩).toFunctor.obj z))).base⟩).inv.toNatTrans.app
            ((sliceExtensionTotalComparison F.val).obj
              ((CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V).obj
                (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app
                  ⟨op V⟩).toFunctor.obj z))).fiber) ≫ eqToHom (hObj V z).symm) ≫
          (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
            ⟨op V⟩).toFunctor.map u).1 := by
        simp only [Category.assoc, eqToHom_trans, hEqSymm, Category.comp_id, Category.id_comp]
  have hNatV : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
      (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj a),
      (w b.as.unop
        (((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.map f).toFunctor.obj
          z)).hom ≫
        (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.naturality
          f).hom).toNatTrans.app z =
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).naturality f).hom).toNatTrans.app
          z ≫
        (((OnBase F).X.toSchPseudofunctor.map f).toFunctor.map (w a.as.unop z).hom) := by
    intro a b f z
    exact coherentActionMorphism_trivial_naturality G F w hw1 f z
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun z => w a.as.unop z)
      (fun {z z'} u => hNatZ a.as.unop u))) ?_, ?_, ?_⟩
  · intro a b f
    apply Cat.Hom₂.ext
    ext z
    show (w b.as.unop
        (((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.map f).toFunctor.obj
          z)).hom ≫
        (((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.naturality
          f).hom).toNatTrans.app z =
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).naturality f).hom).toNatTrans.app
          z ≫
        (((OnBase F).X.toSchPseudofunctor.map f).toFunctor.map (w a.as.unop z).hom)
    exact hNatV f z
  · intro V z
    simp (config := {zeta := false}) only [Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]
    exact hspec V z
  · intro c' hc'
    apply Iso.ext
    ext a z
    have hcomp : ((c'.hom.as.app a).toNatTrans.app z) = (w a.as.unop z).hom :=
      hUniqStep a.as.unop z _ _ (hc' a.as.unop z) (hspec a.as.unop z)
    rw [hcomp]
    simp only [Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app]

end HodgeAtoms.Stack
