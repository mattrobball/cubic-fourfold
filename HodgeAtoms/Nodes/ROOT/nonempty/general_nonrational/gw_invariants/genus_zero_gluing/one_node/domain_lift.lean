module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.atlas_point_bridge
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

section One
variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel) {S : Scheme.{0}}
local notation "baseOf(" d ")" => ((ap(T.theory.b,S)).obj d).down.as

theorem PrestableTheory.CurveModel.domainValue_lift
    {x x' : ob(M(Y,n,β).X,S)} {d : ob(T.B,S)}
    (b : (ap(T.p,S)).obj x ⟶ d) (b' : (ap(T.p,S)).obj x' ⟶ d) :
    m.domainValue x b = m.domainValue x' b' ↔
      ∃ f : x ⟶ x', (ap(T.p,S)).map f ≫ b' = b := by
  have famComp {r s t : T.B.toSchPseudofunctor.obj ⟨op S⟩} (p : r ⟶ s) (q : s ⟶ t) :
      (m.familyMap (p ≫ q)).hom = (m.familyMap p).hom ≫ (m.familyMap q).hom := by
    simp [CurveStackModel.familyMap, familyHom_comp]
  have famId {r : T.B.toSchPseudofunctor.obj ⟨op S⟩} : (m.familyMap (𝟙 r)).hom = 𝟙 _ := by
    simp [CurveStackModel.familyMap, familyHom_id]
  have famIso {r s : T.B.toSchPseudofunctor.obj ⟨op S⟩} (p : r ⟶ s) [IsIso p] :
      IsIso (m.familyMap p).hom :=
    ⟨⟨(m.familyMap (inv p)).hom, by rw [← famComp, IsIso.hom_inv_id, famId],
      by rw [← famComp, IsIso.inv_hom_id, famId]⟩⟩
  have eqToHom_self : ∀ {X : Scheme.{0}} (e : X = X), eqToHom e = 𝟙 X := by
    intro X e
    rw [Subsingleton.elim e rfl]
    exact eqToHom_refl X _
  have huB : (b ≫ inv b') ≫ b' = b := by simp [Category.assoc]
  have hinvb : inv b = inv b' ≫ inv (b ≫ inv b') := by
    conv_lhs => rw [← huB]
    exact IsIso.inv_comp ..
  constructor
  · intro hEq
    obtain ⟨L, -, -, natL, injL, mapL⟩ :=
      verticalCurveTransport m (𝟙 T.B) (d := (ap(T.p,S)).obj x) (d' := (ap(T.p,S)).obj x')
        (x := x) (x' := x') (𝟙 _) (𝟙 _)
    have hnat := natL (b ≫ inv b')
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      HodgeAtoms.markedCurveTotalMap_ι] at hnat
    simp only [famId, Category.comp_id] at hnat
    have hnat' : yoneda.map (L (b ≫ inv b')).hom ≫
          (m.total (CoGrothendieck.mk S x')).inv =
        (m.total (CoGrothendieck.mk S x)).inv ≫ (m.familyMap (b ≫ inv b')).hom := hnat
    have hL : yoneda.map (L (b ≫ inv b')).hom =
        (m.total (CoGrothendieck.mk S x)).inv ≫ (m.familyMap (b ≫ inv b')).hom ≫
          (m.total (CoGrothendieck.mk S x')).hom := by
      have h := congrArg (· ≫ (m.total (CoGrothendieck.mk S x')).hom) hnat'
      simpa [Category.assoc] using h
    have hDV : (m.familyMap (inv b)).hom ≫ (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) =
        (m.familyMap (inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) := hEq
    have hDV2 : (m.familyMap (inv (b ≫ inv b'))).hom ≫
          (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) =
        (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) := by
      have hDV' : (m.familyMap (inv b')).hom ≫ ((m.familyMap (inv (b ≫ inv b'))).hom ≫
            (m.total (CoGrothendieck.mk S x)).hom ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom)) =
          (m.familyMap (inv b')).hom ≫ ((m.total (CoGrothendieck.mk S x')).hom ≫
            yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
              pullback.fst Y.structureMap
                ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom)) := by
        simpa only [← Category.assoc, ← famComp, ← hinvb] using hDV
      haveI := famIso (inv b')
      exact (cancel_epi (m.familyMap (inv b')).hom).mp hDV'
    have hDV3 : (m.familyMap (b ≫ inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) =
        (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) := by
      have h := congrArg ((m.familyMap (b ≫ inv b')).hom ≫ ·) hDV2
      simpa only [← Category.assoc, ← famComp, IsIso.hom_inv_id, famId, Category.comp_id,
        Category.id_comp] using h.symm
    have hf : (L (b ≫ inv b')).hom ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom =
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hL]
      have h := congrArg (fun g => (m.total (CoGrothendieck.mk S x)).inv ≫ g) hDV3
      simpa only [← Category.assoc, Functor.map_comp, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp] using h
    have hg : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x =
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x' := by
      have e1 : (stableMapDMRealization Y n β).str x =
          T.base.str ((ap(T.p,S)).obj x) := by
        have h := StackOver.Hom.str_app T.theory.pOver S x
        rw [T.theory.hpOver] at h
        exact h.symm
      have e2 : T.base.str ((ap(T.p,S)).obj x) = T.base.str d :=
        StacksBridge.str_eq_of_hom T.base b
      have e3 : T.base.str ((ap(T.p,S)).obj x') = T.base.str d :=
        StacksBridge.str_eq_of_hom T.base b'
      have e4 : (stableMapDMRealization Y n β).str x' =
          T.base.str ((ap(T.p,S)).obj x') := by
        have h := StackOver.Hom.str_app T.theory.pOver S x'
        rw [T.theory.hpOver] at h
        exact h.symm
      show (stableMapDMRealization Y n β).str x = (stableMapDMRealization Y n β).str x'
      rw [e1, e2, ← e3, ← e4]
    haveI := degreeStableMapProperty_isClosed Y n β
    have key : ∀ a : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
          ((degreeStableMapProperty Y n β).fullsubcategory)).Fiber S,
        eqToHom a.2.symm ≫ a.1.base.hom = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g a := by
      intro a
      obtain ⟨⟨B, f⟩, hA⟩ := a
      cases hA
      show eqToHom rfl ≫ B.hom = B.hom
      simp
    have keyx : eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)).symm ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom =
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x := key x
    have keyx' : eqToHom (stableMapFamily_base (CoGrothendieck.mk S x')).symm ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom =
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x' := key x'
    have hw : eqToHom ((stableMapFamily_base (CoGrothendieck.mk S x)).trans
          (stableMapFamily_base (CoGrothendieck.mk S x')).symm) ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom =
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
      calc eqToHom ((stableMapFamily_base (CoGrothendieck.mk S x)).trans
              (stableMapFamily_base (CoGrothendieck.mk S x')).symm) ≫
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom
          = eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)) ≫
              HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x' := by
            rw [← keyx']
            simp only [← Category.assoc, eqToHom_trans]
        _ = eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)) ≫
              HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x := by rw [hg]
        _ = ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
            rw [← keyx]
            simp only [← Category.assoc, eqToHom_trans, eqToHom_self, Category.id_comp]
    let t := Over.homMk (eqToHom ((stableMapFamily_base (CoGrothendieck.mk S x)).trans
      (stableMapFamily_base (CoGrothendieck.mk S x')).symm)) hw
    have htleft : t.left = eqToHom ((stableMapFamily_base (CoGrothendieck.mk S x)).trans
        (stableMapFamily_base (CoGrothendieck.mk S x')).symm) := rfl
    haveI : IsIso t.left := by rw [htleft]; infer_instance
    have hfamBase : (m.familyMap (b ≫ inv b')).hom ≫
          (m.family ((ap(T.p,S)).obj x')).space.hom.hom =
        (m.family ((ap(T.p,S)).obj x)).space.hom.hom := by
      have hw' := congrArg (fun g => g.hom)
        (Over.w (MarkedCurveSections.familyHom ((m.b.app ⟨op S⟩).toFunctor.map (b ≫ inv b'))))
      exact hw'
    have hbase' : (L (b ≫ inv b')).hom ≫ stableMapCurveBase (CoGrothendieck.mk S x') =
        stableMapCurveBase (CoGrothendieck.mk S x) := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hL]
      have h := congrArg (fun g => (m.total (CoGrothendieck.mk S x)).inv ≫
        (m.familyMap (b ≫ inv b')).hom ≫ g) (m.total_base (CoGrothendieck.mk S x'))
      rw [hfamBase, ← m.total_base (CoGrothendieck.mk S x)] at h
      simpa only [← Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] using h
    have hbaseEq : (L (b ≫ inv b')).hom ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.toBase =
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.curve.toBase ≫
          t.left := by
      have h1 : ((L (b ≫ inv b')).hom ≫
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.toBase) ≫
            eqToHom (stableMapFamily_base (CoGrothendieck.mk S x')) =
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.curve.toBase ≫
            eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)) := by
        rw [Category.assoc]
        exact hbase'
      have h2 := congrArg (· ≫ eqToHom (stableMapFamily_base (CoGrothendieck.mk S x')).symm) h1
      simpa only [Category.assoc, eqToHom_trans, eqToHom_self, Category.comp_id, htleft] using h2
    have hb : IsPullback (L (b ≫ inv b')).hom
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.curve.toBase
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.toBase
        t.left := by
      refine (IsPullback.id_horiz
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.toBase).of_iso
        (asIso (L (b ≫ inv b')).hom).symm (Iso.refl _)
        (asIso t.left).symm (Iso.refl _) ?_ ?_ ?_ ?_
      · rw [Category.id_comp, Iso.refl_hom, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id]
      · simp only [Iso.symm_hom, asIso_hom, asIso_inv]
        apply (cancel_epi (L (b ≫ inv b')).hom).mp
        rw [← Category.assoc, hbaseEq, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
          ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
      · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id]
    have hm' : ∀ i, (stableMapCurveMark i (CoGrothendieck.mk S x)).1 ≫ (L (b ≫ inv b')).hom =
        (stableMapCurveMark i (CoGrothendieck.mk S x')).1 := by
      intro i
      apply yoneda.map_injective
      rw [Functor.map_comp, hL]
      have hmark : yoneda.map (stableMapCurveMark i (CoGrothendieck.mk S x)).1 ≫
            (m.total (CoGrothendieck.mk S x)).inv =
          ((m.family ((ap(T.p,S)).obj x)).marking i).hom := by
        have h := congrArg (· ≫ (m.total (CoGrothendieck.mk S x)).inv)
          (m.total_mark (CoGrothendieck.mk S x) i)
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
        exact h.symm
      have hfamMark' : ((m.family ((ap(T.p,S)).obj x)).marking i).hom ≫
            (m.familyMap (b ≫ inv b')).hom =
          ((m.family ((ap(T.p,S)).obj x')).marking i).hom :=
        familyHom_marking_hom _ i
      rw [← Category.assoc, ← Category.assoc, hmark, hfamMark',
        m.total_mark (CoGrothendieck.mk S x') i]
    have hm : ∀ i, ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.curve.marking i ≫
          (L (b ≫ inv b')).hom =
        t.left ≫
          ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.marking i := by
      intro i
      have h1 : (eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)).symm ≫
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.curve.marking i) ≫
            (L (b ≫ inv b')).hom =
          eqToHom (stableMapFamily_base (CoGrothendieck.mk S x')).symm ≫
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.curve.marking i :=
        hm' i
      have h2 := congrArg (fun g => eqToHom (stableMapFamily_base (CoGrothendieck.mk S x)) ≫ g) h1
      simpa only [← Category.assoc, eqToHom_trans, eqToHom_self, Category.id_comp, htleft] using h2
    obtain ⟨F, hFbase, hFcurve⟩ := markedMapCurveMap_exists
      (a := (stableMapFamily Y n β).obj (CoGrothendieck.mk S x))
      (b := (stableMapFamily Y n β).obj (CoGrothendieck.mk S x')) t (L (b ≫ inv b')).hom
      hb hm hf
    haveI := (qrrStableMapFamilyFullyFaithful Y n β).1
    obtain ⟨f, hfmap⟩ := exists_stableMapFamily_iota_map_eq_of_base_left_eqToHom Y n β S F
      ⟨(stableMapFamily_base (CoGrothendieck.mk S x)).trans
        (stableMapFamily_base (CoGrothendieck.mk S x')).symm, by rw [hFbase, htleft]⟩
    have hcurvef : (stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f) =
        (L (b ≫ inv b')).hom := by
      have h1 : markedMapCurveMap F =
          (stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f) := by
        rw [← hfmap]; rfl
      rw [hFcurve] at h1; exact h1.symm
    have hmapf := mapL f ((ap(T.p,S)).map f) (by rw [Category.comp_id, Category.id_comp]; rfl)
    have hinj := injL ((ap(T.p,S)).map f) (b ≫ inv b') (hmapf.trans hcurvef)
    have hpf : (ap(T.p,S)).map f = b ≫ inv b' := hinj
    exact ⟨f, by rw [hpf]; exact huB⟩
  · rintro ⟨f, hf⟩
    have hpf : (ap(T.p,S)).map f = b ≫ inv b' := (cancel_mono b').mp (hf.trans huB.symm)
    have ht := m.total_map ((CoGrothendieck.ι _ S).map f)
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      HodgeAtoms.markedCurveTotalMap_ι] at ht
    have htarget : (stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f) ≫
          (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) =
        ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
          pullback.fst Y.structureMap
            ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom := by
      have h2 := (markedMapCurveMap_cartesian
        ((stableMapFamily Y n β).map ((CoGrothendieck.ι _ S).map f))).2.2
      rw [← Category.assoc]
      exact h2
    have key : (m.familyMap (b ≫ inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) =
        (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) := by
      have ht' : (m.familyMap ((ap(T.p,S)).map f)).hom ≫
            (m.total (CoGrothendieck.mk S x')).hom =
          (m.total (CoGrothendieck.mk S x)).hom ≫
            yoneda.map ((stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f)) := ht
      rw [hpf] at ht'
      rw [← Category.assoc, ht', Category.assoc, ← Functor.map_comp, htarget]
    have key2 : (m.familyMap (inv (b ≫ inv b'))).hom ≫
          (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) =
        (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom) := by
      have h := congrArg ((m.familyMap (inv (b ≫ inv b'))).hom ≫ ·) key
      rw [← Category.assoc, ← famComp, IsIso.inv_hom_id, famId, Category.id_comp] at h
      exact h.symm
    show (m.familyMap (inv b)).hom ≫ (m.total (CoGrothendieck.mk S x)).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x)).base.hom) =
        (m.familyMap (inv b')).hom ≫ (m.total (CoGrothendieck.mk S x')).hom ≫
          yoneda.map (((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).fiber.of.obj.map ≫
            pullback.fst Y.structureMap
              ((stableMapFamily Y n β).obj (CoGrothendieck.mk S x')).base.hom)
    have h := congrArg ((m.familyMap (inv b')).hom ≫ ·) key2
    simpa only [← Category.assoc, ← famComp, ← hinvb] using h

end One
end HodgeAtoms.Stack
