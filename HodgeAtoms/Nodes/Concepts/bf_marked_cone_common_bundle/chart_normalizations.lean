module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.etale_direct
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.etale_structure
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_whisker
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_direct
import TauCeti.CategoryTheory.ConcreteCategory.Basic
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- The underlying geometric transpose evaluated on a scheme chart
sends each sheafified function to its value at the identity section. -/
theorem markedFlatStructureChosen
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site _hDM
    let d := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site _hDM).choose
      let U := sheafCompose J (forget CommRingCat.{1})
      let V := sheafCompose K (forget CommRingCat.{1})
      let β := v.geometric.adj.homEquiv (U.obj R) (V.obj Rfl) (V.map v.structureMap)
      let η := toSheafify J (structurePresheaf X)
      (∀ (A : SchemeChartEtaleObjectData X),
        ∃ hΓ : Rfl.obj.obj (op (q.obj A)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
          ∀ s : globalFunctions A.object.V.obj,
            (eqToHom hΓ)
              ((d.hom.app (V.obj Rfl)).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
            ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
      ∀ (A : SchemeChartEtaleObjectData X),
        let U := p.obj A
        let V := q.obj A
        let chartMap := geometricChartComparison p q v.geometric d A
        IsIso chartMap ∧ Nonempty (ChartSliceData R Rfl v U V chartMap) := by
  intro X J R Rfl K p q v d
  obtain ⟨r,⟨hd,hr⟩,hc⟩ := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site _hDM).choose_spec
  intro U V β η
  refine ⟨?_,hc⟩
  intro A
  obtain ⟨h,he⟩ := hd A
  refine ⟨h,fun s => ?_⟩
  have hb : β = U.map ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv R Rfl v.structureMap) :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget
      v.geometric R Rfl v.structureMap).symm
  rw [hb]
  erw [← hr Rfl A]
  exact he s

end HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- On underlying sets, evaluating the transposed structure map after
postcomposition preserves the sheafification of each function. -/
theorem markedEtalePointTranspose {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let φ := inducedEtaleRingedToposMorphism e.hom hX hY
    let V := sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u+1})
    let U := sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u+1})
    let M := U.obj (structureSheafCommRing Y.toSchPseudofunctor)
    let β := φ.geometric.adj.homEquiv (V.obj (structureSheafCommRing X.toSchPseudofunctor)) M
      (U.map φ.structureMap)
    let ηX := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    let ηY := toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor)
    let K := sectionPairFunctor e.hom hX hY
    ∃ (d : φ.geometric.R ⋙ sheafToPresheaf _ (Type (u+1)) ⋙
        (Functor.whiskeringLeft _ _ _).obj F.op ≅ sheafToPresheaf _ (Type (u+1)))
      (p : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
      (∀ A, etalePostcompSectionPairToHom hX hY e.hom hg (p A) = 𝟙 (F.obj A)) ∧
      (∀ M A (t : K.obj (F.obj A) ⟶ M), (d.hom.app M).app (op A) t = t.hom.app (op A) (p A)) ∧
      ∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj), (d.hom.app M).app (op A)
        (β.hom.app (op (F.obj A))
          (ηX.app (op (F.obj A)) ((eqToHom (etalePostcomp_structurePresheaf_obj e.hom hg A)).hom s))) = ηY.app (op A) s := by
  intro F φ V U M β ηX ηY K
  obtain ⟨d,p,hp,hd⟩ := markedEtaleDirect hX hY e hg
  have hb : β = V.map (structureSheafRingMap e.hom hX hY) := by
    unfold β
    erw [← Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget,
      inducedEtaleRingedToposMorphism_structureMap, Equiv.apply_symm_apply]
  rw [hb]
  refine ⟨d,p,hp,hd,fun A s => ?_⟩
  erw [structureSheafRingMap_toSheafify_app, hd, sectionwiseValue_hom_app_apply,
    markedEtalePairId hX hY e.hom hg A (p A) (hp A) s]



end HodgeAtoms.Stack
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A normalized ringed reindexing evaluates the transpose of its
structure map by transport of sections along the chart comparison. -/
theorem markedReindexPointTranspose
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    (F : D ⥤ C) [F.IsContinuous K J]
    [(F.sheafPushforwardContinuous (Type w) K J).IsEquivalence]
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
    (a : F.op ⋙ R.obj ≅ S.obj)
    (ha : ∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V z))
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D) (j : q ⋙ F ≅ p)
    (hj : ∀ x, ∃ h : R.obj.obj (op (p.obj x)) = S.obj.obj (op (q.obj x)),
      R.obj.map (j.hom.app x).op ≫ a.hom.app (op (q.obj x)) = eqToHom h) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let b := φ.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map φ.structureMap)
    ∃ d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      (∀ M N (f : φ.geometric.L.obj M ⟶ N) x z,
        (d.hom.app N).app x ((φ.geometric.adj.homEquiv M N f).hom.app (p.op.obj x) z) =
          f.hom.app (q.op.obj x) ((e.inv.app M).hom.app (q.op.obj x) (M.obj.map (j.hom.app x.unop).op z))) ∧
      ∀ x z, HEq ((d.hom.app (V.obj S)).app x (b.hom.app (p.op.obj x) z)) z := by
  intro U V b
  obtain ⟨d,hd⟩ := markedReindexDirect φ.geometric F e
  obtain ⟨l,hl⟩ := markedDirectWhisker φ.geometric F (𝟭 D) d q
  obtain ⟨t,ht⟩ := markedDirectIso φ.geometric (q ⋙ F) q l j
  refine ⟨t,?_,fun x z => ?_⟩
  · intro M N f x z
    have hnat := NatTrans.naturality_apply (φ.geometric.adj.homEquiv M N f).hom (j.hom.app x.unop).op z
    erw [ht, hl, ← hnat]
    exact hd M N f (q.op.obj x) _
  let y := q.op.obj x
  let v := R.obj.map (j.hom.app x.unop).op z
  have hnat := NatTrans.naturality_apply b.hom (j.hom.app x.unop).op z
  erw [ht, hl, ← hnat]
  have h1 := hd (U.obj R) (V.obj S) (V.map φ.structureMap) y v
  have h2 : (e.hom.app (U.obj R)).hom.app y ((e.inv.app (U.obj R)).hom.app y v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : (F.sheafPushforwardContinuous (Type w) K J).obj (U.obj R) ⟶
        (F.sheafPushforwardContinuous (Type w) K J).obj (U.obj R) => f.hom)
        (e.inv_hom_id_app (U.obj R))) y) v
  obtain ⟨h,hj'⟩ := hj x.unop
  refine HEq.trans (heq_of_eq h1) ?_
  change HEq (φ.structureMap.hom.app y ((e.inv.app (U.obj R)).hom.app y v)) z
  rw [ha,h2]
  exact HEq.trans (heq_of_eq (ConcreteCategory.congr_hom hj' z)) (TauCeti.eqToHom_apply_heq h z)

end HodgeAtoms.Stack
