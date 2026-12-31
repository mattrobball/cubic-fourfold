module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- The ring presheaf map from the identity-chart ring presheaf to the composite-chart ring
presheaf, componentwise the inverse comparison of T, the inverse slice structure map, and
the comparison of Y. -/
private noncomputable def etaleChartIdentityBeta {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let C := sliceChartFunctor hY Z
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ C ⋙ Over.forget Z
    (GT.op ⋙ (structureSheaf (schemeStack T).toSchPseudofunctor).obj) ⟶
      (H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj) :=
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
      v := x
      isEtale := hx }
  let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
  let C := sliceChartFunctor hY Z
  let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    GT ⋙ C ⋙ Over.forget Z
  { app := fun W =>
      (structureSheafComparison (schemeStack T)).inv.hom.app (op (GT.obj W.unop)) ≫
        (((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (normalChartSliceStructureIso hY Z).inv).hom.app (op (GT.obj W.unop))) ≫
        (structureSheafComparison Y).hom.hom.app (op (H.obj W.unop))
    naturality := by
      intro W V i
      let hσm := (sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
        (normalChartSliceStructureIso hY Z).inv
      have hρ := (structureSheafComparison (schemeStack T)).inv.hom.naturality
        (GT.map i.unop).op
      have hσ := hσm.hom.naturality (GT.map i.unop).op
      have hτ := (structureSheafComparison Y).hom.hom.naturality (H.map i.unop).op
      have hσ' : (((structureSheafComparison (schemeStack T)).inv.hom.app
              (op (GT.obj W.unop))) ≫
            (((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.map
                (GT.map i.unop).op)) ≫
          (hσm.hom.app (op (GT.obj V.unop))) =
        (((structureSheafComparison (schemeStack T)).inv.hom.app
            (op (GT.obj W.unop))) ≫ (hσm.hom.app (op (GT.obj W.unop)))) ≫
          (((sliceChartFunctor hY Z).op ⋙ (Over.forget Z).op ⋙
            ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
              (structureSheafCommRing Y.toSchPseudofunctor)).obj).map
            (GT.map i.unop).op) := by
        exact (CategoryTheory.Category.assoc _ _ _).trans
          ((congrArg (fun g => ((structureSheafComparison (schemeStack T)).inv.hom.app
              (op (GT.obj W.unop))) ≫ g) hσ).trans
            (CategoryTheory.Category.assoc _ _ _).symm)
      have hτ' : ((((structureSheafComparison (schemeStack T)).inv.hom.app
              (op (GT.obj W.unop))) ≫ (hσm.hom.app (op (GT.obj W.unop)))) ≫
            (((sliceChartFunctor hY Z).op ⋙ (Over.forget Z).op ⋙
              ((sheafCompose (etaleTopology Y.toSchPseudofunctor)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
                (structureSheafCommRing Y.toSchPseudofunctor)).obj).map
              (GT.map i.unop).op)) ≫
          ((structureSheafComparison Y).hom.hom.app (op (H.obj V.unop))) =
        ((((structureSheafComparison (schemeStack T)).inv.hom.app
              (op (GT.obj W.unop))) ≫ (hσm.hom.app (op (GT.obj W.unop)))) ≫
            ((structureSheafComparison Y).hom.hom.app (op (H.obj W.unop)))) ≫
          (((structureSheaf Y.toSchPseudofunctor).obj.map (H.map i.unop).op)) := by
        exact (CategoryTheory.Category.assoc _ _ _).trans
          ((congrArg (fun g => (((structureSheafComparison (schemeStack T)).inv.hom.app
                (op (GT.obj W.unop))) ≫ (hσm.hom.app (op (GT.obj W.unop)))) ≫ g) hτ).trans
            (CategoryTheory.Category.assoc _ _ _).symm)
      simp only [Functor.comp_map, Functor.op_map]
      erw [← CategoryTheory.Category.assoc
        (((structureSheaf (schemeStack T).toSchPseudofunctor).obj.map (GT.map i.unop).op))
        (((structureSheafComparison (schemeStack T)).inv.hom.app (op (GT.obj V.unop))))
        ((hσm.hom.app (op (GT.obj V.unop))) ≫
          ((structureSheafComparison Y).hom.hom.app (op (H.obj V.unop))))]
      rw [hρ]
      erw [← CategoryTheory.Category.assoc
        ((((structureSheafComparison (schemeStack T)).inv.hom.app
            (op (GT.obj W.unop))) ≫
          (((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.map
              (GT.map i.unop).op)))
        (hσm.hom.app (op (GT.obj V.unop)))
        (((structureSheafComparison Y).hom.hom.app (op (H.obj V.unop))))]
      erw [hσ', hτ', CategoryTheory.Category.assoc
        (((structureSheafComparison (schemeStack T)).inv.hom.app (op (GT.obj W.unop))))
        (hσm.hom.app (op (GT.obj W.unop)))
        (((structureSheafComparison Y).hom.hom.app (op (H.obj W.unop))))] <;> rfl }

/-- The presheaf pushforward along the identity chart of the slice-transported module,
with scalars restricted along the inverse comparison of T, equals restriction of scalars
along `etaleChartIdentityBeta` of the presheaf pushforward of F along the composite
chart functor. -/
private theorem etaleChartIdentityPQ {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let C := sliceChartFunctor hY Z
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ C ⋙ Over.forget Z
    let G := (normalChartSliceModules hY Z).obj
      ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
          Z).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F))
    (PresheafOfModules.pushforward₀ GT
        (structureSheaf (schemeStack T).toSchPseudofunctor).obj).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj
        G).val =
      (PresheafOfModules.restrictScalars (etaleChartIdentityBeta hY x hx)).obj
        ((PresheafOfModules.pushforward₀ H (structureSheaf Y.toSchPseudofunctor).obj).obj
          F.val) := by
  intro chart Z GT C H G
  have hpres : ((PresheafOfModules.pushforward₀ GT
        (structureSheaf (schemeStack T).toSchPseudofunctor).obj).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj
        G).val).presheaf =
      ((PresheafOfModules.restrictScalars (etaleChartIdentityBeta hY x hx)).obj
        ((PresheafOfModules.pushforward₀ H (structureSheaf Y.toSchPseudofunctor).obj).obj
          F.val)).presheaf := by
    have h1 : ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).inv).obj G).val =
        (PresheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).inv.hom).obj G.val :=
      SheafOfModules.restrictScalars_obj_val _ _
    have h2 : G.val =
        (PresheafOfModules.pushforward
          ((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
              (normalChartSliceStructureIso hY Z).inv).hom).obj
          ((SheafOfModules.overFunctor
              (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Z).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)).val :=
      normalChartSliceModules_obj_val hY Z _
    have h3 : ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Z).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)).val =
        (PresheafOfModules.pushforward (𝟙 _)).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F).val :=
      SheafOfModules.pushforward_obj_val _ _
    have h4 : ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F).val =
        (PresheafOfModules.restrictScalars (structureSheafComparison Y).hom.hom).obj F.val :=
      SheafOfModules.restrictScalars_obj_val _ _
    rw [h1, h2, h3, h4]
    rfl
  refine CategoryTheory.Sheaf.presheafOfModules_eq_of_presheaf_eq _ _ hpres
    (fun _ x => x) (fun _ _ => HEq.rfl) ?_
  intro W r s
  change ((etaleChartIdentityBeta hY x hx).app W).hom r •
      (show F.val.obj (op (H.obj W.unop)) from s) =
    ((etaleChartIdentityBeta hY x hx).app W).hom r •
      (show F.val.obj (op (H.obj W.unop)) from s)
  rfl

/-- The identity-chart Zariski restriction of the slice-transported module is the scalar
restriction of the presheaf pushforward of F along the composite site functor, for a
compatible family of ring homomorphisms obtained by composing the chart ring homomorphisms
along the slice transport. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction_assembly"]
theorem etaleChartIdentityAssembly {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let GT : T.Opens ⥤ AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale
    let C := sliceChartFunctor hY Z
    let H : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      GT ⋙ C ⋙ Over.forget Z
    let GY : T.Opens ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx
    let G := (normalChartSliceModules hY Z).obj
      ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
          Z).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F))
    ∃ (φ3 : ∀ W : T.Opensᵒᵖ, T.ringCatSheaf.obj.obj W →+*
        ((H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj).obj W))
      (hφ3 : ∀ {W V : T.Opensᵒᵖ} (i : W ⟶ V) (r : T.ringCatSheaf.obj.obj W),
        ((H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj).map i) (φ3 W r) =
          φ3 V (T.ringCatSheaf.obj.map i r)),
      ((zariskiRestriction (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj G)).val =
        (zariskiPresheafModuleRestriction (H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj)
          T.ringCatSheaf.obj φ3 hφ3).obj
          ((PresheafOfModules.pushforward₀ H (structureSheaf Y.toSchPseudofunctor).obj).obj F.val) ∧
      ∀ (W : T.Opensᵒᵖ) (a : T.ringCatSheaf.obj.obj W),
        φ3 W a =
          (((structureSheafComparison Y).hom.hom.app (op (H.obj W.unop))).hom.comp
            ((((sheafCompose (etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor)
                (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
              (normalChartSliceStructureIso hY Z).inv).hom.app (op (GT.obj W.unop))).hom.comp
            (((structureSheafComparison (schemeStack T)).inv.hom.app
                (op (GT.obj W.unop))).hom.comp (zariskiRestrictionRingHom (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale W)))) a := by
  intro chart Z GT C H _GY G
  obtain ⟨φ3, hφ3, hfun, hφapp⟩ :=
    zariskiPresheafModuleRestriction_comp_restrictScalars
      (H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj) T.ringCatSheaf.obj
      (GT.op ⋙ (structureSheaf (schemeStack T).toSchPseudofunctor).obj)
      (etaleChartIdentityBeta hY x hx)
      (zariskiRestrictionRingHom (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale)
      (zariskiRestrictionRingHom_naturality (schemeStack T).toSchPseudofunctor T chart.v
        chart.isEtale)
  have hPQ := etaleChartIdentityPQ hY F x hx
  have hModule : ((zariskiRestriction (schemeStack T).toSchPseudofunctor T chart.v
        chart.isEtale).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj
        G)).val =
      (zariskiPresheafModuleRestriction (H.op ⋙ (structureSheaf Y.toSchPseudofunctor).obj)
        T.ringCatSheaf.obj φ3 hφ3).obj
        ((PresheafOfModules.pushforward₀ H (structureSheaf Y.toSchPseudofunctor).obj).obj
          F.val) := by
    have hz := zariskiRestriction_obj_val (schemeStack T).toSchPseudofunctor T chart.v
      chart.isEtale
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj G)
    refine hz.trans ?_
    exact (congrArg _ hPQ).trans (congrArg (fun F_ => F_.obj
      ((PresheafOfModules.pushforward₀ H (structureSheaf Y.toSchPseudofunctor).obj).obj
        F.val)) hfun)
  refine ⟨φ3, hφ3, hModule, ?_⟩
  intro W a
  rw [hφapp W]
  simp only [etaleChartIdentityBeta, RingHom.comp_apply, RingCat.hom_comp]
  rfl

end HodgeAtoms.Stack
