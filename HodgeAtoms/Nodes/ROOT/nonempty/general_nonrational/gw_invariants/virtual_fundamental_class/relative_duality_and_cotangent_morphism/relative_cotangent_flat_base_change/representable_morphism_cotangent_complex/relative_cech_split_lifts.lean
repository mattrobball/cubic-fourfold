module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.exists_etale_section_smooth_locus
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.alg_space_scheme_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The comparison component of a restriction through the pullback
presheaf is heterogeneously the component of the direct restriction. -/
private theorem mapRestrictCompHEq {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {E U' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (k : E ⟶ U')
    (q : relativeCechEtaleLift hS f hf a U' W) (T : Scheme.{u})
    (x : (ObjectProperty.FullSubcategory.obj E).left.obj.obj (op T)) :
    HEq ((((relativeCechEtalePullbackRepresentable hS f hf a W).map
        k.op q).comparison.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      (((relativeCechEtaleLift.restrict hS f hf a k (V := W)
        (relativeCechEtaleAugmentationNaturality hS f hf a k) q).comparison.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) :=
  HEq.rfl

/-- Component of a presentation of a restriction, before unfolding the
restriction through the pullback presheaf. -/
private theorem compHEqOfEq {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {E U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (p : relativeCechEtaleLift hS f hf a U W) (d0 : E ⟶ U)
    (m : (ObjectProperty.FullSubcategory.obj E).left ⟶ W.V)
    (c0 : relativeCechEtaleObjectAugmentation hS f hf a E ≅
      ofPresheafHom m.hom ≫ W.v)
    (h0eq : (⟨m, c0⟩ : relativeCechEtaleLift hS f hf a E W) =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d0.op p)
    (T : Scheme.{u})
    (x : (ObjectProperty.FullSubcategory.obj E).left.obj.obj (op T)) :
    HEq ((c0.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      ((((relativeCechEtalePullbackRepresentable hS f hf a W).map
          d0.op p).comparison.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) := by
  set Q := (relativeCechEtalePullbackRepresentable hS f hf a W).map d0.op p with hQ
  have hHEq0 : HEq c0 Q.comparison := by
    rw [← h0eq]
  have hm0 : m = Q.liftedMap :=
    congrArg relativeCechEtaleLift.liftedMap h0eq
  subst hm0
  rw [eq_of_heq hHEq0]

/-- Component of a presentation of a restriction, heterogeneously. -/
private theorem restrictCompHEq {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {E U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    (p : relativeCechEtaleLift hS f hf a U W) (d0 : E ⟶ U)
    (m : (ObjectProperty.FullSubcategory.obj E).left ⟶ W.V)
    (c0 : relativeCechEtaleObjectAugmentation hS f hf a E ≅
      ofPresheafHom m.hom ≫ W.v)
    (h0eq : (⟨m, c0⟩ : relativeCechEtaleLift hS f hf a E W) =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d0.op p)
    (T : Scheme.{u})
    (x : (ObjectProperty.FullSubcategory.obj E).left.obj.obj (op T)) :
    HEq ((c0.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      (((relativeCechEtaleAugmentationNaturality hS f hf a d0).hom.as.app
          ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (p.comparison.hom.as.app ⟨op T⟩).toNatTrans.app
          ⟨⟨(InducedCategory.Hom.hom d0).left.hom.app (op T) x⟩⟩)  :=
  (compHEqOfEq hS f hf a p d0 m c0 h0eq T x).trans
    ((mapRestrictCompHEq hS f hf a d0 p T x).trans
    (heq_of_eq (relativeCechEtaleLiftRestrict_app hS f hf a d0
      (relativeCechEtaleAugmentationNaturality hS f hf a d0) p ⟨op T⟩ x)))

/-- Two isomorphisms of strong transformations with equal codomains are
heterogeneously equal when their components are heterogeneously equal to
components of a common pair of component families. -/
private theorem compEqOfHEq {Y : AlgSpace.{u}} {Z : SchPseudofunctor.{u}}
    {α β0 β1 : (ofAlgSpace Y).toSchPseudofunctor ⟶ Z} {i0 : α ≅ β0} {i1 : α ≅ β1}
    (hb : β0 = β1)
    {A0 : ∀ (T : Scheme.{u}) (x : Y.obj.obj (op T)),
      (α.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (β0.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩}
    {A1 : ∀ (T : Scheme.{u}) (x : Y.obj.obj (op T)),
      (α.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (β1.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩}
    (e0 : ∀ (T : Scheme.{u}) (x : Y.obj.obj (op T)),
      HEq ((i0.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) (A0 T x))
    (e1 : ∀ (T : Scheme.{u}) (x : Y.obj.obj (op T)),
      HEq ((i1.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) (A1 T x))
    (h : ∀ (T : Scheme.{u}) (x : Y.obj.obj (op T)), HEq (A0 T x) (A1 T x)) :
    HEq i0 i1 := by
  subst hb
  apply Eq.heq
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  rcases T with ⟨T⟩
  rcases T with ⟨T⟩
  change _ = _
  apply Cat.Hom₂.ext
  ext x
  cases x with | up x =>
  cases x with | mk x =>
  apply eq_of_heq
  exact (e0 T x).trans ((h T x).trans (e1 T x).symm)

/-- The comparison between the two projections from a representing
algebraic space for a two-fibre product. -/
private noncomputable def projComparisonIso {X : StackInGroupoids.{u}} {D0 Y0 T0space : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v)
      (ofAlgSpace Y0).toSchPseudofunctor} :
    ofPresheafHom (homOfStrongTrans
        (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)) ≫ q0 ≅
      ofPresheafHom (homOfStrongTrans
        (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)) ≫ T0v :=
  whiskerRightIso (mapNatTransHomOfStrongTransIso
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)) q0 ≪≫
    associator E0.inv (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) q0 ≪≫
    whiskerLeftIso E0.inv (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q0 T0v) ≪≫
    (associator E0.inv (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) T0v).symm ≪≫
    whiskerRightIso (mapNatTransHomOfStrongTransIso
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).symm T0v


/-- The two face maps between the representing algebraic spaces for the
degree-one and degree-zero base changes commute with the projections to the
\`T0\` chart and the \`D\` levels. -/
private theorem faceProjIdentities {X : StackInGroupoids.{u}} {D0 D1 Y0 Y1 : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q1 : (ofAlgSpace D1).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0space : AlgSpace.{u}}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v)
      (ofAlgSpace Y0).toSchPseudofunctor}
    {E1 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v)
      (ofAlgSpace Y1).toSchPseudofunctor}
    {faceStrong : (ofAlgSpace D1).toSchPseudofunctor ⟶ (ofAlgSpace D0).toSchPseudofunctor}
    {eface : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v ≫ faceStrong) ≫ q0 ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v ≫ T0v}
    {dFaceHom : D1.obj ⟶ D0.obj} (hface : homOfStrongTrans faceStrong = dFaceHom) :
    (ObjectProperty.homMk (homOfStrongTrans (E1.inv ≫ (TauCeti.Stack.twoFiberProduct.lift q0 T0v
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v ≫ faceStrong)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v) eface :
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v) ≫ E0.hom))).hom ≫
        (ObjectProperty.homMk (homOfStrongTrans
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v))).hom =
      (ObjectProperty.homMk (homOfStrongTrans
        (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v))).hom ≫ dFaceHom ∧
    (ObjectProperty.homMk (homOfStrongTrans (E1.inv ≫ (TauCeti.Stack.twoFiberProduct.lift q0 T0v
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v ≫ faceStrong)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v) eface :
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v) ≫ E0.hom))).hom ≫
        (ObjectProperty.homMk (homOfStrongTrans
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v))).hom =
      (ObjectProperty.homMk (homOfStrongTrans
        (E1.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v))).hom := by
  let liftF : TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v :=
    TauCeti.Stack.twoFiberProduct.lift q0 T0v
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v ≫ faceStrong)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v) eface
  refine ⟨?_, ?_⟩
  ·
    have isoD : (E1.inv ≫ liftF ≫ E0.hom) ≫ (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) ≅
        (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) ≫ faceStrong :=
      (associator E1.inv (liftF ≫ E0.hom) (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)) ≪≫
    whiskerLeftIso E1.inv (associator liftF E0.hom (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)) ≪≫
    whiskerLeftIso E1.inv (whiskerLeftIso liftF
      ((associator E0.hom E0.inv (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)).symm ≪≫
        whiskerRightIso E0.unit.symm (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) ≪≫ leftUnitor _)) ≪≫
    whiskerLeftIso E1.inv
      (TauCeti.Stack.twoFiberProduct.liftCompFst q0 T0v _ _ eface) ≪≫
    (associator E1.inv (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) faceStrong).symm
    have key := homOfStrongTrans_functorial.2.2 isoD
    show homOfStrongTrans (E1.inv ≫ liftF ≫ E0.hom) ≫
        homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) =
      homOfStrongTrans (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) ≫ dFaceHom
    exact (homOfStrongTrans_functorial.2.1 (E1.inv ≫ liftF ≫ E0.hom)
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)).symm.trans
      (key.trans ((homOfStrongTrans_functorial.2.1 (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) faceStrong).trans
        (congrArg (homOfStrongTrans (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) ≫ ·) hface)))
  ·
    have isoW : (E1.inv ≫ liftF ≫ E0.hom) ≫ (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) ≅
        E1.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v :=
      (associator E1.inv (liftF ≫ E0.hom) (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)) ≪≫
    whiskerLeftIso E1.inv (associator liftF E0.hom (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)) ≪≫
    whiskerLeftIso E1.inv (whiskerLeftIso liftF
      ((associator E0.hom E0.inv (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).symm ≪≫
        whiskerRightIso E0.unit.symm (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) ≪≫ leftUnitor _)) ≪≫
    whiskerLeftIso E1.inv
      (TauCeti.Stack.twoFiberProduct.liftCompSnd q0 T0v _ _ eface)
    have key := homOfStrongTrans_functorial.2.2 isoW
    show homOfStrongTrans (E1.inv ≫ liftF ≫ E0.hom) ≫
        homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) =
      homOfStrongTrans (E1.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v)
    exact (homOfStrongTrans_functorial.2.1 (E1.inv ≫ liftF ≫ E0.hom)
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).symm.trans key


/-- The comparison for a pullback chart, from a comparison for the
degree-zero chart over the \`T0\` chart. -/
private noncomputable def pullbackChartComparison {X : StackInGroupoids.{u}}
    {D0 Y0 T0space Wspace : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {Wv : (ofAlgSpace Wspace).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {projD : Y0 ⟶ D0} {projW : Y0 ⟶ T0space} {bφhom : Wspace.obj ⟶ T0space.obj}
    {β : ofPresheafHom projD.hom ≫ q0 ≅ ofPresheafHom projW.hom ≫ T0v}
    {biso : Wv ≅ ofPresheafHom bφhom ≫ T0v} :
    ofPresheafHom (Limits.pullback.fst projW.hom bφhom ≫ projD.hom) ≫ q0 ≅
      ofPresheafHom (Limits.pullback.snd projW.hom bφhom) ≫ Wv :=
  whiskerRightIso
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (Limits.pullback.fst projW.hom bφhom) projD.hom) q0 ≪≫
    associator (ofPresheafHom (Limits.pullback.fst projW.hom bφhom))
      (ofPresheafHom projD.hom) q0 ≪≫
    whiskerLeftIso (ofPresheafHom (Limits.pullback.fst projW.hom bφhom)) β ≪≫
    (associator (ofPresheafHom (Limits.pullback.fst projW.hom bφhom))
      (ofPresheafHom projW.hom) T0v).symm ≪≫
    Bicategory.whiskerRightIso
      (a := Pseudofunctor.ofPresheaf.{u + 1} (Limits.pullback projW.hom bφhom))
      (b := Pseudofunctor.ofPresheaf.{u + 1} T0space.obj)
      (c := X.toSchPseudofunctor)
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (Limits.pullback.fst projW.hom bφhom) projW.hom).symm T0v ≪≫
    whiskerRightIso
      (eqToIso (congrArg ofPresheafHom (Limits.pullback.condition (f := projW.hom) (g := bφhom))))
      T0v ≪≫
    (show ofPresheafHom (Limits.pullback.snd projW.hom bφhom ≫ bφhom) ≫
        T0v ≅
      (ofPresheafHom (Limits.pullback.snd projW.hom bφhom) ≫
        ofPresheafHom bφhom) ≫ T0v from
      Bicategory.whiskerRightIso (a := Pseudofunctor.ofPresheaf.{u + 1} (Limits.pullback projW.hom bφhom)) (b := Pseudofunctor.ofPresheaf.{u + 1} T0space.obj) (c := X.toSchPseudofunctor) (CategoryTheory.Pseudofunctor.ofPresheafMapComp (Limits.pullback.snd projW.hom bφhom) bφhom) T0v) ≪≫
    associator (ofPresheafHom (Limits.pullback.snd projW.hom bφhom))
      (ofPresheafHom bφhom) T0v ≪≫
    whiskerLeftIso (ofPresheafHom (Limits.pullback.snd projW.hom bφhom)) biso.symm



private theorem projComparisonIso_app {X : StackInGroupoids.{u}} {D0 Y0 T0space : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v)
      (ofAlgSpace Y0).toSchPseudofunctor} (T : Scheme.{u}) (y : Y0.obj.obj (op T)) :
    ((projComparisonIso (E0 := E0)).hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨y⟩⟩ =
      (q0.app ⟨op T⟩).toFunctor.map (((mapNatTransHomOfStrongTransIso
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)).hom.as.app
            ⟨op T⟩).toNatTrans.app ⟨⟨y⟩⟩) ≫
        ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩).iso.hom ≫
        (T0v.app ⟨op T⟩).toFunctor.map (((mapNatTransHomOfStrongTransIso
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).inv.as.app
            ⟨op T⟩).toNatTrans.app ⟨⟨y⟩⟩) := by
  dsimp only [projComparisonIso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app]
  erw [Category.id_comp, Category.id_comp]
  rfl


/-- Pullback-chart comparison, componentwise. -/
private theorem pullbackChartComparison_app {X : StackInGroupoids.{u}}
    {D0 Y0 T0space Wspace : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {Wv : (ofAlgSpace Wspace).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {projD : Y0 ⟶ D0} {projW : Y0 ⟶ T0space} {bφhom : Wspace.obj ⟶ T0space.obj}
    {β : ofPresheafHom projD.hom ≫ q0 ≅ ofPresheafHom projW.hom ≫ T0v}
    {biso : Wv ≅ ofPresheafHom bφhom ≫ T0v} (T : Scheme.{u})
    (x : (Limits.pullback projW.hom bφhom).obj (op T)) :
    ((pullbackChartComparison (β := β) (biso := biso)).hom.as.app ⟨op T⟩).toNatTrans.app
        ⟨⟨x⟩⟩ =
      (q0.app ⟨op T⟩).toFunctor.map (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (Limits.pullback.fst projW.hom bφhom) projD.hom).hom.as.app ⟨op T⟩).toNatTrans.app
            ⟨⟨x⟩⟩) ≫
        (β.hom.as.app ⟨op T⟩).toNatTrans.app
          (((ofPresheafHom (Limits.pullback.fst projW.hom bφhom)).app ⟨op T⟩).toFunctor.obj
            ⟨⟨x⟩⟩) ≫
        (T0v.app ⟨op T⟩).toFunctor.map (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (Limits.pullback.fst projW.hom bφhom) projW.hom).inv.as.app ⟨op T⟩).toNatTrans.app
            ⟨⟨x⟩⟩) ≫
        (T0v.app ⟨op T⟩).toFunctor.map (((eqToIso (congrArg ofPresheafHom
          (Limits.pullback.condition (f := projW.hom) (g := bφhom)))).hom.as.app
            ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        (T0v.app ⟨op T⟩).toFunctor.map (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (Limits.pullback.snd projW.hom bφhom) bφhom).hom.as.app ⟨op T⟩).toNatTrans.app
            ⟨⟨x⟩⟩) ≫
        (biso.inv.as.app ⟨op T⟩).toNatTrans.app
          (((ofPresheafHom (Limits.pullback.snd projW.hom bφhom)).app ⟨op T⟩).toFunctor.obj
            ⟨⟨x⟩⟩) := by
  dsimp only [pullbackChartComparison, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.whiskerRight_app, Cat.associator_hom_app, Cat.whiskerLeft_app, Cat.associator_inv_app,
    Cat.whiskerRight_app, Cat.whiskerRight_app, Cat.whiskerRight_app, Cat.associator_hom_app,
    Cat.whiskerLeft_app]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

/-- Unit transport for an equivalence onto a two-fibre product. -/
private theorem equivUnitIso_app {X : StackInGroupoids.{u}} {D0 Y0 T0space : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v)
      (ofAlgSpace Y0).toSchPseudofunctor) (T : Scheme.{u})
    (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v).obj ⟨op T⟩)
    (y : Y0.obj.obj (op T))
    (hy : y = ((E0.hom.app ⟨op T⟩).toFunctor.obj z).down.as) :
    ∃ (κ : ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩).fst ⟶ z.fst)
      (κ' : z.snd ⟶ ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩).snd),
      ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩).iso.hom =
        (q0.app ⟨op T⟩).toFunctor.map κ ≫ z.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map κ' := by
  subst hy
  show ∃ (κ : ((E0.inv.app ⟨op T⟩).toFunctor.obj ((E0.hom.app ⟨op T⟩).toFunctor.obj z)).fst ⟶
        z.fst)
      (κ' : z.snd ⟶ ((E0.inv.app ⟨op T⟩).toFunctor.obj ((E0.hom.app ⟨op T⟩).toFunctor.obj z)).snd),
      ((E0.inv.app ⟨op T⟩).toFunctor.obj ((E0.hom.app ⟨op T⟩).toFunctor.obj z)).iso.hom =
        (q0.app ⟨op T⟩).toFunctor.map κ ≫ z.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map κ'
  let μ : z ⟶ (E0.inv.app ⟨op T⟩).toFunctor.obj ((E0.hom.app ⟨op T⟩).toFunctor.obj z) :=
    (E0.unit.hom.as.app ⟨op T⟩).toNatTrans.app z
  have hμ : z.fst.down.as = ((E0.inv.app ⟨op T⟩).toFunctor.obj
      ((E0.hom.app ⟨op T⟩).toFunctor.obj z)).fst.down.as :=
    Discrete.eq_of_hom μ.fst
  let κ : ((E0.inv.app ⟨op T⟩).toFunctor.obj ((E0.hom.app ⟨op T⟩).toFunctor.obj z)).fst ⟶
      z.fst := eqToHom (ULift.ext (Discrete.ext hμ.symm))
  have hκ : (q0.app ⟨op T⟩).toFunctor.map κ ≫ (q0.app ⟨op T⟩).toFunctor.map μ.fst = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, Subsingleton.elim (κ ≫ μ.fst) (𝟙 _),
      CategoryTheory.Functor.map_id]
  refine ⟨κ, μ.snd, ?_⟩
  refine Eq.trans ?_ (congrArg ((q0.app ⟨op T⟩).toFunctor.map κ ≫ ·) μ.w)
  exact ((reassoc_of% hκ) _).symm

/-- The structure isomorphism of a face lift, componentwise. -/
private theorem faceLiftIso_app {X : StackInGroupoids.{u}} {D0 D1 T0space : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q1 : (ofAlgSpace D1).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {faceStrong : (ofAlgSpace D1).toSchPseudofunctor ⟶ (ofAlgSpace D0).toSchPseudofunctor}
    (hnat : faceStrong ≫ q0 ≅ q1) (T : Scheme.{u})
    (kk : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v).obj ⟨op T⟩) :
    (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q0 T0v
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v ≫ faceStrong)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q1 T0v)
        ((associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) faceStrong q0) ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) hnat ≪≫
          TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q1 T0v)).app ⟨op T⟩).toFunctor.obj
        kk).iso.hom =
      (hnat.hom.as.app ⟨op T⟩).toNatTrans.app kk.fst ≫ kk.iso.hom := by
  change ((((associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) faceStrong q0) ≪≫
          whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0v) hnat ≪≫
          TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q1 T0v)).hom.as.app ⟨op T⟩).toNatTrans.app
        kk = _
  dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.associator_hom_app, Cat.whiskerLeft_app]
  erw [Category.id_comp]
  rfl

/-- The comparison feeding the lift of a chart lift, componentwise. -/
private theorem chartLiftIso_app {X : StackInGroupoids.{u}} {Cl Dk D0 Wspace T0space : AlgSpace.{u}}
    {q0 : (ofAlgSpace D0).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {qk : (ofAlgSpace Dk).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {Wv : (ofAlgSpace Wspace).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (Chom : Cl.obj ⟶ Dk.obj) (dFace : Dk.obj ⟶ D0.obj) (m : Cl.obj ⟶ Wspace.obj)
    (bφ : Wspace.obj ⟶ T0space.obj)
    (hnatV : ofPresheafHom dFace ≫ q0 ≅ qk) (lc : ofPresheafHom Chom ≫ qk ≅ ofPresheafHom m ≫ Wv)
    (biso : Wv ≅ ofPresheafHom bφ ≫ T0v) (T : Scheme.{u}) (x : Cl.obj.obj (op T)) :
    ((whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp Chom dFace) q0 ≪≫
        associator (ofPresheafHom Chom) (ofPresheafHom dFace) q0 ≪≫
        whiskerLeftIso (ofPresheafHom Chom) hnatV ≪≫ lc ≪≫
        whiskerLeftIso (ofPresheafHom m) biso ≪≫
        (associator (ofPresheafHom m) (ofPresheafHom bφ) T0v).symm ≪≫
        whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp m bφ).symm T0v).hom.as.app
          ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (q0.app ⟨op T⟩).toFunctor.map (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
          Chom dFace).hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
        (hnatV.hom.as.app ⟨op T⟩).toNatTrans.app
          (((ofPresheafHom Chom).app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩) ≫
        (lc.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (biso.hom.as.app ⟨op T⟩).toNatTrans.app
          (((ofPresheafHom m).app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩) ≫
        (T0v.app ⟨op T⟩).toFunctor.map (((CategoryTheory.Pseudofunctor.ofPresheafMapComp
          m bφ).inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨x⟩⟩) := by
  dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.whiskerRight_app, Cat.associator_hom_app, Cat.whiskerLeft_app, Cat.whiskerLeft_app,
    Cat.associator_inv_app, Cat.whiskerRight_app]
  erw [Category.id_comp, Category.id_comp]
  rfl


/-- Agreement of a face restriction with a canonical chart lift, over plain variables. -/
private theorem faceAux {𝒳 𝒜 𝒜1 𝒯 Wt : Type*} [Category 𝒳] [Category 𝒜] [Category 𝒜1]
    [Category 𝒯]
    (hA : ∀ (a b : 𝒜) (f g : a ⟶ b), f = g) (hA1 : ∀ (a b : 𝒜1) (f g : a ⟶ b), f = g)
    (hT : ∀ (a b : 𝒯) (f g : a ⟶ b), f = g)
    (G : 𝒜 ⥤ 𝒳) (G1 : 𝒜1 ⥤ 𝒳) (H : 𝒯 ⥤ 𝒳) (tt : Wt → 𝒯) (wo : Wt → 𝒳)
    (B : ∀ w, H.obj (tt w) ⟶ wo w)
    {d e1 : 𝒜1} {a a2 a3 a4 : 𝒜} {t t1 t2 t3 t4 t1' t2' t3' : 𝒯} {w0 w1 : Wt}
    {A Bm β Z L R β' : _}
    (nI : G1.obj d ⟶ G.obj a) (nH : G.obj a ⟶ G1.obj d) (K : G1.obj d ⟶ H.obj t)
    (kA : a ⟶ a2) (κ1 : a2 ⟶ a3) (m1 : a3 ⟶ a4) (κu : a4 ⟶ a)
    (κu' : t ⟶ t1) (m2 : t1 ⟶ t2) (κa : t2 ⟶ t3) (κb : t3 ⟶ t4) (κc : t4 ⟶ tt w0)
    (κ1' : d ⟶ e1) (m1' : e1 ⟶ d) (m2' : t ⟶ t1') (κa' : t1' ⟶ t2') (κb' : t2' ⟶ t3')
    (κc' : t3' ⟶ tt w1)
    (hAeq : A = nI ≫ G.map kA)
    (hB : Bm = G.map κ1 ≫ β ≫ H.map κa ≫ H.map κb ≫ H.map κc ≫ B w0)
    (hβ : β = G.map m1 ≫ Z ≫ H.map m2)
    (hZ : Z = G.map κu ≫ L ≫ H.map κu')
    (hL : L = nH ≫ K) (hn : nI ≫ nH = 𝟙 _)
    (hR : R = G1.map κ1' ≫ β' ≫ H.map κa' ≫ H.map κb' ≫ H.map κc' ≫ B w1)
    (hβ' : β' = G1.map m1' ≫ K ≫ H.map m2')
    (hw : w0 = w1) :
    HEq (A ≫ Bm) R := by
  subst hAeq hB hβ hZ hL hR hβ' hw
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rw [hA _ _ (kA ≫ κ1 ≫ m1 ≫ κu) (𝟙 a), hA1 _ _ (κ1' ≫ m1') (𝟙 d),
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hn, Category.id_comp,
    hT _ _ (κu' ≫ m2 ≫ κa ≫ κb ≫ κc) (m2' ≫ κa' ≫ κb' ≫ κc')]

/-- Agreement of a vertex restriction with a given lift, over plain variables. -/
private theorem factAux {𝒳 𝒜 𝒯 Wt : Type*} [Category 𝒳] [Category 𝒜] [Category 𝒯]
    (hA : ∀ (a b : 𝒜) (f g : a ⟶ b), f = g) (hT : ∀ (a b : 𝒯) (f g : a ⟶ b), f = g)
    (G : 𝒜 ⥤ 𝒳) (H : 𝒯 ⥤ 𝒳) (tt : Wt → 𝒯) (wo : Wt → 𝒳)
    (B : ∀ w, H.obj (tt w) ⟶ wo w) (Bh : ∀ w, wo w ⟶ H.obj (tt w))
    (hb : ∀ w, Bh w ≫ B w = 𝟙 _)
    {s : 𝒳} {a a2 a3 a4 a5 : 𝒜} {t1 t2 t3 t4 t5 : 𝒯} {w0 wl : Wt}
    {A Bm β Z L : _}
    (nI : s ⟶ G.obj a) (nH : G.obj a ⟶ s) (Lc : s ⟶ wo wl)
    (kA : a ⟶ a2) (κ1 : a2 ⟶ a3) (m1 : a3 ⟶ a4) (κu : a4 ⟶ a5) (c1 : a5 ⟶ a)
    (c2 : tt wl ⟶ t1) (κu' : t1 ⟶ t2) (m2 : t2 ⟶ t3) (κa : t3 ⟶ t4) (κb : t4 ⟶ t5)
    (κc : t5 ⟶ tt w0)
    (hAeq : A = nI ≫ G.map kA)
    (hB : Bm = G.map κ1 ≫ β ≫ H.map κa ≫ H.map κb ≫ H.map κc ≫ B w0)
    (hβ : β = G.map m1 ≫ Z ≫ H.map m2)
    (hZ : Z = G.map κu ≫ L ≫ H.map κu')
    (hL : L = G.map c1 ≫ nH ≫ Lc ≫ Bh wl ≫ H.map c2) (hn : nI ≫ nH = 𝟙 _)
    (hw : wl = w0) :
    HEq (A ≫ Bm) Lc := by
  subst hAeq hB hβ hZ hL hw
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rw [hA _ _ (kA ≫ κ1 ≫ m1 ≫ κu ≫ c1) (𝟙 a), CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% hn, hT _ _ (c2 ≫ κu' ≫ m2 ≫ κa ≫ κb ≫ κc) (𝟙 _),
    CategoryTheory.Functor.map_id, Category.id_comp, hb, Category.comp_id]

/-- The relative Čech diagram of the statement. -/
private noncomputable abbrev cechD {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) :=
  strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)

/-- The canonical chart at level `i` over an étale map `bφ` to a chart `T0v` of `X`: the
pullback along `bφ` of the representing space of the two-fibre product of the level-`i`
augmentation with `T0v`, mapping to level `i` by the first projection. -/
private noncomputable abbrev pbChart {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (i : SemiSimplexCategoryᵒᵖ)
    {T0space Y Wsp : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Ei : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v) (ofAlgSpace Y).toSchPseudofunctor)
    (bφ : Wsp.obj ⟶ T0space.obj)
    (hUW : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ei.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ))
    (hprop : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ, hUW⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj i)) :
    SimplicialSpaceEtaleSite (cechD hS f hf a) :=
  ⟨⟨⟨Limits.pullback (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ, hUW⟩, i,
    ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v))⟩, hprop⟩

/-- The canonical lift on a canonical chart: the second projection to `W`, with the comparison
built from the two-fibre product. -/
private noncomputable abbrev pbLift {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (i : SemiSimplexCategoryᵒᵖ)
    {T0space Y : AlgSpace.{u}} {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Ei : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v) (ofAlgSpace Y).toSchPseudofunctor)
    (bφ : W.V.obj ⟶ T0space.obj)
    (biso : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ W.v
      (ofPresheafHom bφ ≫ T0v))
    (hUW : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ei.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ))
    (hprop : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ, hUW⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj i)) :
    relativeCechEtaleLift hS f hf a (pbChart hS f hf a i T0v Ei bφ hUW hprop) W :=
  ⟨ObjectProperty.homMk (Limits.pullback.snd _ bφ),
    pullbackChartComparison (q0 := relativeCechSourceAugmentation hS f hf a i) (T0v := T0v)
      (Wv := W.v)
      (projD := (ObjectProperty.homMk (homOfStrongTrans (Ei.inv ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) : Y ⟶ (cechD hS f hf a).obj i))
      (projW := (ObjectProperty.homMk (homOfStrongTrans (Ei.inv ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) : Y ⟶ T0space))
      (bφhom := bφ) (β := projComparisonIso (E0 := Ei)) (biso := biso)⟩

/-- The lift of a face `r : j ⟶ i` to the two-fibre products. -/
private noncomputable abbrev faceLift {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {i j : SemiSimplexCategoryᵒᵖ} (r : j ⟶ i)
    {T0space : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} (relativeCechSourceAugmentation hS f hf a j) T0v ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (relativeCechSourceAugmentation hS f hf a i) T0v :=
  TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (relativeCechSourceAugmentation hS f hf a i) T0v
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (relativeCechSourceAugmentation hS f hf a j) T0v ≫
      ofPresheafHom ((cechD hS f hf a).map r).hom)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (relativeCechSourceAugmentation hS f hf a j) T0v)
    ((associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a j) T0v)
        (ofPresheafHom ((cechD hS f hf a).map r).hom) (relativeCechSourceAugmentation hS f hf a i)) ≪≫
      whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a j) T0v)
        (relativeCechSourceAugmentationNaturality hS f hf a r) ≪≫
      TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (relativeCechSourceAugmentation hS f hf a j) T0v)

/-- The face identities for `faceLift`, on the representing spaces. -/
private theorem faceLift_proj {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {i j : SemiSimplexCategoryᵒᵖ} (r : j ⟶ i)
    {T0space Yi Yj : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Ei : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v) (ofAlgSpace Yi).toSchPseudofunctor)
    (Ej : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a j) T0v) (ofAlgSpace Yj).toSchPseudofunctor) :
    homOfStrongTrans (Ej.inv ≫ faceLift hS f hf a r T0v ≫ Ei.hom) ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v) =
      homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v) ≫ ((cechD hS f hf a).map r).hom ∧
    homOfStrongTrans (Ej.inv ≫ faceLift hS f hf a r T0v ≫ Ei.hom) ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v) =
      homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v) :=
  faceProjIdentities (q0 := relativeCechSourceAugmentation hS f hf a i)
    (q1 := relativeCechSourceAugmentation hS f hf a j) (T0v := T0v) (E0 := Ei) (E1 := Ej)
    (faceStrong := ofPresheafHom ((cechD hS f hf a).map r).hom)
    (dFaceHom := ((cechD hS f hf a).map r).hom) (by ext T x; rfl)

/-- The face arrow between canonical charts over a face `r : j ⟶ i`. -/
private noncomputable def faceArrow {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {i j : SemiSimplexCategoryᵒᵖ} (r : j ⟶ i)
    {T0space Yi Yj Wsp : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Ei : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v) (ofAlgSpace Yi).toSchPseudofunctor)
    (Ej : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a j) T0v) (ofAlgSpace Yj).toSchPseudofunctor)
    (bφ : Wsp.obj ⟶ T0space.obj)
    (hUi : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ei.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ))
    (hpi : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ, hUi⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj i))
    (hUj : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ej.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ))
    (hpj : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ ≫
        homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ, hUj⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj j)) :
    pbChart hS f hf a j T0v Ej bφ hUj hpj ⟶ pbChart hS f hf a i T0v Ei bφ hUi hpi :=
  ObjectProperty.homMk
    { left := ObjectProperty.homMk (Limits.pullback.lift
        (Limits.pullback.fst _ bφ ≫ homOfStrongTrans (Ej.inv ≫ faceLift hS f hf a r T0v ≫ Ei.hom))
        (Limits.pullback.snd _ bφ)
        (by rw [Category.assoc, (faceLift_proj hS f hf a r T0v Ei Ej).2,
          Limits.pullback.condition]))
      right := r
      w := by
        apply ObjectProperty.hom_ext
        change Limits.pullback.lift _ _ _ ≫ (Limits.pullback.fst _ bφ ≫
            homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              (relativeCechSourceAugmentation hS f hf a i) T0v)) =
          (Limits.pullback.fst _ bφ ≫ homOfStrongTrans (Ej.inv ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              (relativeCechSourceAugmentation hS f hf a j) T0v)) ≫ ((cechD hS f hf a).map r).hom
        rw [← Category.assoc, Limits.pullback.lift_fst, Category.assoc, Category.assoc,
          (faceLift_proj hS f hf a r T0v Ei Ej).1] }

/-- Restricting the canonical level-`i` lift along a face arrow gives the canonical level-`j`
lift. -/
private theorem faceRestrict {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {i j : SemiSimplexCategoryᵒᵖ} (r : j ⟶ i)
    {T0space Yi Yj : AlgSpace.{u}} {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Ei : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i) T0v) (ofAlgSpace Yi).toSchPseudofunctor)
    (Ej : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a j) T0v) (ofAlgSpace Yj).toSchPseudofunctor)
    (bφ : W.V.obj ⟶ T0space.obj)
    (biso : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ W.v
      (ofPresheafHom bφ ≫ T0v))
    (hUi : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ei.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ))
    (hpi : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ ≫
        homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a i) T0v)) bφ, hUi⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj i))
    (hUj : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (Ej.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ))
    (hpj : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ ≫
        homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a j) T0v)) bφ, hUj⟩ : AlgSpace.{u}) ⟶
        (cechD hS f hf a).obj j)) :
    (relativeCechEtalePullbackRepresentable hS f hf a W).map
        (faceArrow hS f hf a r T0v Ei Ej bφ hUi hpi hUj hpj).op
        (pbLift hS f hf a i T0v Ei bφ biso hUi hpi) =
      pbLift hS f hf a j T0v Ej bφ biso hUj hpj := by
  let dd := faceArrow hS f hf a r T0v Ei Ej bφ hUi hpi hUj hpj
  let p := pbLift hS f hf a i T0v Ei bφ biso hUi hpi
  have hlift : ((relativeCechEtalePullbackRepresentable hS f hf a W).map dd.op p).liftedMap =
      (pbLift hS f hf a j T0v Ej bφ biso hUj hpj).liftedMap := by
    apply ObjectProperty.hom_ext
    exact Limits.pullback.lift_snd _ _ _
  refine relativeCechEtaleLift.ext hlift ?_
  apply compEqOfHEq
    (Y := (ObjectProperty.FullSubcategory.obj (pbChart hS f hf a j T0v Ej bφ hUj hpj)).left)
    (congrArg (fun mm => ofPresheafHom mm.hom ≫ W.v) hlift)
    (restrictCompHEq hS f hf a p dd
      ((relativeCechEtalePullbackRepresentable hS f hf a W).map dd.op p).liftedMap
      ((relativeCechEtalePullbackRepresentable hS f hf a W).map dd.op p).comparison rfl)
    (fun T x => HEq.rfl)
  intro T x
  let qi := relativeCechSourceAugmentation hS f hf a i
  let qj := relativeCechSourceAugmentation hS f hf a j
  let πW := homOfStrongTrans (Ei.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qi T0v)
  let πWj := homOfStrongTrans (Ej.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qj T0v)
  let u0 : (Limits.pullback πW bφ).obj (op T) := dd.hom.left.hom.app (op T) x
  let kk := (Ej.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨(Limits.pullback.fst πWj bφ).app (op T) x⟩⟩
  obtain ⟨kA, hA⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a dd ⟨op T⟩ x
  have hB := pullbackChartComparison_app (q0 := qi) (T0v := T0v) (Wv := W.v)
    (projD := (ObjectProperty.homMk (homOfStrongTrans (Ei.inv ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qi T0v)) : Yi ⟶ (cechD hS f hf a).obj i))
    (projW := (ObjectProperty.homMk πW : Yi ⟶ T0space)) (bφhom := bφ)
    (β := projComparisonIso (E0 := Ei)) (biso := biso) T u0
  have hβ := projComparisonIso_app (E0 := Ei) T ((Limits.pullback.fst πW bφ).app (op T) u0)
  have hfst : dd.hom.left.hom ≫ Limits.pullback.fst πW bφ =
      Limits.pullback.fst πWj bφ ≫
        homOfStrongTrans (Ej.inv ≫ faceLift hS f hf a r T0v ≫ Ei.hom) :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : dd.hom.left.hom ≫ Limits.pullback.snd πW bφ = Limits.pullback.snd πWj bφ :=
    Limits.pullback.lift_snd _ _ _
  have hy : (Limits.pullback.fst πW bφ).app (op T) u0 =
      ((Ei.hom.app ⟨op T⟩).toFunctor.obj
        (((faceLift hS f hf a r T0v).app ⟨op T⟩).toFunctor.obj kk)).down.as :=
    congrArg (fun g : Limits.pullback πWj bφ ⟶ Yi.obj => g.app (op T) x) hfst
  obtain ⟨κu, κu', hZ⟩ := equivUnitIso_app Ei T
    (((faceLift hS f hf a r T0v).app ⟨op T⟩).toFunctor.obj kk) _ hy
  have hL := faceLiftIso_app (q0 := qi) (T0v := T0v)
    (relativeCechSourceAugmentationNaturality hS f hf a r) T kk
  have hn := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app kk.fst)
    (relativeCechSourceAugmentationNaturality hS f hf a r).inv_hom_id
  have hR := pullbackChartComparison_app (q0 := qj) (T0v := T0v) (Wv := W.v)
    (projD := (ObjectProperty.homMk (homOfStrongTrans (Ej.inv ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qj T0v)) : Yj ⟶ (cechD hS f hf a).obj j))
    (projW := (ObjectProperty.homMk πWj : Yj ⟶ T0space)) (bφhom := bφ)
    (β := projComparisonIso (E0 := Ej)) (biso := biso) T x
  have hβ' := projComparisonIso_app (E0 := Ej) T ((Limits.pullback.fst πWj bφ).app (op T) x)
  have hw : (Limits.pullback.snd πW bφ).app (op T) u0 = (Limits.pullback.snd πWj bφ).app (op T) x :=
    congrArg (fun g : Limits.pullback πWj bφ ⟶ W.V.obj => g.app (op T) x) hsnd
  exact faceAux (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _) (qi.app ⟨op T⟩).toFunctor (qj.app ⟨op T⟩).toFunctor
    (T0v.app ⟨op T⟩).toFunctor (fun w => ((ofPresheafHom bφ).app ⟨op T⟩).toFunctor.obj ⟨⟨w⟩⟩)
    (fun w => (W.v.app ⟨op T⟩).toFunctor.obj ⟨⟨w⟩⟩)
    (fun w => (biso.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨w⟩⟩)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hβ hZ hL hn hR hβ' hw

/-- Every lift over a chart factors through the canonical degree-zero chart along a vertex
arrow. -/
private theorem factorArrow {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {T0space Y0 : AlgSpace.{u}} {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {C : SimplicialSpaceEtaleSite (cechD hS f hf a)} (l' : relativeCechEtaleLift hS f hf a C W)
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (op (SemiSimplexCategory.mk 0))) T0v)
      (ofAlgSpace Y0).toSchPseudofunctor)
    (bφ : W.V.obj ⟶ T0space.obj)
    (biso : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ W.v
      (ofPresheafHom bφ ≫ T0v))
    (hUW : IsAlgebraicSpace (Limits.pullback (homOfStrongTrans (E0.inv ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a (op (SemiSimplexCategory.mk 0))) T0v)) bφ))
    (hprop : IsEtaleSpaceHom (ObjectProperty.homMk (Limits.pullback.fst
        (homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a (op (SemiSimplexCategory.mk 0))) T0v)) bφ ≫
        homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a (op (SemiSimplexCategory.mk 0))) T0v)) :
      (⟨Limits.pullback (homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a (op (SemiSimplexCategory.mk 0))) T0v)) bφ,
          hUW⟩ : AlgSpace.{u}) ⟶ (cechD hS f hf a).obj (op (SemiSimplexCategory.mk 0)))) :
    ∃ k : C ⟶ pbChart hS f hf a (op (SemiSimplexCategory.mk 0)) T0v E0 bφ hUW hprop,
      (relativeCechEtalePullbackRepresentable hS f hf a W).map k.op
        (pbLift hS f hf a (op (SemiSimplexCategory.mk 0)) T0v E0 bφ biso hUW hprop) = l' := by
  let i0 : SemiSimplexCategoryᵒᵖ := op (SemiSimplexCategory.mk 0)
  let q0 := relativeCechSourceAugmentation hS f hf a i0
  let vertEmbF : Fin 1 ↪o Fin ((ObjectProperty.FullSubcategory.obj C).right.unop.len + 1) :=
    ⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, by
      intro a b
      exact ⟨fun _ => le_of_eq (Subsingleton.elim a b), fun _ => le_refl _⟩⟩
  let vert : (ObjectProperty.FullSubcategory.obj C).right ⟶ i0 :=
    (SemiSimplexCategory.homEquiv.symm vertEmbF).op
  let dFace := ((cechD hS f hf a).map vert).hom
  let hnatV := relativeCechSourceAugmentationNaturality hS f hf a vert
  let Chom := (ObjectProperty.FullSubcategory.obj C).hom.hom
  let eL : ofPresheafHom (Chom ≫ dFace) ≫ q0 ≅ ofPresheafHom (l'.liftedMap.hom ≫ bφ) ≫ T0v :=
    whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp Chom dFace) q0 ≪≫
      associator (ofPresheafHom Chom) (ofPresheafHom dFace) q0 ≪≫
      whiskerLeftIso (ofPresheafHom Chom) hnatV ≪≫
      l'.comparison ≪≫
      whiskerLeftIso (ofPresheafHom l'.liftedMap.hom) biso ≪≫
      (associator (ofPresheafHom l'.liftedMap.hom) (ofPresheafHom bφ) T0v).symm ≪≫
      whiskerRightIso (CategoryTheory.Pseudofunctor.ofPresheafMapComp l'.liftedMap.hom bφ).symm T0v
  let liftL : (ofAlgSpace (ObjectProperty.FullSubcategory.obj C).left).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} q0 T0v :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q0 T0v
      (ofPresheafHom (Chom ≫ dFace)) (ofPresheafHom (l'.liftedMap.hom ≫ bφ)) eL
  let πW := homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)
  let πD := homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)
  let toY0 := homOfStrongTrans (liftL ≫ E0.hom)
  have htoY0W : toY0 ≫ πW = l'.liftedMap.hom ≫ bφ := by
    have isoW : (liftL ≫ E0.hom) ≫
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) ≅
        ofPresheafHom (l'.liftedMap.hom ≫ bφ) :=
      (associator liftL E0.hom
        (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)) ≪≫
      whiskerLeftIso liftL
        ((associator E0.hom E0.inv
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).symm ≪≫
          whiskerRightIso E0.unit.symm
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v) ≪≫ leftUnitor _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd q0 T0v _ _ eL
    exact (homOfStrongTrans_functorial.2.1 (liftL ≫ E0.hom)
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)).symm.trans
        (homOfStrongTrans_functorial.2.2 isoW)
  have htoY0D : toY0 ≫ πD = Chom ≫ dFace := by
    have isoD : (liftL ≫ E0.hom) ≫
          (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) ≅
        ofPresheafHom (Chom ≫ dFace) :=
      (associator liftL E0.hom
        (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)) ≪≫
      whiskerLeftIso liftL
        ((associator E0.hom E0.inv
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)).symm ≪≫
          whiskerRightIso E0.unit.symm
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v) ≪≫ leftUnitor _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst q0 T0v _ _ eL
    exact (homOfStrongTrans_functorial.2.1 (liftL ≫ E0.hom)
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0v)).symm.trans
        (homOfStrongTrans_functorial.2.2 isoD)
  let k : C ⟶ pbChart hS f hf a i0 T0v E0 bφ hUW hprop := ObjectProperty.homMk
    { left := ObjectProperty.homMk (Limits.pullback.lift toY0 l'.liftedMap.hom htoY0W)
      right := vert
      w := by
        apply ObjectProperty.hom_ext
        change Limits.pullback.lift toY0 l'.liftedMap.hom htoY0W ≫
            (Limits.pullback.fst πW bφ ≫ πD) = Chom ≫ dFace
        rw [← Category.assoc, Limits.pullback.lift_fst, htoY0D] }
  refine ⟨k, ?_⟩
  let p := pbLift hS f hf a i0 T0v E0 bφ biso hUW hprop
  have hlift : ((relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p).liftedMap =
      l'.liftedMap := by
    apply ObjectProperty.hom_ext
    exact Limits.pullback.lift_snd _ _ _
  refine relativeCechEtaleLift.ext hlift ?_
  apply compEqOfHEq (Y := (ObjectProperty.FullSubcategory.obj C).left)
    (congrArg (fun mm => ofPresheafHom mm.hom ≫ W.v) hlift)
    (restrictCompHEq hS f hf a p k
      ((relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p).liftedMap
      ((relativeCechEtalePullbackRepresentable hS f hf a W).map k.op p).comparison rfl)
    (fun T x => HEq.rfl)
  intro T x
  let u0 : (Limits.pullback πW bφ).obj (op T) := k.hom.left.hom.app (op T) x
  obtain ⟨kA, hA⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a k ⟨op T⟩ x
  have hB := pullbackChartComparison_app (q0 := q0) (T0v := T0v) (Wv := W.v)
    (projD := (ObjectProperty.homMk πD : Y0 ⟶ (cechD hS f hf a).obj i0))
    (projW := (ObjectProperty.homMk πW : Y0 ⟶ T0space)) (bφhom := bφ)
    (β := projComparisonIso (E0 := E0)) (biso := biso) T u0
  have hβ := projComparisonIso_app (E0 := E0) T ((Limits.pullback.fst πW bφ).app (op T) u0)
  have hfst : k.hom.left.hom ≫ Limits.pullback.fst πW bφ = toY0 :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : k.hom.left.hom ≫ Limits.pullback.snd πW bφ = l'.liftedMap.hom :=
    Limits.pullback.lift_snd _ _ _
  have hy : (Limits.pullback.fst πW bφ).app (op T) u0 =
      ((E0.hom.app ⟨op T⟩).toFunctor.obj ((liftL.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩)).down.as :=
    congrArg (fun g : (ObjectProperty.FullSubcategory.obj C).left.obj ⟶ Y0.obj =>
      g.app (op T) x) hfst
  obtain ⟨κu, κu', hZ⟩ := equivUnitIso_app E0 T ((liftL.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩) _ hy
  have hL := chartLiftIso_app (q0 := q0) (T0v := T0v) Chom dFace l'.liftedMap.hom bφ hnatV
    l'.comparison biso T x
  have hn := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨Chom.app (op T) x⟩⟩)
    hnatV.inv_hom_id
  have hw : l'.liftedMap.hom.app (op T) x = (Limits.pullback.snd πW bφ).app (op T) u0 :=
    (congrArg (fun g : (ObjectProperty.FullSubcategory.obj C).left.obj ⟶ W.V.obj =>
      g.app (op T) x) hsnd).symm
  exact factAux (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ => Subsingleton.elim _ _)
    (q0.app ⟨op T⟩).toFunctor (T0v.app ⟨op T⟩).toFunctor
    (fun w => ((ofPresheafHom bφ).app ⟨op T⟩).toFunctor.obj ⟨⟨w⟩⟩)
    (fun w => (W.v.app ⟨op T⟩).toFunctor.obj ⟨⟨w⟩⟩)
    (fun w => (biso.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨w⟩⟩)
    (fun w => (biso.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨w⟩⟩)
    (fun w => congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨w⟩⟩) biso.hom_inv_id)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hβ hZ hL hn hw

/-- The degree-zero two-fibre product with a scheme chart has étale-local sections over the
chart through every point. -/
private theorem cechChartLocalSections {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {T0 : Scheme.{u}} {Y0 : AlgSpace.{u}}
    (T0v : (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v)
      (ofAlgSpace Y0).toSchPseudofunctor) (t : T0) :
    ∃ (U : Scheme.{u}) (e : U ⟶ T0) (_ : Etale e) (w : U), e w = t ∧
      ∃ s : yoneda.obj U ⟶ Y0.obj, s ≫ homOfStrongTrans (E0.inv ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v) =
        yoneda.map e := by
  let tMap : (schemeStack T0).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor := T0v ≫ f
  obtain ⟨R, πA, hsm, hsurj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation S a tMap
  let g : πA.U ⟶ T0 := yoneda.preimage (πA.a ≫ R.toBase)
  have : Surjective g := hsurj
  obtain ⟨y, hy⟩ := g.surjective t
  obtain ⟨U, e, he, w, hw, _, q', πY', hq', _, σ, hσ, _⟩ :=
    exists_etale_section_smoothLocus R.space R.toBase R.isAlgebraicSpace t
      ⟨πA.U, πA.a, g, (yoneda.map_preimage _).symm, hsm, y, hy⟩
  let rU : R.space.obj (op U) := (yoneda.map σ ≫ q').app (op U) (𝟙 U)
  have hrU : R.toBase.app (op U) rU = e := by
    change (yoneda.map σ ≫ q' ≫ R.toBase).app (op U) (𝟙 U) = e
    rw [hq', ← yoneda.map_comp, hσ]
    exact Category.id_comp e
  let p := (R.equiv (op U)).obj ⟨⟨rU⟩⟩
  let pSnd : (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.obj ⟨op U⟩ := p.snd
  have hpSnd : pSnd.down.as = e := hrU
  let i0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let m0 := (relativeCechAlgebraicSpaceModels hS f hf a i0).1.2
  let c0 : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨i0⟩).obj
      ⟨op U⟩ :=
    ⟨(T0v.app ⟨op U⟩).toFunctor.obj pSnd, fun _ => p.fst, Pi.isoMk fun _ => p.iso.symm⟩
  let d0 := (m0.hom.app ⟨op U⟩).toFunctor.obj c0
  let u0Iso : ((m0.inv.app ⟨op U⟩).toFunctor.obj d0).fst ≅ (T0v.app ⟨op U⟩).toFunctor.obj pSnd :=
    { hom := ((m0.unit.inv.as.app ⟨op U⟩).toNatTrans.app c0).fst
      inv := ((m0.unit.hom.as.app ⟨op U⟩).toNatTrans.app c0).fst
      hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst
        (congrArg (fun m => (m.as.app ⟨op U⟩).toNatTrans.app c0) m0.unit.inv_hom_id)
      inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst
        (congrArg (fun m => (m.as.app ⟨op U⟩).toNatTrans.app c0) m0.unit.hom_inv_id) }
  let z0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i0) T0v).obj ⟨op U⟩ :=
    ⟨d0, pSnd, u0Iso⟩
  let y0 : Y0.obj.obj (op U) := ((E0.hom.app ⟨op U⟩).toFunctor.obj z0).down.as
  refine ⟨U, e, he, w, hw, yonedaEquiv.symm y0, yonedaEquiv.injective ?_⟩
  change (homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a i0) T0v)).app (op U)
      ((yonedaEquiv.symm y0).app (op U) (𝟙 U)) = (yoneda.map e).app (op U) (𝟙 U)
  have hy0 : (yonedaEquiv.symm y0).app (op U) (𝟙 U) = y0 := yonedaEquiv.apply_symm_apply y0
  rw [hy0]
  have heid : (yoneda.map e).app (op U) (𝟙 U) = e := Category.id_comp e
  rw [heid]
  let μ := (E0.unit.hom.as.app ⟨op U⟩).toNatTrans.app z0
  exact (Discrete.eq_of_hom μ.snd).symm.trans hpSnd

/-- Base change of a kernel pair: if `Y₁` is the kernel pair of `π : Y₀ ⟶ T₀` through `g₀, g₁`,
then its pullback along `b : W ⟶ T₀` is the kernel pair of the pulled-back map to `W`. -/
private theorem kernelPairBaseChange {𝒞 : Type*} [Category 𝒞] [Limits.HasPullbacks 𝒞]
    {Y0 Y1 T0 W : 𝒞} {π : Y0 ⟶ T0} {π1 : Y1 ⟶ T0} (b : W ⟶ T0) {g0 g1 : Y1 ⟶ Y0}
    (h0 : g0 ≫ π = π1) (_h1 : g1 ≫ π = π1) (HY : IsPullback g0 g1 π π)
    (w0 : (Limits.pullback.fst π1 b ≫ g0) ≫ π = Limits.pullback.snd π1 b ≫ b)
    (w1 : (Limits.pullback.fst π1 b ≫ g1) ≫ π = Limits.pullback.snd π1 b ≫ b) :
    IsPullback (Limits.pullback.lift _ _ w0) (Limits.pullback.lift _ _ w1)
      (Limits.pullback.snd π b) (Limits.pullback.snd π b) := by
  have hP0 : IsPullback (Limits.pullback.snd π b) (Limits.pullback.fst π b) b π :=
    (IsPullback.of_hasPullback π b).flip
  have hP1 : IsPullback (Limits.pullback.snd π1 b) (Limits.pullback.fst π1 b) b π1 :=
    (IsPullback.of_hasPullback π1 b).flip
  have hA : IsPullback (Limits.pullback.lift _ _ w0) (Limits.pullback.fst π1 b)
      (Limits.pullback.fst π b) g0 := by
    refine IsPullback.of_right (h₁₂ := Limits.pullback.snd π b) (h₂₂ := π) ?_
      (Limits.pullback.lift_fst _ _ _) hP0
    rw [Limits.pullback.lift_snd, h0]
    exact hP1
  have hs := hA.paste_vert HY
  refine IsPullback.of_bot (v₂₁ := Limits.pullback.fst π b) (v₂₂ := b) (h₃₁ := π) ?_ ?_ hP0
  · rw [Limits.pullback.lift_fst, ← Limits.pullback.condition (f := π) (g := b)]
    exact hs
  · rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd]

/-- Fibrewise characterization of a face-lift map `Y1(T) → Y0(T)` induced by a morphism
`r : [1]ᵒᵖ ⟶ [0]ᵒᵖ` in the semi-simplex category. -/
private theorem cechFaceLift_iff {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {T0space Y0 Y1 : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v)
      (ofAlgSpace Y0).toSchPseudofunctor)
    (E1 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 1))) T0v)
      (ofAlgSpace Y1).toSchPseudofunctor)
    (r : Opposite.op (SemiSimplexCategory.mk 1) ⟶ Opposite.op (SemiSimplexCategory.mk 0))
    (T : Scheme.{u}) (z : Y1.obj.obj (op T)) (y : Y0.obj.obj (op T)) :
    let m0 := (relativeCechAlgebraicSpaceModels hS f hf a
      (Opposite.op (SemiSimplexCategory.mk 0))).1.2
    let m1 := (relativeCechAlgebraicSpaceModels hS f hf a
      (Opposite.op (SemiSimplexCategory.mk 1))).1.2
    let zFin1 : Fin 1 := 0
    let ρ : Fin 2 :=
      (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop zFin1
    let w1 := (E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩
    let w0 := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩
    let c1 := (m1.inv.app ⟨op T⟩).toFunctor.obj w1.fst
    let c0 := (m0.inv.app ⟨op T⟩).toFunctor.obj w0.fst
    (homOfStrongTrans (E1.inv ≫ faceLift hS f hf a r T0v ≫ E0.hom)).app (op T) z = y ↔
      ∃ (ht : w1.snd.down.as = w0.snd.down.as) (δ : c1.snd ρ ⟶ c0.snd zFin1),
        (f.app ⟨op T⟩).toFunctor.map
            (w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
              (Pseudofunctor.ofPresheaf.homMk ht) ≫ w0.iso.inv) ≫ c0.iso.hom zFin1 =
          c1.iso.hom ρ ≫ (a.map.app ⟨op T⟩).toFunctor.map δ := by
  let i0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let i1 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 1)
  let q0 := relativeCechSourceAugmentation hS f hf a i0
  let q1 := relativeCechSourceAugmentation hS f hf a i1
  let m0 := (relativeCechAlgebraicSpaceModels hS f hf a i0).1.2
  let m1 := (relativeCechAlgebraicSpaceModels hS f hf a i1).1.2
  let zFin1 : Fin 1 := 0
  have hthin : ∀ {PP : SchPseudofunctor.{u}} {Q : SchemePresheaf.{u}}
      (E : Bicategory.Equivalence PP (Pseudofunctor.ofPresheaf.{u + 1} Q))
      (T' : Scheme.{u}) {A B : PP.obj ⟨op T'⟩} (u v : A ⟶ B), u = v := by
    intro PP Q E T' A B u v
    have hu := (E.unit.hom.as.app ⟨op T'⟩).toNatTrans.naturality u
    have hv := (E.unit.hom.as.app ⟨op T'⟩).toNatTrans.naturality v
    have hmap : (E.hom.app ⟨op T'⟩).toFunctor.map u = (E.hom.app ⟨op T'⟩).toFunctor.map v :=
      Subsingleton.elim _ _
    have heq : u ≫ (E.unit.hom.as.app ⟨op T'⟩).toNatTrans.app B =
        v ≫ (E.unit.hom.as.app ⟨op T'⟩).toNatTrans.app B :=
      hu.trans ((congrArg ((E.unit.hom.as.app ⟨op T'⟩).toNatTrans.app A ≫ ·)
        (congrArg (E.inv.app ⟨op T'⟩).toFunctor.map hmap)).trans hv.symm)
    have hinv : (E.unit.hom.as.app ⟨op T'⟩).toNatTrans.app B ≫
        (E.unit.inv.as.app ⟨op T'⟩).toNatTrans.app B = 𝟙 B :=
      congrArg (fun m => (m.as.app ⟨op T'⟩).toNatTrans.app B) E.unit.hom_inv_id
    have h1 := congrArg (· ≫ (E.unit.inv.as.app ⟨op T'⟩).toNatTrans.app B) heq
    erw [Category.assoc, hinv, Category.comp_id, Category.assoc, hinv, Category.comp_id] at h1
    exact h1
  let ρfn : Fin 1 → Fin 2 :=
    fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k
  let qr := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) ρfn f a.map
  let w1 := (E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩
  let w0 := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y⟩⟩
  let c1 := (m1.inv.app ⟨op T⟩).toFunctor.obj w1.fst
  let c0 := (m0.inv.app ⟨op T⟩).toFunctor.obj w0.fst
  let qrc1 := (qr.app ⟨op T⟩).toFunctor.obj c1
  let fw1 := ((faceLift hS f hf a r T0v).app ⟨op T⟩).toFunctor.obj w1
  have hnat : ∃ κ : (⟨⟨((cechD hS f hf a).map r).hom.app (op T) w1.fst.down.as⟩⟩ :
          (ofAlgSpace ((cechD hS f hf a).obj i0)).toSchPseudofunctor.obj ⟨op T⟩) ⟶
        (m0.hom.app ⟨op T⟩).toFunctor.obj qrc1,
      ((relativeCechSourceAugmentationNaturality hS f hf a r).hom.as.app ⟨op T⟩).toNatTrans.app w1.fst =
        (q0.app ⟨op T⟩).toFunctor.map κ ≫
          ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst := by
    let κ0 := ((mapNatTransHomOfStrongTransIso (m1.inv ≫ qr ≫ m0.hom)).hom.as.app
      ⟨op T⟩).toNatTrans.app w1.fst
    refine ⟨κ0, ?_⟩
    have hgen : ∀ (eκ : ofPresheafHom ((cechD hS f hf a).map r).hom ≅ m1.inv ≫ qr ≫ m0.hom)
        (eu : 𝟙 _ ≅ m0.hom ≫ m0.inv),
        (((whiskerRightIso eκ q0 ≪≫
          associator m1.inv (qr ≫ m0.hom) q0 ≪≫
          whiskerLeftIso m1.inv (associator qr m0.hom q0) ≪≫
          whiskerLeftIso m1.inv (whiskerLeftIso qr
            ((associator m0.hom m0.inv (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (i0.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (i0.unop.len + 1)) a.map))).symm ≪≫
              whiskerRightIso eu.symm (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (i0.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (i0.unop.len + 1)) a.map)) ≪≫
              leftUnitor (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                (f ≫ relativeCechPowerDiagonal (Fin (i0.unop.len + 1)) S.toSchPseudofunctor)
                (relativeCechPowerHom (Fin (i0.unop.len + 1)) a.map)))) ≪≫
          whiskerLeftIso m1.inv (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1}
            (C := Scheme.{u}) ρfn f a.map)).hom.as.app ⟨op T⟩).toNatTrans.app w1.fst) =
          (q0.app ⟨op T⟩).toFunctor.map ((eκ.hom.as.app ⟨op T⟩).toNatTrans.app w1.fst) ≫
            ((eu.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst := by
      intro eκ eu
      dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        Iso.symm_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.whiskerRight_app, Cat.associator_hom_app, Cat.whiskerLeft_app,
        Cat.whiskerLeft_app, Cat.whiskerLeft_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.associator_inv_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.whiskerLeft_app]
      dsimp only [relativeCechLevelProjectionReindex, Pseudofunctor.StrongTrans.isoMk, Iso.refl,
        TauCeti.Stack.twoFiberProduct.fst, Limits.CategoricalPullback.π₁]
      change (q0.app ⟨op T⟩).toFunctor.map ((eκ.hom.as.app ⟨op T⟩).toNatTrans.app w1.fst) ≫
          𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ ((eu.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫ 𝟙 _) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
      erw [Category.comp_id]
      rfl
    rw [relativeCechSourceAugmentationNaturality_eq hS f hf a r]
    exact hgen _ m0.unit
  obtain ⟨κ, hκ⟩ := hnat
  have hfw : fw1.iso.hom = (q0.app ⟨op T⟩).toFunctor.map κ ≫
      ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫ w1.iso.hom := by
    have hfl := faceLiftIso_app (q0 := q0) (q1 := q1) (T0v := T0v)
      (relativeCechSourceAugmentationNaturality hS f hf a r) T w1
    exact hfl.trans (by erw [hκ]; exact Category.assoc _ _ _)
  have hu0_hl : ((m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫
      ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst = 𝟙 _ :=
    congrArg Limits.CategoricalPullback.Hom.fst
      (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app qrc1) m0.unit.hom_inv_id)
  have hu0_lh : ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫
      ((m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1).fst = 𝟙 _ :=
    congrArg Limits.CategoricalPullback.Hom.fst
      (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app qrc1) m0.unit.inv_hom_id)
  constructor
  · intro hgy
    let hy_hom : (E0.hom.app ⟨op T⟩).toFunctor.obj fw1 ⟶ ⟨⟨y⟩⟩ :=
      eqToHom (ULift.ext (Discrete.ext hgy))
    let μ : fw1 ⟶ w0 := (E0.unit.hom.as.app ⟨op T⟩).toNatTrans.app fw1 ≫
      (E0.inv.app ⟨op T⟩).toFunctor.map hy_hom
    have ht : w1.snd.down.as = w0.snd.down.as := Discrete.eq_of_hom μ.snd
    let κInv : (m0.hom.app ⟨op T⟩).toFunctor.obj qrc1 ⟶ fw1.fst :=
      eqToHom (ULift.ext (Discrete.ext (Discrete.eq_of_hom κ).symm))
    let ν : (m0.hom.app ⟨op T⟩).toFunctor.obj qrc1 ⟶ w0.fst := κInv ≫ μ.fst
    let ψ : qrc1 ⟶ c0 := (m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1 ≫
      (m0.inv.app ⟨op T⟩).toFunctor.map ν
    have hψ_fst : ψ.fst = w1.iso.hom ≫
        (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) ≫ w0.iso.inv := by
      have hκ_id : κ ≫ ν = μ.fst := Subsingleton.elim _ _
      have hμw : (q0.app ⟨op T⟩).toFunctor.map κ ≫ (q0.app ⟨op T⟩).toFunctor.map ν ≫ w0.iso.hom =
          (q0.app ⟨op T⟩).toFunctor.map κ ≫
            ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫
            w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map μ.snd := by
        erw [← Category.assoc, ← (q0.app ⟨op T⟩).toFunctor.map_comp, hκ_id, μ.w, hfw,
          Category.assoc, Category.assoc]
        rfl
      have hκ_inv_q0 : (q0.app ⟨op T⟩).toFunctor.map κInv ≫
          (q0.app ⟨op T⟩).toFunctor.map κ = 𝟙 _ := by
        erw [← (q0.app ⟨op T⟩).toFunctor.map_comp, Subsingleton.elim (κInv ≫ κ) (𝟙 _),
          (q0.app ⟨op T⟩).toFunctor.map_id]
      have hstep : (q0.app ⟨op T⟩).toFunctor.map ν ≫ w0.iso.hom =
          ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫
            w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map μ.snd := by
        have := congrArg ((q0.app ⟨op T⟩).toFunctor.map κInv ≫ ·) hμw
        erw [← Category.assoc, hκ_inv_q0, Category.id_comp] at this
        erw [← Category.assoc, hκ_inv_q0, Category.id_comp] at this
        exact this
      have hstep2 : ψ.fst ≫ w0.iso.hom = w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map μ.snd := by
        have hps : ψ.fst = ((m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫
            (q0.app ⟨op T⟩).toFunctor.map ν := rfl
        erw [hps, Category.assoc, hstep, ← Category.assoc, hu0_hl, Category.id_comp]
        rfl
      have hmsnd : μ.snd = Pseudofunctor.ofPresheaf.homMk ht := Subsingleton.elim _ _
      rw [hmsnd] at hstep2
      have h := congrArg (· ≫ w0.iso.inv) hstep2
      erw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at h
      exact h
    refine ⟨ht, ψ.snd zFin1, ?_⟩
    erw [← hψ_fst]
    exact congrFun ψ.w zFin1
  · rintro ⟨ht, δ, hδ⟩
    let γ := w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
      (Pseudofunctor.ofPresheaf.homMk ht) ≫ w0.iso.inv
    let ψ : qrc1 ⟶ c0 :=
      ⟨γ, fun (k : Fin 1) => eqToHom (congrArg (fun j : Fin 1 => c1.snd (ρfn j)) (Fin.eq_zero k)) ≫
          δ ≫ eqToHom (congrArg (fun j : Fin 1 => c0.snd j) (Fin.eq_zero k).symm), by
        funext (k : Fin 1)
        obtain rfl := Fin.eq_zero k
        change (f.app ⟨op T⟩).toFunctor.map γ ≫ c0.iso.hom zFin1 =
          c1.iso.hom (ρfn zFin1) ≫ (a.map.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun j : Fin 1 => c1.snd (ρfn j)) (Fin.eq_zero zFin1)) ≫
              δ ≫ eqToHom (congrArg (fun j : Fin 1 => c0.snd j) (Fin.eq_zero zFin1).symm))
        have heqδ : eqToHom (congrArg (fun j : Fin 1 => c1.snd (ρfn j)) (Fin.eq_zero zFin1)) ≫
            δ ≫ eqToHom (congrArg (fun j : Fin 1 => c0.snd j) (Fin.eq_zero zFin1).symm) = δ := by
          rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [heqδ]
        exact hδ⟩
    let ν : (m0.hom.app ⟨op T⟩).toFunctor.obj qrc1 ⟶ w0.fst :=
      (m0.hom.app ⟨op T⟩).toFunctor.map ψ ≫ (m0.counit.hom.as.app ⟨op T⟩).toNatTrans.app w0.fst
    have hψ_eq : (m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1 ≫
        (m0.inv.app ⟨op T⟩).toFunctor.map ν = ψ :=
      hthin (E := m0) T
        ((m0.unit.hom.as.app ⟨op T⟩).toNatTrans.app qrc1 ≫ (m0.inv.app ⟨op T⟩).toFunctor.map ν) ψ
    let τ : fw1.fst ⟶ w0.fst := κ ≫ ν
    let μ : fw1 ⟶ w0 :=
      ⟨τ, Pseudofunctor.ofPresheaf.homMk ht, by
        have hfst_eq : ((m0.inv.app ⟨op T⟩).toFunctor.map ν).fst =
            ((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫ γ := by
          have := congrArg (((m0.unit.inv.as.app ⟨op T⟩).toNatTrans.app qrc1).fst ≫ ·)
            (congrArg Limits.CategoricalPullback.Hom.fst hψ_eq)
          erw [← Category.assoc, hu0_lh, Category.id_comp] at this
          exact this
        have hmap : (q0.app ⟨op T⟩).toFunctor.map τ =
            (q0.app ⟨op T⟩).toFunctor.map κ ≫ ((m0.inv.app ⟨op T⟩).toFunctor.map ν).fst :=
          (q0.app ⟨op T⟩).toFunctor.map_comp κ ν
        have hγw : γ ≫ w0.iso.hom = w1.iso.hom ≫
            (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) := by
          dsimp only [γ]
          erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (congrArg (· ≫ w0.iso.hom) hmap).trans
          (by
            erw [Category.assoc, hfst_eq, Category.assoc, hγw, hfw, Category.assoc, Category.assoc]
            rfl)⟩
    let hy_hom : (E0.hom.app ⟨op T⟩).toFunctor.obj fw1 ⟶ ⟨⟨y⟩⟩ :=
      (E0.hom.app ⟨op T⟩).toFunctor.map μ ≫ (E0.counit.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨y⟩⟩
    exact Discrete.eq_of_hom hy_hom

/-- The degree-one two-fibre product with a chart is the kernel pair of the degree-zero one
over the chart, through the two face lifts. -/
private theorem cechFaceKernelPair {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {T0space Y0 Y1 : AlgSpace.{u}}
    (T0v : (ofAlgSpace T0space).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E0 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v)
      (ofAlgSpace Y0).toSchPseudofunctor)
    (E1 : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 1))) T0v)
      (ofAlgSpace Y1).toSchPseudofunctor) :
    IsPullback
      (homOfStrongTrans (E1.inv ≫ faceLift hS f hf a
        (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (1 : Fin 2))).op T0v ≫ E0.hom))
      (homOfStrongTrans (E1.inv ≫ faceLift hS f hf a
        (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (0 : Fin 2))).op T0v ≫ E0.hom))
      (homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v))
      (homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) T0v)) := by
  let i0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let i1 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 1)
  let q0 := relativeCechSourceAugmentation hS f hf a i0
  let q1 := relativeCechSourceAugmentation hS f hf a i1
  let face0 : i1 ⟶ i0 :=
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (1 : Fin 2))).op
  let face1 : i1 ⟶ i0 :=
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (0 : Fin 2))).op
  let g0 := homOfStrongTrans (E1.inv ≫ faceLift hS f hf a face0 T0v ≫ E0.hom)
  let g1 := homOfStrongTrans (E1.inv ≫ faceLift hS f hf a face1 T0v ≫ E0.hom)
  let π := homOfStrongTrans (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q0 T0v)
  have hw : g0 ≫ π = g1 ≫ π :=
    (faceLift_proj hS f hf a face0 T0v E0 E1).2.trans
      (faceLift_proj hS f hf a face1 T0v E0 E1).2.symm
  let m0 := (relativeCechAlgebraicSpaceModels hS f hf a i0).1.2
  let m1 := (relativeCechAlgebraicSpaceModels hS f hf a i1).1.2
  have hthin : ∀ {PP : SchPseudofunctor.{u}} {Q : SchemePresheaf.{u}}
      (E : Bicategory.Equivalence PP (Pseudofunctor.ofPresheaf.{u + 1} Q))
      (T : Scheme.{u}) {A B : PP.obj ⟨op T⟩} (u v : A ⟶ B), u = v := by
    intro PP Q E T A B u v
    have hu := (E.unit.hom.as.app ⟨op T⟩).toNatTrans.naturality u
    have hv := (E.unit.hom.as.app ⟨op T⟩).toNatTrans.naturality v
    have hmap : (E.hom.app ⟨op T⟩).toFunctor.map u = (E.hom.app ⟨op T⟩).toFunctor.map v :=
      Subsingleton.elim _ _
    have heq : u ≫ (E.unit.hom.as.app ⟨op T⟩).toNatTrans.app B =
        v ≫ (E.unit.hom.as.app ⟨op T⟩).toNatTrans.app B :=
      hu.trans ((congrArg ((E.unit.hom.as.app ⟨op T⟩).toNatTrans.app A ≫ ·)
        (congrArg (E.inv.app ⟨op T⟩).toFunctor.map hmap)).trans hv.symm)
    have hinv : (E.unit.hom.as.app ⟨op T⟩).toNatTrans.app B ≫
        (E.unit.inv.as.app ⟨op T⟩).toNatTrans.app B = 𝟙 B :=
      congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app B) E.unit.hom_inv_id
    have h1 := congrArg (· ≫ (E.unit.inv.as.app ⟨op T⟩).toNatTrans.app B) heq
    erw [Category.assoc, hinv, Category.comp_id, Category.assoc, hinv, Category.comp_id] at h1
    exact h1
  let zFin1 : Fin 1 := 0
  let i0Fin2 : Fin 2 := 0
  let i1Fin2 : Fin 2 := 1
  have hface_iff := cechFaceLift_iff hS f hf a T0v E0 E1
  -- Injectivity on T-points.
  have hinj : ∀ (T : Scheme.{u}) (z z' : Y1.obj.obj (op T)),
      g0.app (op T) z = g0.app (op T) z' → g1.app (op T) z = g1.app (op T) z' → z = z' := by
    intro T z z' hz0 hz1
    obtain ⟨ht0, δ0, hδ0⟩ := (hface_iff face0 T z (g0.app (op T) z')).1 hz0
    obtain ⟨ht0', δ0', hδ0'⟩ := (hface_iff face0 T z' (g0.app (op T) z')).1 rfl
    obtain ⟨ht1, δ1, hδ1⟩ := (hface_iff face1 T z (g1.app (op T) z')).1 hz1
    obtain ⟨ht1', δ1', hδ1'⟩ := (hface_iff face1 T z' (g1.app (op T) z')).1 rfl
    let w1 := (E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩
    let w1' := (E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z'⟩⟩
    let c1 := (m1.inv.app ⟨op T⟩).toFunctor.obj w1.fst
    let c1' := (m1.inv.app ⟨op T⟩).toFunctor.obj w1'.fst
    have ht : w1.snd.down.as = w1'.snd.down.as := ht0.trans ht0'.symm
    let γ := w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
      (Pseudofunctor.ofPresheaf.homMk ht) ≫ w1'.iso.inv
    have hidx0 : ∃ δ : c1.snd i0Fin2 ⟶ c1'.snd i0Fin2,
        (f.app ⟨op T⟩).toFunctor.map γ ≫ c1'.iso.hom i0Fin2 =
          c1.iso.hom i0Fin2 ≫ (a.map.app ⟨op T⟩).toFunctor.map δ := by
      let δ0'Inv : ((m0.inv.app ⟨op T⟩).toFunctor.obj
            ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨g0.app (op T) z'⟩⟩).fst).snd zFin1 ⟶
          c1'.snd i0Fin2 :=
        eqToHom (ULift.ext (Discrete.ext (Discrete.eq_of_hom δ0').symm))
      let δ_r : c1.snd i0Fin2 ⟶ c1'.snd i0Fin2 := δ0 ≫ δ0'Inv
      refine ⟨δ_r, ?_⟩
      let w0 := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨g0.app (op T) z'⟩⟩
      let γ0 := w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk ht0) ≫ w0.iso.inv
      let γ0' := w1'.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk ht0') ≫ w0.iso.inv
      have hγγ : γ ≫ γ0' = γ0 := by
        have hcomp : Pseudofunctor.ofPresheaf.homMk ht ≫ Pseudofunctor.ofPresheaf.homMk ht0' =
            Pseudofunctor.ofPresheaf.homMk ht0 := by
          cases Pseudofunctor.ofPresheaf.homMk ht ≫ Pseudofunctor.ofPresheaf.homMk ht0'
          cases Pseudofunctor.ofPresheaf.homMk ht0
          rfl
        simp only [γ, γ0, γ0', Category.assoc, Iso.inv_hom_id_assoc]
        erw [← (T0v.app ⟨op T⟩).toFunctor.map_comp_assoc, hcomp]
      have hδ0'Inv : (a.map.app ⟨op T⟩).toFunctor.map δ0' ≫
          (a.map.app ⟨op T⟩).toFunctor.map δ0'Inv = 𝟙 _ := by
        have hcomp : δ0' ≫ δ0'Inv = 𝟙 _ := rfl
        erw [← (a.map.app ⟨op T⟩).toFunctor.map_comp, hcomp, (a.map.app ⟨op T⟩).toFunctor.map_id]
      have hγ0'Inv : (f.app ⟨op T⟩).toFunctor.map γ0' ≫
          ((m0.inv.app ⟨op T⟩).toFunctor.obj w0.fst).iso.hom zFin1 ≫
          (a.map.app ⟨op T⟩).toFunctor.map δ0'Inv = c1'.iso.hom i0Fin2 := by
        erw [← Category.assoc, hδ0', Category.assoc, hδ0'Inv, Category.comp_id]
        rfl
      rw [← hγ0'Inv]
      erw [← Category.assoc, ← Category.assoc, ← (f.app ⟨op T⟩).toFunctor.map_comp, hγγ,
        hδ0, Category.assoc, (a.map.app ⟨op T⟩).toFunctor.map_comp]
      rfl
    have hidx1 : ∃ δ : c1.snd i1Fin2 ⟶ c1'.snd i1Fin2,
        (f.app ⟨op T⟩).toFunctor.map γ ≫ c1'.iso.hom i1Fin2 =
          c1.iso.hom i1Fin2 ≫ (a.map.app ⟨op T⟩).toFunctor.map δ := by
      let δ1'Inv : ((m0.inv.app ⟨op T⟩).toFunctor.obj
            ((E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨g1.app (op T) z'⟩⟩).fst).snd zFin1 ⟶
          c1'.snd i1Fin2 :=
        eqToHom (ULift.ext (Discrete.ext (Discrete.eq_of_hom δ1').symm))
      let δ_r : c1.snd i1Fin2 ⟶ c1'.snd i1Fin2 := δ1 ≫ δ1'Inv
      refine ⟨δ_r, ?_⟩
      let w0 := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨g1.app (op T) z'⟩⟩
      let γ1 := w1.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk ht1) ≫ w0.iso.inv
      let γ1' := w1'.iso.hom ≫ (T0v.app ⟨op T⟩).toFunctor.map
        (Pseudofunctor.ofPresheaf.homMk ht1') ≫ w0.iso.inv
      have hγγ : γ ≫ γ1' = γ1 := by
        have hcomp : Pseudofunctor.ofPresheaf.homMk ht ≫ Pseudofunctor.ofPresheaf.homMk ht1' =
            Pseudofunctor.ofPresheaf.homMk ht1 := by
          cases Pseudofunctor.ofPresheaf.homMk ht ≫ Pseudofunctor.ofPresheaf.homMk ht1'
          cases Pseudofunctor.ofPresheaf.homMk ht1
          rfl
        simp only [γ, γ1, γ1', Category.assoc, Iso.inv_hom_id_assoc]
        erw [← (T0v.app ⟨op T⟩).toFunctor.map_comp_assoc, hcomp]
      have hδ1'Inv : (a.map.app ⟨op T⟩).toFunctor.map δ1' ≫
          (a.map.app ⟨op T⟩).toFunctor.map δ1'Inv = 𝟙 _ := by
        have hcomp : δ1' ≫ δ1'Inv = 𝟙 _ := rfl
        erw [← (a.map.app ⟨op T⟩).toFunctor.map_comp, hcomp, (a.map.app ⟨op T⟩).toFunctor.map_id]
      have hγ1'Inv : (f.app ⟨op T⟩).toFunctor.map γ1' ≫
          ((m0.inv.app ⟨op T⟩).toFunctor.obj w0.fst).iso.hom zFin1 ≫
          (a.map.app ⟨op T⟩).toFunctor.map δ1'Inv = c1'.iso.hom i1Fin2 := by
        erw [← Category.assoc, hδ1', Category.assoc, hδ1'Inv, Category.comp_id]
        rfl
      rw [← hγ1'Inv]
      erw [← Category.assoc, ← Category.assoc, ← (f.app ⟨op T⟩).toFunctor.map_comp, hγγ,
        hδ1, Category.assoc, (a.map.app ⟨op T⟩).toFunctor.map_comp]
      rfl
    obtain ⟨d0m, hd0m⟩ := hidx0
    obtain ⟨d1m, hd1m⟩ := hidx1
    let ψ : c1 ⟶ c1' :=
      ⟨γ, fun (i : Fin 2) => match i with | ⟨0, _⟩ => d0m | ⟨1, _⟩ => d1m, by
        funext i
        rcases i with ⟨_ | _ | n, hn⟩
        · exact hd0m
        · exact hd1m
        · change n + 2 < 2 at hn; omega⟩
    let τ : w1.fst ⟶ w1'.fst :=
      (m1.counit.inv.as.app ⟨op T⟩).toNatTrans.app w1.fst ≫
        (m1.hom.app ⟨op T⟩).toFunctor.map ψ ≫
        (m1.counit.hom.as.app ⟨op T⟩).toNatTrans.app w1'.fst
    have hτ_eq : (m1.inv.app ⟨op T⟩).toFunctor.map τ = ψ := hthin m1 T _ _
    let μ : w1 ⟶ w1' :=
      ⟨τ, Pseudofunctor.ofPresheaf.homMk ht, by
        have hτ_fst : ((m1.inv.app ⟨op T⟩).toFunctor.map τ).fst = γ :=
          congrArg Limits.CategoricalPullback.Hom.fst hτ_eq
        change ((m1.inv.app ⟨op T⟩).toFunctor.map τ).fst ≫ w1'.iso.hom = _
        rw [hτ_fst]
        dsimp only [γ]
        erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl⟩
    let hz_hom : (⟨⟨z⟩⟩ : (ofAlgSpace Y1).toSchPseudofunctor.obj ⟨op T⟩) ⟶ ⟨⟨z'⟩⟩ :=
      (E1.counit.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨z⟩⟩ ≫
        (E1.hom.app ⟨op T⟩).toFunctor.map μ ≫
        (E1.counit.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨z'⟩⟩
    exact Discrete.eq_of_hom hz_hom
  -- Surjectivity on compatible pairs of T-points.
  have hsurj : ∀ (T : Scheme.{u}) (y0 y1 : Y0.obj.obj (op T)),
      π.app (op T) y0 = π.app (op T) y1 →
      ∃ z : Y1.obj.obj (op T), g0.app (op T) z = y0 ∧ g1.app (op T) z = y1 := by
    intro T y0 y1 hy01
    let w0 := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y0⟩⟩
    let w0' := (E0.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨y1⟩⟩
    let c0 := (m0.inv.app ⟨op T⟩).toFunctor.obj w0.fst
    let c0' := (m0.inv.app ⟨op T⟩).toFunctor.obj w0'.fst
    have ht01 : w0.snd.down.as = w0'.snd.down.as := hy01
    let α : c0.fst ≅ c0'.fst :=
      w0.iso ≪≫ (T0v.app ⟨op T⟩).toFunctor.mapIso
        (Pseudofunctor.ofPresheaf.isoMk ht01) ≪≫ w0'.iso.symm
    let c1 : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨i1⟩).obj
        ⟨op T⟩ :=
      ⟨c0.fst, fun (i : Fin 2) => match i with | ⟨0, _⟩ => c0.snd zFin1 | ⟨1, _⟩ => c0'.snd zFin1,
        Pi.isoMk fun (i : Fin 2) => match i with
          | ⟨0, _⟩ => (Pi.isoApp c0.iso zFin1)
          | ⟨1, _⟩ => (f.app ⟨op T⟩).toFunctor.mapIso α ≪≫ Pi.isoApp c0'.iso zFin1⟩
    let d1 := (m1.hom.app ⟨op T⟩).toFunctor.obj c1
    let u1Iso : ((m1.inv.app ⟨op T⟩).toFunctor.obj d1).fst ≅ c0.fst :=
      { hom := ((m1.unit.inv.as.app ⟨op T⟩).toNatTrans.app c1).fst
        inv := ((m1.unit.hom.as.app ⟨op T⟩).toNatTrans.app c1).fst
        hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst
          (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app c1) m1.unit.inv_hom_id)
        inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst
          (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app c1) m1.unit.hom_inv_id) }
    let w1Pre : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q1 T0v).obj ⟨op T⟩ :=
      ⟨d1, w0.snd, u1Iso ≪≫ w0.iso⟩
    let z : Y1.obj.obj (op T) := ((E1.hom.app ⟨op T⟩).toFunctor.obj w1Pre).down.as
    refine ⟨z, ?_, ?_⟩
    · apply (hface_iff face0 T z y0).2
      obtain ⟨κu, κu', hZ⟩ := equivUnitIso_app E1 T w1Pre z rfl
      have ht : ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).snd.down.as = w0.snd.down.as :=
        (Discrete.eq_of_hom κu').symm
      let φc : (m1.inv.app ⟨op T⟩).toFunctor.obj ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).fst ⟶ c1 :=
        (m1.inv.app ⟨op T⟩).toFunctor.map κu ≫ (m1.unit.inv.as.app ⟨op T⟩).toNatTrans.app c1
      have hφ_fst : φc.fst = ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).iso.hom ≫
          (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) ≫ w0.iso.inv := by
        have hκ' : κu' ≫ Pseudofunctor.ofPresheaf.homMk ht = 𝟙 _ := Subsingleton.elim _ _
        rw [hZ]
        change ((m1.inv.app ⟨op T⟩).toFunctor.map κu).fst ≫ u1Iso.hom = _
        have hcomp : (T0v.app ⟨op T⟩).toFunctor.map κu' ≫
            (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) = 𝟙 _ := by
          erw [← (T0v.app ⟨op T⟩).toFunctor.map_comp, hκ', (T0v.app ⟨op T⟩).toFunctor.map_id]
        simp only [w1Pre, Category.assoc]
        erw [reassoc_of% hcomp, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rfl
      refine ⟨ht, φc.snd i0Fin2, ?_⟩
      erw [← hφ_fst]
      exact congrFun φc.w i0Fin2
    · apply (hface_iff face1 T z y1).2
      obtain ⟨κu, κu', hZ⟩ := equivUnitIso_app E1 T w1Pre z rfl
      have ht : ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).snd.down.as = w0'.snd.down.as :=
        (Discrete.eq_of_hom κu').symm.trans ht01
      let φc : (m1.inv.app ⟨op T⟩).toFunctor.obj ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).fst ⟶ c1 :=
        (m1.inv.app ⟨op T⟩).toFunctor.map κu ≫ (m1.unit.inv.as.app ⟨op T⟩).toNatTrans.app c1
      have hφ_fst : φc.fst ≫ α.hom = ((E1.inv.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩).iso.hom ≫
          (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) ≫ w0'.iso.inv := by
        have hκ' : κu' ≫ Pseudofunctor.ofPresheaf.homMk ht = Pseudofunctor.ofPresheaf.homMk ht01 :=
          Subsingleton.elim _ _
        rw [hZ]
        change (((m1.inv.app ⟨op T⟩).toFunctor.map κu).fst ≫ u1Iso.hom) ≫ α.hom = _
        have hcomp : (T0v.app ⟨op T⟩).toFunctor.map κu' ≫
            (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht) =
            (T0v.app ⟨op T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk ht01) := by
          erw [← (T0v.app ⟨op T⟩).toFunctor.map_comp, hκ']
        dsimp only [w1Pre, α]
        simp only [Category.assoc]
        erw [reassoc_of% hcomp]
        exact congrArg (((m1.inv.app ⟨op T⟩).toFunctor.map κu).fst ≫ ·)
          (Category.assoc _ _ _).symm
      refine ⟨ht, φc.snd i1Fin2, ?_⟩
      erw [← hφ_fst, Functor.map_comp, Category.assoc]
      exact congrFun φc.w i1Fin2
  -- Assemble the pullback cone limit pointwise from `hw`, `hinj`, and `hsurj`.
  clear hthin hface_iff m0 m1 zFin1 i0Fin2 i1Fin2
  have hisPb : ∀ {F0 F1 F2 : Scheme.{u}ᵒᵖ ⥤ Type u}
      (a0 a1 : F1 ⟶ F0) (b : F0 ⟶ F2) (hab : a0 ≫ b = a1 ≫ b)
      (_hi : ∀ (R : Scheme.{u}ᵒᵖ) (z z' : F1.obj R),
        a0.app R z = a0.app R z' → a1.app R z = a1.app R z' → z = z')
      (_hs : ∀ (R : Scheme.{u}ᵒᵖ) (y0 y1 : F0.obj R),
        b.app R y0 = b.app R y1 → ∃ z : F1.obj R, a0.app R z = y0 ∧ a1.app R z = y1),
      IsPullback a0 a1 b b := by
    intro F0 F1 F2 a0 a1 b hab hi hs
    let lift (s : Limits.PullbackCone b b) (R : Scheme.{u}ᵒᵖ) (p : s.pt.obj R) : F1.obj R :=
      (hs R (s.fst.app R p) (s.snd.app R p)
        (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition R) p)).choose
    have hlift (s : Limits.PullbackCone b b) (R : Scheme.{u}ᵒᵖ) (p : s.pt.obj R) :
        a0.app R (lift s R p) = s.fst.app R p ∧ a1.app R (lift s R p) = s.snd.app R p :=
      (hs R (s.fst.app R p) (s.snd.app R p)
        (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition R) p)).choose_spec
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk a0 a1 hab) ?_
    refine Limits.PullbackCone.IsLimit.mk hab
      (fun s =>
        { app := fun R => TypeCat.ofHom (lift s R)
          naturality := fun R R' u => by
            ext p
            apply hi R'
            · exact ((NatTrans.naturality_apply a0 u (lift s R p)).trans
                ((congrArg (F0.map u) (hlift s R p).1).trans
                  ((NatTrans.naturality_apply s.fst u p).symm.trans
                    (hlift s R' (s.pt.map u p)).1.symm))).symm
            · exact ((NatTrans.naturality_apply a1 u (lift s R p)).trans
                ((congrArg (F0.map u) (hlift s R p).2).trans
                  ((NatTrans.naturality_apply s.snd u p).symm.trans
                    (hlift s R' (s.pt.map u p)).2.symm))).symm })
      (fun s => by ext R p; exact (hlift s R p).1)
      (fun s => by ext R p; exact (hlift s R p).2)
      (fun s m hm0 hm1 => by
        ext R p
        apply hi R
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm0 R) p).trans (hlift s R p).1.symm
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm1 R) p).trans (hlift s R p).2.symm)
  exact hisPb g0 g1 π hw (fun R => hinj R.unop) (fun R => hsurj R.unop)

/-- Étale locally on a test object, the degree-zero lift has a section, every lift
factors through a vertex, and the two degree-one maps, which lie over the first and the second
vertex, give its kernel pair. -/
theorem relativeCechSplitLifts_vertices
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (_hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := relativeCechEtalePullbackRepresentable hS f hf a
    ∃ T : Sieve V, T ∈ etaleTopology X.toSchPseudofunctor V ∧
      ∀ ⦃W⦄ (j : W ⟶ V), T j →
      ∃ (U E : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
          (d₀ d₁ : E ⟶ U) (σ : W.V ⟶ U.obj.left),
        U.obj.right.unop.len = 0 ∧ E.obj.right.unop.len = 1 ∧
        (∀ (C : SimplicialSpaceEtaleSite D) (l : (P W).obj (op C)),
          ∃ k : C ⟶ U, (P W).map k.op p = l) ∧
        (P W).map d₀.op p = (P W).map d₁.op p ∧
        IsPullback d₀.hom.left d₁.hom.left p.liftedMap p.liftedMap ∧
        σ ≫ p.liftedMap = 𝟙 W.V ∧
        (∀ i, (SemiSimplexCategory.homEquiv d₀.hom.right.unop i).val = 0) ∧
        (∀ i, (SemiSimplexCategory.homEquiv d₁.hom.right.unop i).val = 1) := by
  intro D P
  -- Arrows in the small étale site are étale on underlying algebraic spaces.
  have harrow : ∀ {W W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (j : W ⟶ W'),
      IsEtaleSpaceHom j.φ :=
    fun {W W'} j => isEtaleSpaceHom_of_stackMaps_repEtale j.φ _ _ j.iso W.isEtale W'.isEtale
  -- A scheme atlas of `V`, as a scheme étale object over `X` mapping to `V`.
  obtain ⟨T0, a0, ha0⟩ := V.V.property.exists_etaleAtlas
  let φ0 : AlgSpace.ofScheme.obj T0 ⟶ V.V := ObjectProperty.homMk a0
  have hφ0 : IsEtaleSpaceHom φ0 := isEtaleSpaceHom_of_etaleAtlas φ0 ha0
  let T0obj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj T0,
      (CategoryTheory.Pseudofunctor.ofPresheafMap φ0.hom ≫
        (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
          (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hφ0) V.isEtale⟩
  let tV : T0obj ⟶ V := (⟨φ0, Iso.refl _⟩ : EtaleSiteHom T0obj V)
  -- The degree-zero base change of the scheme atlas object, as an algebraic space.
  let i0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let q0 := relativeCechSourceAugmentation hS f hf a i0
  have hg0 : IsRepresentableWith (fun _ _ _ => True) T0obj.v := by
    refine ⟨T0obj.isEtale.1, T0obj.isEtale.2.1, fun T t => ?_⟩
    obtain ⟨R, _hR⟩ := T0obj.isEtale.2.2 T t
    exact ⟨R, trivial⟩
  obtain ⟨Y0, ⟨E0⟩⟩ := algSpaceSchemeTwoFibreProduct X _hX.isAlgebraicStack q0 T0obj.v
    (fun _ _ _ => True) hg0
  let projD : Y0 ⟶ D.obj i0 :=
    ObjectProperty.homMk (homOfStrongTrans
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst q0 T0obj.v))
  let projW : Y0 ⟶ AlgSpace.ofScheme.obj T0 :=
    ObjectProperty.homMk (homOfStrongTrans
      (E0.inv ≫ TauCeti.Stack.twoFiberProduct.snd q0 T0obj.v))
  -- The degree-one base change of the scheme atlas object, as an algebraic space.
  let i1 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 1)
  let q1 := relativeCechSourceAugmentation hS f hf a i1
  obtain ⟨Y1, ⟨E1⟩⟩ := algSpaceSchemeTwoFibreProduct X _hX.isAlgebraicStack q1 T0obj.v
    (fun _ _ _ => True) hg0
  let projD1 : Y1 ⟶ D.obj i1 :=
    ObjectProperty.homMk (homOfStrongTrans
      (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst q1 T0obj.v))
  let projW1 : Y1 ⟶ AlgSpace.ofScheme.obj T0 :=
    ObjectProperty.homMk (homOfStrongTrans
      (E1.inv ≫ TauCeti.Stack.twoFiberProduct.snd q1 T0obj.v))
  -- The two face inclusions `⟦0⟧ₛ ⟶ ⟦1⟧ₛ`, as arrows `i1 ⟶ i0` in the opposite category.
  -- `δ 1` picks vertex `0`; `δ 0` picks vertex `1`.
  let face0 : i1 ⟶ i0 :=
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (1 : Fin 2))).op
  let face1 : i1 ⟶ i0 :=
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb (0 : Fin 2))).op
  -- The covering sieve: arrows factoring through the scheme atlas at which the
  -- degree-zero base change has a section over the atlas.
  let T : Sieve V :=
    { arrows := fun {W} j => ∃ (b : W ⟶ T0obj) (s : W.V ⟶ Y0),
        b.φ ≫ φ0 = j.φ ∧ s.hom ≫ projW.hom = b.φ.hom
      downward_closed := by
        intro Y Z j' hj f
        obtain ⟨b, s, hb, hs⟩ := hj
        refine ⟨f ≫ b, f.φ ≫ s, ?_, ?_⟩
        · show (f.φ ≫ b.φ) ≫ φ0 = f.φ ≫ j'.φ
          rw [Category.assoc, hb]
        · show f.φ.hom ≫ s.hom ≫ projW.hom = f.φ.hom ≫ b.φ.hom
          rw [hs] }
  have hTcov : T ∈ etaleTopology X.toSchPseudofunctor V := by
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W j hj
      obtain ⟨b, s, hb, hs⟩ := hj
      rw [← hb]
      exact isEtaleSpaceHom_comp _ _ (harrow b) hφ0
    · intro x
      obtain ⟨t, ht⟩ := etaleAtlas_points_surjective a0 ha0 x
      obtain ⟨Usch, e, he, w, hw, sec, hsec⟩ :=
        cechChartLocalSections hS f hf a T0obj.v E0 t
      let ψ : AlgSpace.ofScheme.obj Usch ⟶ AlgSpace.ofScheme.obj T0 :=
        ObjectProperty.homMk (yoneda.map e)
      have hψ : IsEtaleSpaceHom ψ :=
        (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _
          (MorphismProperty.relative_map (P := @Etale) (F := yoneda) he))
      let Wobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj Usch,
          (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.hom ≫
            (T0obj.v : (ofAlgSpace T0obj.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
              (ofAlgSpace (AlgSpace.ofScheme.obj Usch)).toSchPseudofunctor ⟶
                X.toSchPseudofunctor),
          compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hψ) T0obj.isEtale⟩
      let bW : Wobj ⟶ T0obj := (⟨ψ, Iso.refl _⟩ : EtaleSiteHom Wobj T0obj)
      refine ⟨Wobj, bW ≫ tV, ⟨bW, ObjectProperty.homMk sec, rfl, hsec⟩, schemePoint Usch w, ?_⟩
      change Points.map (yoneda.map e ≫ a0) (schemePoint Usch w) = x
      rw [pointsMap_comp, schemePoint_map, hw]
      exact ht
  refine ⟨T, hTcov, ?_⟩
  intro W j hj
  obtain ⟨b, sW, hb, hsW⟩ := hj
  have hUW0 : IsAlgebraicSpace (Limits.pullback projW.hom b.φ.hom) :=
    isAlgebraicSpace_pullback projW.hom b.φ.hom Y0.property W.V.property
      (AlgSpace.ofScheme.obj T0).property
  have hUW1 : IsAlgebraicSpace (Limits.pullback projW1.hom b.φ.hom) :=
    isAlgebraicSpace_pullback projW1.hom b.φ.hom Y1.property W.V.property
      (AlgSpace.ofScheme.obj T0).property
  have hprojD : IsEtaleSpaceHom projD := by
    have hfst : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0obj.v) :=
      isRepresentableEtale_twoFiberProduct_fst T0obj.isEtale
        (fun S => (ofAlgSpace (D.obj i0)).isGroupoid S) q0
    have hm : IsRepresentableWith (HoldsViaSome @Etale)
        (E0.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q0 T0obj.v) :=
      IsRepresentableWith.comp_equivalence E0.symm hfst
    rw [isEtaleSpaceHom_iff]
    exact isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso _).symm hm
  have hprojD1 : IsEtaleSpaceHom projD1 := by
    have hfst : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0obj.v) :=
      isRepresentableEtale_twoFiberProduct_fst T0obj.isEtale
        (fun S => (ofAlgSpace (D.obj i1)).isGroupoid S) q1
    have hm : IsRepresentableWith (HoldsViaSome @Etale)
        (E1.inv ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q1 T0obj.v) :=
      IsRepresentableWith.comp_equivalence E1.symm hfst
    rw [isEtaleSpaceHom_iff]
    exact isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso _).symm hm
  have hfstU : IsEtaleSpaceHom
      (ObjectProperty.homMk (Limits.pullback.fst projW.hom b.φ.hom) :
        (⟨_, hUW0⟩ : AlgSpace.{u}) ⟶ Y0) :=
    isEtaleSpaceHom_of_isPullback_fst _ _ _ _
      (IsPullback.of_hasPullback _ _) (harrow b)
  have hfstE : IsEtaleSpaceHom
      (ObjectProperty.homMk (Limits.pullback.fst projW1.hom b.φ.hom) :
        (⟨_, hUW1⟩ : AlgSpace.{u}) ⟶ Y1) :=
    isEtaleSpaceHom_of_isPullback_fst _ _ _ _
      (IsPullback.of_hasPullback _ _) (harrow b)
  have hp0 := isEtaleSpaceHom_comp _ _ hfstU hprojD
  have hp1 := isEtaleSpaceHom_comp _ _ hfstE hprojD1
  let U := pbChart hS f hf a i0 T0obj.v E0 b.φ.hom hUW0 hp0
  let E := pbChart hS f hf a i1 T0obj.v E1 b.φ.hom hUW1 hp1
  let p := pbLift hS f hf a i0 T0obj.v E0 b.φ.hom b.iso hUW0 hp0
  let dd0 := faceArrow hS f hf a face0 T0obj.v E0 E1 b.φ.hom hUW0 hp0 hUW1 hp1
  let dd1 := faceArrow hS f hf a face1 T0obj.v E0 E1 b.φ.hom hUW0 hp0 hUW1 hp1
  let σU : W.V ⟶ (⟨Limits.pullback projW.hom b.φ.hom, hUW0⟩ : AlgSpace.{u}) :=
    ObjectProperty.homMk
    (Limits.pullback.lift (f := projW.hom) (g := b.φ.hom) sW.hom
      (𝟙 W.V.obj) (by rw [hsW, Category.id_comp]))
  refine ⟨U, E, p, dd0, dd1, σU, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C l
    exact factorArrow hS f hf a l T0obj.v E0 b.φ.hom b.iso hUW0 hp0
  · exact (faceRestrict hS f hf a face0 T0obj.v E0 E1 b.φ.hom b.iso hUW0 hp0 hUW1 hp1).trans
      (faceRestrict hS f hf a face1 T0obj.v E0 E1 b.φ.hom b.iso hUW0 hp0 hUW1 hp1).symm
  · have HY := cechFaceKernelPair hS f hf a T0obj.v E0 E1
    have hface0 := (faceLift_proj hS f hf a face0 T0obj.v E0 E1).2
    have hface1 := (faceLift_proj hS f hf a face1 T0obj.v E0 E1).2
    refine IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ ?_) ?_
    · exact (kernelPairBaseChange b.φ.hom hface0 hface1 HY _ _).w
    · exact kernelPairBaseChange b.φ.hom hface0 hface1 HY _ _
  · apply ObjectProperty.hom_ext
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd projW.hom b.φ.hom = 𝟙 W.V.obj
    exact Limits.pullback.lift_snd _ _ _
  · intro i
    refine (congrArg (fun e => (e i).val) (SemiSimplexCategory.homEquiv.apply_symm_apply
      (Fin.succAboveOrderEmb (1 : Fin 2)))).trans ?_
    exact congrArg (fun j : Fin 1 => (Fin.succAboveOrderEmb (1 : Fin 2) j).val)
      (Subsingleton.elim (α := Fin 1) i 0)
  · intro i
    refine (congrArg (fun e => (e i).val) (SemiSimplexCategory.homEquiv.apply_symm_apply
      (Fin.succAboveOrderEmb (0 : Fin 2)))).trans ?_
    exact congrArg (fun j : Fin 1 => (Fin.succAboveOrderEmb (0 : Fin 2) j).val)
      (Subsingleton.elim (α := Fin 1) i 0)

/-- Étale locally on a test object, the degree-zero lift has a section, every lift
factors through a vertex, and the two degree-one maps give its kernel pair. -/
@[blueprint "relative_cech_split_lifts"]
theorem relativeCechSplitLifts
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let P := relativeCechEtalePullbackRepresentable hS f hf a
    ∃ T : Sieve V, T ∈ etaleTopology X.toSchPseudofunctor V ∧
      ∀ ⦃W⦄ (j : W ⟶ V), T j →
      ∃ (U E : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
          (d₀ d₁ : E ⟶ U) (σ : W.V ⟶ U.obj.left),
        U.obj.right.unop.len = 0 ∧ E.obj.right.unop.len = 1 ∧
        (∀ (C : SimplicialSpaceEtaleSite D) (l : (P W).obj (op C)),
          ∃ k : C ⟶ U, (P W).map k.op p = l) ∧
        (P W).map d₀.op p = (P W).map d₁.op p ∧
        IsPullback d₀.hom.left d₁.hom.left p.liftedMap p.liftedMap ∧
        σ ≫ p.liftedMap = 𝟙 W.V := by
  intro D P
  obtain ⟨T, hT, h⟩ := relativeCechSplitLifts_vertices hS f hf a hX V
  refine ⟨T, hT, fun W j hj => ?_⟩
  obtain ⟨U, E, p, d₀, d₁, σ, h₁, h₂, h₃, h₄, h₅, h₆, -, -⟩ := h j hj
  exact ⟨U, E, p, d₀, d₁, σ, h₁, h₂, h₃, h₄, h₅, h₆⟩

end HodgeAtoms.Stack
