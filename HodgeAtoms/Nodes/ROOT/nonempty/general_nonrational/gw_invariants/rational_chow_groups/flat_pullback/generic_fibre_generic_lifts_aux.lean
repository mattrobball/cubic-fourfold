module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import TauCeti.Topology.Spectral.Quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Hironaka.Scheme.Smooth.EtaleCover
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

theorem aux_hchart_str {B : Scheme.{u}} : ∀ {𝒳 : StackOver B} {T S : Scheme.{u}}
    (c : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (m : S ⟶ T),
    𝒳.str (((HodgeAtoms.schemeStackMap m).vcomp c).app (.mk (op S)) |>.toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
      m ≫ 𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
  intro 𝒳 T S c m
  have hnat := (Cat.Hom.toNatIso (c.naturality m.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have hobj : ((𝒳.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj
        ((c.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) ≅
      (((HodgeAtoms.schemeStackMap m).vcomp c).app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) := by
    refine hnat.symm ≪≫ (c.app (.mk (op S))).toFunctor.mapIso ?_
    rw [HodgeAtoms.schemeStackMap_def]
    exact eqToIso (congrArg (fun g : S ⟶ T => (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩))
      ((Category.comp_id m).trans (Category.id_comp m).symm))
  have h1 := StacksBridge.mrStr_eq_of_hom 𝒳 hobj.hom
  have h2 := StacksBridge.str_pullback 𝒳 m ((c.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  exact h1.symm.trans h2

theorem aux_hrep_eq : ∀ {𝒳 : StackInGroupoids.{u}} {T : Scheme.{u}}
    (c : StackInGroupoids.Hom (schemeStack T) 𝒳) (t : T),
    dmFiniteTypeProperStacks.pointOfScheme 𝒳 T c t =
      (show dmFiniteTypeProperStacks.points 𝒳 from Quot.mk _
        ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (𝒳.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj
            ((c.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩) := by
  intro 𝒳 T c t
  rw [show dmFiniteTypeProperStacks.pointOfScheme 𝒳 T c t =
      StackPoints.ofScheme c t from rfl,
    StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]

theorem aux_hφ_gen : ∀ {𝒳 𝒴 : StackInGroupoids.{u}} (d : StackInGroupoids.Hom 𝒳 𝒴)
    (φ : dmFiniteTypeProperStacks.points 𝒳 → dmFiniteTypeProperStacks.points 𝒴)
    (hφ : ∀ a : StackFieldPoint 𝒳.toSchPseudofunctor,
      φ (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points 𝒴 from Quot.mk _
          ⟨a.S, a.isSpecOfField, (d.app (.mk (op a.S))).toFunctor.obj a.x⟩))
    {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) 𝒳) (s : T),
    φ (dmFiniteTypeProperStacks.pointOfScheme 𝒳 T c s) =
      dmFiniteTypeProperStacks.pointOfScheme 𝒴 T (c.vcomp d) s := by
  intro 𝒳 𝒴 d φ hφ T c s
  have h1 := hφ ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    (𝒳.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
      ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩
  refine h1.trans ?_
  refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (𝒴.toSchPseudofunctor.mapId
      (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
    (Cat.Hom.toNatIso (d.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
    (Cat.Hom.toNatIso (𝒴.toSchPseudofunctor.mapId
      (.mk (op (Spec (T.residueField s)))))).symm.app _

theorem aux_hstr_of_point_eq {B : Scheme.{u}} : ∀ {𝒳 : StackOver B} {T T' : Scheme.{u}}
    (c : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (t : T)
    (c' : StackInGroupoids.Hom (schemeStack T') 𝒳.X) (t' : T'),
    dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T c t =
      dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T' c' t' →
    (𝒳.str ((c.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) t =
      (𝒳.str ((c'.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))) t' := by
  intro 𝒳 T T' c t c' t' h
  rw [aux_hrep_eq c t, aux_hrep_eq c' t'] at h
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp h
  have e1 := StacksBridge.str_pullback 𝒳 i ((𝒳.X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj
    ((c.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
  have e2 := StacksBridge.str_pullback 𝒳 (T.fromSpecResidueField t) ((c.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have e3 := StacksBridge.str_pullback 𝒳 j ((𝒳.X.toSchPseudofunctor.map (T'.fromSpecResidueField t').op.toLoc).toFunctor.obj
    ((c'.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)))
  have e4 := StacksBridge.str_pullback 𝒳 (T'.fromSpecResidueField t') ((c'.app (.mk (op T'))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))
  have hm : i ≫ T.fromSpecResidueField t ≫ 𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      j ≫ T'.fromSpecResidueField t' ≫ 𝒳.str ((c'.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)) := by
    rw [← e2, ← e1, StacksBridge.mrStr_eq_of_hom 𝒳 e.hom, e3, e4]
  obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
  have hl := congrArg (fun (g : L ⟶ B) => g l) hm
  simpa [Scheme.Hom.comp_apply] using hl

theorem aux_hofScheme_pointTrans : ∀ {𝒳 : StackInGroupoids.{u}} {S : Scheme.{u}}
    (hS : IsSpecOfField S) (x : 𝒳.toSchPseudofunctor.obj (.mk (op S))) (s : S),
    StackPoints.ofScheme (pointTrans 𝒳.toSchPseudofunctor S x) s =
      (show dmFiniteTypeProperStacks.points 𝒳 from Quot.mk _ ⟨S, hS, x⟩) := by
  intro 𝒳 S hS x s
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  refine Quot.sound ⟨Spec (S.residueField s),
    ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (𝒳.toSchPseudofunctor.mapId
      (.mk (op (Spec (S.residueField s)))))).app _ ≪≫
    (𝒳.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (𝒳.toSchPseudofunctor.mapId (.mk (op S)))).app x)

theorem aux_hpid_inj : ∀ {U : Scheme.{u}} {x y : U},
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y →
    x = y := by
  intro U x y h
  change dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x =
    dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) U
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y at h
  rw [aux_hrep_eq, aux_hrep_eq] at h
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp h
  have hmorph : i ≫ U.fromSpecResidueField x = j ≫ U.fromSpecResidueField y := by
    have hobj := Discrete.eq_of_hom e.hom
    change i ≫ (U.fromSpecResidueField x ≫ 𝟙 U) = j ≫ (U.fromSpecResidueField y ≫ 𝟙 U) at hobj
    rw [Category.comp_id (U.fromSpecResidueField x), Category.comp_id (U.fromSpecResidueField y)] at hobj
    exact hobj
  obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
  have hl := congrArg (fun (g : L ⟶ U) => g l) hmorph
  simpa [Scheme.Hom.comp_apply] using hl

theorem aux_hrep_surj_schemeStackMap : ∀ {W U : Scheme.{u}} (φ : W ⟶ U), Surjective φ →
    IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap φ) := by
  intro W U φ hφ_surj
  have hgpd : ∀ W : Scheme.{u}, IsGroupoidValued (schemeStack W).toSchPseudofunctor :=
    fun W T => inferInstance
  refine ⟨hgpd W, hgpd U, fun T t => ?_⟩
  let g : T ⟶ U := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hφ_hom : homOfStrongTrans (schemeStackMap φ) = yoneda.map φ := by
    ext b x
    rfl
  have hp : IsPullback (yoneda.map (Limits.pullback.fst φ g))
      (yoneda.map (Limits.pullback.snd φ g))
      (homOfStrongTrans (schemeStackMap φ)) (homOfStrongTrans t) := by
    rw [hφ_hom, ← hg]
    exact (IsPullback.of_hasPullback φ g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := Spaces.AlgSpace.ofScheme.obj W) (Y := Spaces.AlgSpace.ofScheme.obj U)
    (m := schemeStackMap φ) (t := t)
    (Spaces.IsAlgebraicSpace.yoneda_obj (Limits.pullback φ g)) hp
  let e : yoneda.obj (Limits.pullback φ g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback φ g, e.hom, (Spaces.EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd φ g) := by
    rw [htoBase]
    simp [π, e]
  change Surjective (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  rw [AlgebraicGeometry.surjective_iff]
  intro t
  obtain ⟨w, hw⟩ := (AlgebraicGeometry.surjective_iff φ).mp hφ_surj (g t)
  obtain ⟨q, -, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ) (g := g) w t hw
  exact ⟨q, hq⟩

end HodgeAtoms.Stack
