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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_fibre_generic_lifts_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_fibre_generic_lifts_spectral

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Étale presentation with generic lifts (for a finite-type Deligne-Mumford stack `X` and an
arbitrary stack in groupoids `Y`): over an arbitrary field point of `V` (given by a field point)
the scheme-theoretic inverse image admits an étale morphism from a quasi-compact scheme of finite
type over a Noetherian base. Every field point whose `X`-component is the generic point of a
reduced irreducible component of the inverse image, witnessed by a scheme point of that component,
and whose `V`-component has the same class as the given field point, lifts to a generic point of an
irreducible component of the presenting scheme. -/
@[blueprint "dm_stack_inverse_image_generic_fibre_generic_lifts"]
theorem inverse_image_generic_fibre_generic_lifts
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (L₀ : Scheme.{u}) (hL₀ : IsSpecOfField L₀)
    (y : V.W.toStack.toSchPseudofunctor.obj (.mk (op L₀))) :
    ∃ (B₀ : Scheme.{u}) (_ : IsNoetherian B₀) (S : Scheme.{u}) (q : S ⟶ B₀)
      (p : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left)),
      LocallyOfFiniteType q ∧ QuasiCompact q ∧
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        ∀ (L : Scheme.{u}) (hL : IsSpecOfField L)
          (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left).obj
            (.mk (op L))),
          (∃ (Z : IntegralClosedSubstack X), IsInverseImageComponent f V Z ∧
            ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ ∧
              dmFiniteTypeProperStacks.pointOfScheme X.X T
                (t.vcomp (Z.W.inclusionOver X).left) x =
              (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨L, hL, w.fst⟩)) →
          (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨L, hL, w.snd⟩) =
            (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨L₀, hL₀, y⟩) →
          ∃ (a : S), (∃ C ∈ irreducibleComponents S, closure ({a} : Set S) = C) ∧
            dmFiniteTypeProperStacks.pointOfScheme X.X S
              (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a =
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨L, hL, w.fst⟩) := by
  classical
  -- Field schemes have a unique point.
  obtain ⟨l₀⟩ := (isSpecOfField_subsingleton hL₀).2
  -- The base point of `y` and a Noetherian affine neighbourhood `B₀`.
  let m_y : L₀ ⟶ B := (V.W.toStackOver Y).str y
  let b0 : B := m_y l₀
  obtain ⟨_, ⟨B0open, hB0aff, rfl⟩, hb0mem, _⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b0) isOpen_univ
  let B0o : B.affineOpens := ⟨B0open, hB0aff⟩
  let B0 : Scheme.{u} := B0o.1.toScheme
  let ιB0 : B0 ⟶ B := B0o.1.ι
  have hb0B0 : b0 ∈ Set.range ιB0 := ⟨⟨b0, hb0mem⟩, rfl⟩
  have hB0noeth : IsNoetherian B0 := by
    have : IsLocallyNoetherian B0 := inferInstanceAs (IsLocallyNoetherian B0o.1.toScheme)
    have : CompactSpace B0 := by
      haveI : IsAffine (Scheme.Opens.toScheme B0o.1) := B0o.2
      exact Scheme.compactSpace_of_isAffine _
    exact AlgebraicGeometry.IsNoetherian.mk
  haveI : IsNoetherian B0 := hB0noeth
  -- Structure-map helpers.
  -- Point-of-scheme representatives and compatibility with points maps.
  -- The inverse image stack `P`, its DM and finite-type properties.
  let P : StackOver B := StackOver.twoFibreProduct f (V.W.inclusionOver Y)
  have hYdm : IsDeligneMumford Y.X := V.isDeligneMumford
  have hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y := V.isSeparated
  have hYft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y := V.isFiniteType
  have hVprops := closedSubstack_inherits_stack_properties Y V
  have hVdm : IsDeligneMumford V.W.toStack := hVprops.1
  have hVft : dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y) := hVprops.2.2
  have hPdm : IsDeligneMumford P.X :=
    dmStackFibreProduct_isDeligneMumford f.left (V.W.inclusionOver Y).left hX.1 hYdm hVdm
  have hPft : dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨hPdm.isAlgebraicStack,
      twoFibreProduct_existsFiniteAtlas f (V.W.inclusionOver Y) hYdm hYsep hX.2 hVft⟩
  obtain ⟨φfst, hφfst_cont, hφfst_mk⟩ := exists_continuous_points_map_mk
    (show StackInGroupoids.Hom (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
  obtain ⟨fbar, hfbar_cont, hfbar_mk⟩ := exists_continuous_points_map_mk f.left
  obtain ⟨φsnd, hφsnd_cont, hφsnd_mk⟩ := exists_continuous_points_map_mk
    (show StackInGroupoids.Hom (twoFibreProductStack f.left (V.W.inclusionOver Y).left) V.W.toStack from
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left (V.W.inclusionOver Y).left)
  obtain ⟨ιV, hιV_emb, hιV_mk⟩ := V.W.exists_isClosedEmbedding_points
  have hV_mem : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Set.range ιV →
        V.W.objects.prop ⟨op a.S⟩ a.x := by
    rintro a ⟨q, hq⟩
    obtain ⟨⟨S_q, hS_q, y_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    rw [hιV_mk ⟨S_q, hS_q, y_q⟩] at hq
    obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := stackPoints_exact.mp hq.symm
    have hiso := V.W.isClosedUnderIsomorphisms
    let PV : Y.X.toSchPseudofunctor.ObjectProperty := V.W.objects
    haveI : PV.IsClosedUnderMapObj := V.W.isClosedUnderMapObj
    have hvL : V.W.objects.prop ⟨op L⟩ ((Y.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj a.x) := by
      have h1 : V.W.objects.prop ⟨op L⟩ ((Y.X.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q.obj) :=
        ((V.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj y_q).property
      have := hiso.isClosedUnderIsomorphisms ⟨op L⟩
      exact (PV.prop ⟨op L⟩).prop_of_iso eL.symm h1
    let qS : StackInGroupoids.Hom (schemeStack a.S) Y.X :=
      pointTrans Y.X.toSchPseudofunctor a.S a.x
    obtain ⟨_, _, hrep⟩ := V.W.isClosedImmersion
    obtain ⟨R, hR⟩ := hrep a.S qS
    have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
    let g_id : yoneda.obj a.S ⟶ yoneda.obj a.S := 𝟙 _
    let Z_S : Scheme.{u} := hrepBase.pullback g_id
    let iZ_S : Z_S ⟶ a.S := hrepBase.snd g_id
    have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map iZ_S) R.toBase g_id :=
      hrepBase.isPullback g_id
    have hiZ_S : AlgebraicGeometry.IsClosedImmersion iZ_S :=
      hR.property g_id (hrepBase.fst g_id) iZ_S hpb
    have : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
    let eR : yoneda.obj Z_S ≅ R.space := asIso (hrepBase.fst g_id)
    have heR : eR.hom ≫ R.toBase = yoneda.map iZ_S := by
      simpa [eR, g_id] using hpb.w
    have hsurj : Surjective iZ_S := by
      refine ⟨fun u => ?_⟩
      let g_obj : (schemeStack a.S).toSchPseudofunctor.obj ⟨op L⟩ :=
        show ULift.{u + 1} (Discrete (L ⟶ a.S)) from ⟨⟨iL⟩⟩
      let c : Limits.CategoricalPullback (PV.ι.app ⟨op L⟩).toFunctor (qS.app ⟨op L⟩).toFunctor :=
        { fst := ⟨(qS.app ⟨op L⟩).toFunctor.obj g_obj, hvL⟩
          snd := g_obj
          iso := Iso.refl _ }
      have := R.isEquivalence (op L)
      let x_obj := (R.equiv (op L)).objPreimage c
      let α : (R.equiv (op L)).obj x_obj ≅ c := (R.equiv (op L)).objObjPreimageIso c
      let x_pt : R.space.obj (op L) := pt R.space x_obj
      have hx_pt : R.toBase.app (op L) x_pt = iL := hom_eq (yoneda.obj a.S) α.hom.snd
      let z_map : L ⟶ Z_S := eR.inv.app (op L) x_pt
      have hz_map : z_map ≫ iZ_S = iL := by
        calc z_map ≫ iZ_S
          _ = (yoneda.map iZ_S).app (op L) z_map := rfl
          _ = (eR.hom ≫ R.toBase).app (op L) (eR.inv.app (op L) x_pt) := by rw [← heR]
          _ = R.toBase.app (op L) ((eR.inv ≫ eR.hom).app (op L) x_pt) := rfl
          _ = R.toBase.app (op L) x_pt := by simp
          _ = iL := hx_pt
      let l₀ : L := Classical.choice (isSpecOfField_subsingleton hL).2
      refine ⟨z_map l₀, ?_⟩
      rw [← Scheme.Hom.comp_apply, hz_map]
      exact @Subsingleton.elim _ (isSpecOfField_subsingleton a.isSpecOfField).1 _ _
    have hRedS : IsReduced a.S := by
      obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      exact isReduced_of_isOpenImmersion eS.hom
    have hiZ_iso : IsIso iZ_S := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective iZ_S
    let g_S : a.S ⟶ Z_S := inv iZ_S
    let x_S : R.space.obj (op a.S) := eR.hom.app (op a.S) g_S
    let c_S := (R.equiv (op a.S)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op a.S))) from ⟨⟨x_S⟩⟩)
    have hpt_S : pt (yoneda.obj a.S) c_S.snd = 𝟙 a.S := by
      change R.toBase.app (op a.S) (eR.hom.app (op a.S) g_S) = 𝟙 a.S
      change (eR.hom ≫ R.toBase).app (op a.S) g_S = 𝟙 a.S
      rw [heR]
      change g_S ≫ iZ_S = 𝟙 a.S
      simp [g_S]
    have hc_S_eq : c_S.snd = (show ULift.{u + 1} (Discrete (a.S ⟶ a.S)) from ⟨⟨𝟙 a.S⟩⟩) :=
      ULift.ext (Discrete.ext hpt_S)
    have h1 : V.W.objects.prop ⟨op a.S⟩ ((qS.app ⟨op a.S⟩).toFunctor.obj c_S.snd) := by
      have := hiso.isClosedUnderIsomorphisms ⟨op a.S⟩
      exact (PV.prop ⟨op a.S⟩).prop_of_iso c_S.iso c_S.fst.property
    rw [hc_S_eq] at h1
    have := hiso.isClosedUnderIsomorphisms ⟨op a.S⟩
    exact (PV.prop ⟨op a.S⟩).prop_of_iso
      ((Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId (.mk (op a.S)))).app a.x) h1
  have hpt_scheme_P_V : ∀ {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) P.X),
      P.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        (V.W.toStackOver Y).str
          (((c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)).app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    intro T c
    calc P.str ((c.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
        = X.str (((c.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).fst) := rfl
      _ = Y.str ((f.left.app (.mk (op T))).toFunctor.obj
            (((c.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).fst)) :=
          (f.str_app _ _).symm
      _ = Y.str (((V.W.inclusionOver Y).left.app (.mk (op T))).toFunctor.obj
            (((c.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).snd)) :=
          StacksBridge.mrStr_eq_of_hom Y (((c.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).iso).hom
      _ = (V.W.toStackOver Y).str
            (((c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)).app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := rfl
  have hVstr_eq : ∀ {T : Scheme.{u}}
      (o : V.W.toStack.toSchPseudofunctor.obj (.mk (op T))) (s : T)
      (b : StackFieldPoint V.W.toStack.toSchPseudofunctor) (s' : b.S),
      (show dmFiniteTypeProperStacks.points V.W.toStack from Quot.mk _
        ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (V.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj o⟩) =
        (show dmFiniteTypeProperStacks.points V.W.toStack from Quot.mk _ b) →
      ((V.W.toStackOver Y).str o) s = ((V.W.toStackOver Y).str b.x) s' := by
    intro T o s b s' hclass
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp hclass
    have e1 := StacksBridge.str_pullback (V.W.toStackOver Y) i
      (((V.W.toStackOver Y).X.toSchPseudofunctor.map
        (T.fromSpecResidueField s).op.toLoc).toFunctor.obj o)
    have e2 := StacksBridge.str_pullback (V.W.toStackOver Y) (T.fromSpecResidueField s) o
    have e3 := StacksBridge.str_pullback (V.W.toStackOver Y) j b.x
    have hm : i ≫ T.fromSpecResidueField s ≫ (V.W.toStackOver Y).str o =
        j ≫ (V.W.toStackOver Y).str b.x := by
      calc i ≫ T.fromSpecResidueField s ≫ (V.W.toStackOver Y).str o
          = (V.W.toStackOver Y).str
              (((V.W.toStackOver Y).X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                (((V.W.toStackOver Y).X.toSchPseudofunctor.map
                  (T.fromSpecResidueField s).op.toLoc).toFunctor.obj o)) := by
            rw [← e2, ← e1]
        _ = (V.W.toStackOver Y).str
              ((V.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) :=
            StacksBridge.mrStr_eq_of_hom (V.W.toStackOver Y) e.hom
        _ = j ≫ (V.W.toStackOver Y).str b.x := e3
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    haveI : Subsingleton b.S := (isSpecOfField_subsingleton b.isSpecOfField).1
    have hl := congrArg (fun (g : L ⟶ B) => g l) hm
    simp only [Scheme.Hom.comp_apply] at hl
    have hfrom : T.fromSpecResidueField s (i l) = s := by simp
    rw [hfrom, Subsingleton.elim (j l) s'] at hl
    exact hl
  have hbase_P : ∀ {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) P.X) (s : T),
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) s =
        (show dmFiniteTypeProperStacks.points V.W.toStack from Quot.mk _ ⟨L₀, hL₀, y⟩) →
      (P.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) s = b0 := by
    intro T c s hclass
    rw [aux_hrep_eq] at hclass
    rw [hpt_scheme_P_V c]
    exact hVstr_eq _ s ⟨L₀, hL₀, y⟩ l₀ hclass
  have hVclass_eq : ∀ {T T' : Scheme.{u}}
      (c : StackInGroupoids.Hom (schemeStack T) P.X) (s : T)
      (c' : StackInGroupoids.Hom (schemeStack T') P.X) (s' : T'),
      dmFiniteTypeProperStacks.pointOfScheme P.X T c s =
        dmFiniteTypeProperStacks.pointOfScheme P.X T' c' s' →
      dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) s =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T'
          (c'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) s' := by
    intro T T' c s c' s' h
    have hiso : ∀ {T : Scheme.{u}} (d : StackInGroupoids.Hom (schemeStack T) P.X) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme Y.X T
            ((d.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)).vcomp (V.W.inclusionOver Y).left) t =
          dmFiniteTypeProperStacks.pointOfScheme Y.X T
            ((d.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)).vcomp f.left) t := by
      intro T d t
      rw [aux_hrep_eq, aux_hrep_eq]
      refine Quot.sound ⟨Spec (T.residueField t),
        ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField t)))))).app _ ≪≫
        (Y.X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso
          ((((d.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).iso).symm) ≪≫
        (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField t)))))).symm.app _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    apply hιV_emb.isEmbedding.injective
    rw [aux_hφ_gen (𝒳 := V.W.toStack) (𝒴 := Y.X) (V.W.inclusionOver Y).left ιV hιV_mk _ s,
      aux_hφ_gen (𝒳 := V.W.toStack) (𝒴 := Y.X) (V.W.inclusionOver Y).left ιV hιV_mk _ s']
    erw [hiso c s, hiso c' s']
    erw [
      ← aux_hφ_gen f.left fbar hfbar_mk
        (c.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) s,
      ← aux_hφ_gen f.left fbar hfbar_mk
        (c'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) s',
      ← aux_hφ_gen (show StackInGroupoids.Hom
          (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
        φfst hφfst_mk c s,
      ← aux_hφ_gen (show StackInGroupoids.Hom
          (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
        φfst hφfst_mk c' s', h]
    rfl
  -- Finite subcover of the compact set of points over `B₀` by affine opens of an étale atlas.
  have hfin_cover : ∀ (𝒳 : StackOver B), IsDeligneMumford 𝒳.X →
      dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 →
      ∃ (U : Scheme.{u}) (pU : StackInGroupoids.Hom (schemeStack U) 𝒳.X),
        IsRepresentableWith (HoldsViaSome @Etale) pU ∧
        IsRepresentableWith (HoldsViaSome @Surjective) pU ∧
        ∃ (K : Set (dmFiniteTypeProperStacks.points 𝒳.X))
          (_ : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology 𝒳.X) K)
          (s : Finset {W : U.affineOpens //
            (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0}),
          (∀ ξ ∈ K, ∃ i ∈ s, ∃ u : U, u ∈ (i.1 : Set U) ∧
            dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU u = ξ) ∧
          (∀ {T : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (t : T),
            (𝒳.str ((c.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) t ∈ Set.range ιB0 →
            dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T c t ∈ K) := by
    intro 𝒳 h𝒳dm h𝒳ft
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points 𝒳.X) :=
      dmFiniteTypeProperStacks.pointsTopology 𝒳.X
    obtain ⟨hAlg, A0, hA0qc, hA0lft⟩ := h𝒳ft
    obtain ⟨U, pU, hpU_E, hpU_S⟩ := h𝒳dm.exists_etale_atlas
    let AU : SmoothAtlas 𝒳.X.toSchPseudofunctor := ⟨U, pU, repEtale_to_repSmooth pU hpU_E, hpU_S⟩
    haveI : QuasiCompact (𝒳.atlasStr A0) := hA0qc
    have hιB0open : IsOpen (Set.range ιB0) := IsOpenImmersion.isOpen_range (f := B0o.1.ι)
    let K : Set (dmFiniteTypeProperStacks.points 𝒳.X) :=
      dmFiniteTypeProperStacks.pointOfScheme 𝒳.X A0.U A0.map ''
        ((𝒳.atlasStr A0) ⁻¹' Set.range ιB0)
    have hKcompact : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology 𝒳.X) K :=
      (QuasiCompact.isCompact_preimage _ hιB0open (isCompact_range ιB0.continuous)).image
        (points_atlas_and_space_agreement.2 A0).1
    have hcover : ∀ ξ ∈ K, ∃ (W : U.affineOpens),
        (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0 ∧
        ξ ∈ dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU '' (W : Set U) := by
      intro ξ hξ
      obtain ⟨aA0, haA0mem, haA0eq⟩ : ∃ a ∈ ((𝒳.atlasStr A0) ⁻¹' Set.range ιB0),
          dmFiniteTypeProperStacks.pointOfScheme 𝒳.X A0.U A0.map a = ξ := hξ
      obtain ⟨u, hu⟩ := (points_atlas_and_space_agreement.2 AU).2.2 ξ
      have hu_mem : u ∈ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0 := by
        show (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) u ∈ Set.range ιB0
        rw [aux_hstr_of_point_eq pU u A0.map aA0 (hu.trans haA0eq.symm)]
        exact haA0mem
      obtain ⟨_, ⟨Wopen, hWaff, rfl⟩, huW, hWsub⟩ :=
        U.isBasis_affineOpens.exists_subset_of_mem_open hu_mem
          ((𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).continuous.isOpen_preimage _
            hιB0open)
      exact ⟨⟨Wopen, hWaff⟩, hWsub, ⟨u, huW, hu⟩⟩
    obtain ⟨s, hscover⟩ := hKcompact.elim_finite_subcover
      (fun i : {W : U.affineOpens // (W : Set U) ⊆ (𝒳.str ((pU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ⁻¹' Set.range ιB0} =>
        dmFiniteTypeProperStacks.pointOfScheme 𝒳.X U pU '' (i.1 : Set U))
      (fun i => (points_atlas_and_space_agreement.2 AU).2.1 _ i.1.1.isOpen)
      (by
        intro ξ hξ
        obtain ⟨W, hWsub, hξW⟩ := hcover ξ hξ
        exact Set.mem_iUnion.mpr ⟨⟨W, hWsub⟩, hξW⟩)
    refine ⟨U, pU, hpU_E, hpU_S, K, hKcompact, s, ?_, ?_⟩
    · intro ξ hξ
      have hξ' := hscover hξ
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hξ'
      obtain ⟨i, hi, u, huW, hu⟩ := hξ'
      exact ⟨i, hi, u, huW, hu⟩
    · intro T c t ht
      obtain ⟨aA0, haA0⟩ := (points_atlas_and_space_agreement.2 A0).2.2
        (dmFiniteTypeProperStacks.pointOfScheme 𝒳.X T c t)
      refine ⟨aA0, ?_, haA0⟩
      show (𝒳.atlasStr A0) aA0 ∈ Set.range ιB0
      rw [show (𝒳.atlasStr A0) aA0 =
          (𝒳.str ((A0.map.app (.mk (op A0.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A0.U ⟶ A0.U)) from ⟨⟨𝟙 A0.U⟩⟩))) aA0 from rfl,
        aux_hstr_of_point_eq A0.map aA0 c t haA0]
      exact ht
  obtain ⟨U, pU, hpU_E, hpU_S, K, hKcompact, s, hcover, hKmem⟩ := hfin_cover P hPdm hPft
  let sU : U ⟶ B := P.str ((pU.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  obtain ⟨A0, hA0qc, hA0lft⟩ := hPft.exists_atlas
  let AU : SmoothAtlas P.X.toSchPseudofunctor := ⟨U, pU, repEtale_to_repSmooth pU hpU_E, hpU_S⟩
  have hsU_lft : LocallyOfFiniteType sU :=
    finite_type_atlas_lft_transfer P hPdm.isAlgebraicStack A0 AU hA0lft
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  -- The finite disjoint union `S` of the covering affine opens.
  let Wfam : s → Scheme.{u} := fun i => i.1.1.1.toScheme
  let Sincl : ∀ i : s, Wfam i ⟶ U := fun i => i.1.1.1.ι
  let S : Scheme.{u} := Limits.sigmaObj Wfam
  let φ : S ⟶ U := Limits.Sigma.desc Sincl
  have hφ_et : Etale φ := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover Wfam)]
    intro i
    change Etale (Limits.Sigma.ι Wfam i ≫ Limits.Sigma.desc Sincl)
    have hcomp : Limits.Sigma.ι Wfam i ≫ Limits.Sigma.desc Sincl = Sincl i :=
      Limits.Sigma.ι_comp_desc Sincl i
    rw [hcomp]
    infer_instance
  have hφ_rep : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap φ) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact schemeMap_isRepresentableWith φ hφ_et
  let p : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left) :=
    (schemeStackMap φ).vcomp pU
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    compositionRepresentableEtale (schemeStackMap φ) pU hφ_rep hpU_E
  have hWrange : ∀ i : s, Set.range (Sincl i ≫ sU) ⊆ Set.range ιB0 := by
    intro i b hb
    obtain ⟨w, rfl⟩ := hb
    rw [Scheme.Hom.comp_apply]
    exact i.1.2 w.2
  let qinc : ∀ i : s, Wfam i ⟶ B0 := fun i => IsOpenImmersion.lift ιB0 (Sincl i ≫ sU) (hWrange i)
  have hqinc_lft : ∀ i : s, LocallyOfFiniteType (qinc i) := by
    intro i
    have hlft : LocallyOfFiniteType (Sincl i ≫ sU) :=
      MorphismProperty.comp_mem _ _ _ (by infer_instance) hsU_lft
    exact MorphismProperty.of_isPullback
      (IsOpenImmersion.isPullback_lift_id (Sincl i ≫ sU) ιB0 (hWrange i)).flip hlft
  let q : S ⟶ B0 := Limits.Sigma.desc qinc
  have hq_lft : LocallyOfFiniteType q := by
    haveI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (sigmaOpenCover Wfam)]
    intro i
    change LocallyOfFiniteType (Limits.Sigma.ι Wfam i ≫ q)
    have hcomp : Limits.Sigma.ι Wfam i ≫ q = qinc i := Limits.Sigma.ι_comp_desc qinc i
    rw [hcomp]
    exact hqinc_lft i
  have hWnoeth : ∀ i : s, IsNoetherian (Wfam i) := by
    intro i
    have : IsLocallyNoetherian (Wfam i) :=
      inferInstanceAs (IsLocallyNoetherian (Scheme.Opens.toScheme i.1.1.1))
    have : CompactSpace (Wfam i) := by
      haveI : IsAffine (Scheme.Opens.toScheme i.1.1.1) := i.1.1.2
      exact Scheme.compactSpace_of_isAffine _
    exact AlgebraicGeometry.IsNoetherian.mk
  have hS_noeth : IsNoetherian S := by
    haveI : IsLocallyNoetherian S := by
      apply isLocallyNoetherian_of_affine_cover
        (S := fun i : s => ⟨Scheme.Hom.opensRange (Limits.Sigma.ι Wfam i),
          isAffineOpen_opensRange _⟩)
      · exact Scheme.OpenCover.iSup_opensRange (sigmaOpenCover Wfam)
      · intro i
        haveI : IsNoetherian (Wfam i) := hWnoeth i
        haveI : IsAffine (Wfam i) := i.1.1.2
        haveI : IsNoetherianRing Γ(Wfam i, ⊤) :=
          IsLocallyNoetherian.component_noetherian (X := Wfam i) ⟨⊤, isAffineOpen_top _⟩
        apply isNoetherianRing_of_ringEquiv (R := Γ(Wfam i, ⊤))
        apply CategoryTheory.Iso.commRingCatIsoToRingEquiv
        exact IsOpenImmersion.ΓIsoTop (Limits.Sigma.ι Wfam i)
    haveI : CompactSpace S := by
      haveI : ∀ i : s, CompactSpace (Wfam i) := fun i => by
        haveI : IsAffine (Scheme.Opens.toScheme i.1.1.1) := i.1.1.2
        exact Scheme.compactSpace_of_isAffine _
      refine ⟨?_⟩
      have hunion : (Set.univ : Set S) = ⋃ i ∈ Finset.univ, Set.range (Limits.Sigma.ι Wfam i) := by
        have h := Scheme.OpenCover.iSup_opensRange (sigmaOpenCover Wfam)
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, true_and]
        have hx : x ∈ (⨆ i, Scheme.Hom.opensRange (Limits.Sigma.ι Wfam i)) := by
          have hx0 : x ∈ (⊤ : S.Opens) := Set.mem_univ x
          rw [← h] at hx0
          exact hx0
        rw [TopologicalSpace.Opens.mem_iSup] at hx
        obtain ⟨i, hi⟩ := hx
        exact ⟨fun _ => ⟨i, trivial, hi⟩, fun _ => Set.mem_univ x⟩
      rw [hunion]
      exact Finset.isCompact_biUnion _ fun i _ =>
        isCompact_range (Limits.Sigma.ι Wfam i).continuous
    exact AlgebraicGeometry.IsNoetherian.mk
  haveI : IsNoetherian S := hS_noeth
  have hq_qc : QuasiCompact q := inferInstance
  refine ⟨B0, hB0noeth, S, q, p, hq_lft, hq_qc, hpE, ?_⟩
  intro L hL w hw hVeq
  obtain ⟨Z, hZ, T, t, x, hgen, hXwit⟩ := hw
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points P.X) :=
    dmFiniteTypeProperStacks.pointsTopology P.X
  obtain ⟨ιZ, hιZ_emb, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
  have hιZ_scheme : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (s : T),
      ιZ (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) s :=
    fun T t s => aux_hφ_gen (Z.W.inclusionOver X).left ιZ hιZ_mk t s
  -- Maximality: a generic point of any étale chart of `P` over the given point maps to `Z`'s generic.
  have hmax : ∀ (A : Scheme.{u}) (pA : StackInGroupoids.Hom (schemeStack A) P.X),
      IsRepresentableWith (HoldsViaSome @Etale) pA → ∀ a0 : A,
      dmFiniteTypeProperStacks.pointOfScheme X.X A
          (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) a0 =
        dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) x →
      ∃ (a : A), a ∈ genericPoints A ∧
        ∃ (T' : Scheme.{u}) (t' : StackInGroupoids.Hom (schemeStack T') Z.W.toStack) (x' : T'),
          @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x') Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme X.X A
              (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (V.W.inclusionOver Y).left)) a =
            dmFiniteTypeProperStacks.pointOfScheme X.X T' (t'.vcomp (Z.W.inclusionOver X).left) x' := by
    intro A pA hpA_E a0 ha0
    let η : dmFiniteTypeProperStacks.points Z.W.toStack :=
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x
    have hη : IsGenericPoint η Set.univ := hgen
    let g : A → dmFiniteTypeProperStacks.points X.X :=
      fun s => dmFiniteTypeProperStacks.pointOfScheme X.X A
        (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) s
    have hg_eq : ∀ s : A, g s = φfst (dmFiniteTypeProperStacks.pointOfScheme P.X A pA s) :=
      fun s => (aux_hφ_gen (show StackInGroupoids.Hom
          (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
        φfst hφfst_mk pA s).symm
    have hg_cont : Continuous g := by
      change Continuous (StackPoints.ofScheme (pA.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)))
      exact continuous_iSup_rng (i := A) (continuous_iSup_rng (i := pA.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left))
        continuous_coinduced_rng)
    have hga₀ : g a0 = ιZ η := ha0.trans (hιZ_scheme T t x).symm
    let C : Set A := irreducibleComponent a0
    have hC_mem : C ∈ irreducibleComponents A := irreducibleComponent_mem_irreducibleComponents a0
    have hC_closed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC_mem
    let a : A := hC_mem.1.genericPoint
    have ha_C : IsGenericPoint a C := hC_mem.1.isGenericPoint_genericPoint hC_closed
    have ha_gen : a ∈ genericPoints A := by
      change closure ({a} : Set A) ∈ irreducibleComponents A
      rw [ha_C]
      exact hC_mem
    have ha_spec : a ⤳ a0 := ha_C.specializes mem_irreducibleComponent
    have hga_spec : g a ⤳ ιZ η := hga₀ ▸ ha_spec.map hg_cont
    let T' : Set (dmFiniteTypeProperStacks.points X.X) := closure {g a}
    have hT'_closed : IsClosed T' := isClosed_closure
    have hT'_irr : IsIrreducible T' := isIrreducible_singleton.closure
    have hZ_sub_T' : Set.range ιZ ⊆ T' := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ closure ({η} : Set _) := by rw [hη]; exact Set.mem_univ z
      have h1 : ιZ z ∈ closure (ιZ '' ({η} : Set _)) :=
        image_closure_subset_closure_image hιZ_emb.continuous ⟨z, hz, rfl⟩
      rw [Set.image_singleton] at h1
      exact (isClosed_closure.closure_subset_iff.2
        (Set.singleton_subset_iff.2 hga_spec.mem_closure)) h1
    have hT'_sub_K : T' ⊆ fbar ⁻¹' Set.range ιV := by
      have hK_closed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology X.X)
          (fbar ⁻¹' Set.range ιV) :=
        @IsClosed.preimage _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
          (dmFiniteTypeProperStacks.pointsTopology Y.X) fbar hfbar_cont _
          hιV_emb.isClosed_range
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) hK_closed
      show fbar (g a) ∈ Set.range ιV
      obtain ⟨⟨S_a, hS_a, x_P⟩, hx_eq⟩ :=
        Quot.exists_rep (dmFiniteTypeProperStacks.pointOfScheme P.X A pA a)
      have e1 : g a = (Quot.mk _ ⟨S_a, hS_a, x_P.fst⟩ :
          dmFiniteTypeProperStacks.points X.X) := by
        rw [hg_eq a, ← hx_eq]
        exact hφfst_mk ⟨S_a, hS_a, x_P⟩
      have e2 : fbar (g a) =
          (Quot.mk _ ⟨S_a, hS_a, (f.left.app ⟨op S_a⟩).toFunctor.obj x_P.fst⟩ :
            dmFiniteTypeProperStacks.points Y.X) := by
        rw [e1]
        exact hfbar_mk ⟨S_a, hS_a, x_P.fst⟩
      rw [e2]
      refine ⟨Quot.mk _ ⟨S_a, hS_a, x_P.snd⟩, ?_⟩
      rw [hιV_mk ⟨S_a, hS_a, x_P.snd⟩]
      exact Quot.sound ⟨S_a, hS_a, 𝟙 S_a, 𝟙 S_a,
        ⟨(Y.X.toSchPseudofunctor.map (𝟙 (op S_a)).toLoc).toFunctor.mapIso x_P.iso.symm⟩⟩
    obtain ⟨Z', hZ'⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X
      ⟨hX.1, Z.isSeparated, hX.2⟩ T' hT'_closed hT'_irr
    have hZ'_in_inv : IsContainedInInverseImage f.left V.W Z'.W := by
      apply (isContainedInInverseImage_iff f.left V.W Z'.W).mpr
      intro T_loc z hz
      have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints Z'
        ((Z'.W.inclusionOver X).left.vcomp f.left) V.W (fun b => by
          have hbT' : (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ T' :=
            (hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property
          have hbV : fbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ Set.range ιV :=
            hT'_sub_K hbT'
          rw [hfbar_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩] at hbV
          exact hV_mem ⟨b.S, b.isSpecOfField, (f.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩ hbV)
        T_loc ⟨z, hz⟩
      exact hmem
    have hZ_le_Z' : Z.W ≤ Z'.W := by
      apply ClosedSubstack.le_iff.mpr
      intro T_loc z hz
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left Z'.W
        (fun b => (hZ' ⟨b.S, b.isSpecOfField, b.x.obj⟩).mpr
          (hZ_sub_T' ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hιZ_mk b⟩))
        T_loc ⟨z, hz⟩
    have hZ'_le_Z : Z'.W ≤ Z.W := hZ.2 Z' hZ'_in_inv hZ_le_Z'
    have hT'_sub_Z : T' ⊆ Set.range ιZ := by
      intro q hq
      obtain ⟨⟨S_q, hS_q, x_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints X.X from q)
      have hxqZ' : Z'.W.objects.prop ⟨op S_q⟩ x_q := (hZ' ⟨S_q, hS_q, x_q⟩).mpr hq
      have hxqZ : Z.W.objects.prop ⟨op S_q⟩ x_q :=
        ClosedSubstack.le_iff.mp hZ'_le_Z ⟨op S_q⟩ x_q hxqZ'
      exact ⟨Quot.mk _ ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩, hιZ_mk ⟨S_q, hS_q, ⟨x_q, hxqZ⟩⟩⟩
    obtain ⟨z', hz'⟩ := hT'_sub_Z (subset_closure (Set.mem_singleton (g a)))
    have hz'_gen : IsGenericPoint z' Set.univ := by
      rw [IsGenericPoint]
      rw [hιZ_emb.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hz']
      refine Set.eq_univ_of_forall fun u => ?_
      exact hZ_sub_T' ⟨u, rfl⟩
    obtain ⟨⟨T', hT', w⟩, hw_eq⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from z')
    let t' : StackInGroupoids.Hom (schemeStack T') Z.W.toStack :=
      pointTrans Z.W.toStack.toSchPseudofunctor T' w
    let x' : T' := Classical.choice (isSpecOfField_subsingleton hT').2
    have htx : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x' = z' := by
      rw [← hw_eq]
      refine Quot.sound ⟨Spec (T'.residueField x'),
        ⟨T'.residueField x', Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, T'.fromSpecResidueField x', ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId
          (.mk (op (Spec (T'.residueField x')))))).app _ ≪≫
        (Z.W.toStack.toSchPseudofunctor.map (T'.fromSpecResidueField x').op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Z.W.toStack.toSchPseudofunctor.mapId (.mk (op T')))).app w)
    refine ⟨a, ha_gen, T', t', x', htx.symm ▸ hz'_gen, ?_⟩
    rw [← hιZ_scheme T' t' x', htx, hz']
  -- Uniqueness of generic points of `|Z|` lying over `B₀`, via the spectral quotient theorem.
  obtain ⟨lL⟩ := (isSpecOfField_subsingleton hL).2
  have hptP : dmFiniteTypeProperStacks.pointOfScheme P.X L
        (pointTrans P.X.toSchPseudofunctor L w) lL =
      (show dmFiniteTypeProperStacks.points P.X from Quot.mk _ ⟨L, hL, w⟩) :=
    aux_hofScheme_pointTrans (𝒳 := P.X) hL w lL
  have hclassP : dmFiniteTypeProperStacks.pointOfScheme V.W.toStack L
        ((pointTrans P.X.toSchPseudofunctor L w).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) lL =
      (show dmFiniteTypeProperStacks.points V.W.toStack from Quot.mk _ ⟨L₀, hL₀, y⟩) := by
    have e1 : φsnd (dmFiniteTypeProperStacks.pointOfScheme P.X L
          (pointTrans P.X.toSchPseudofunctor L w) lL) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack L
          ((pointTrans P.X.toSchPseudofunctor L w).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)) lL :=
      aux_hφ_gen (show StackInGroupoids.Hom
          (twoFibreProductStack f.left (V.W.inclusionOver Y).left) V.W.toStack from
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left (V.W.inclusionOver Y).left)
        φsnd hφsnd_mk (pointTrans P.X.toSchPseudofunctor L w) lL
    rw [← e1, hptP]
    exact (hφsnd_mk ⟨L, hL, w⟩).trans hVeq
  have hbaseP : (P.str (((pointTrans P.X.toSchPseudofunctor L w).app (.mk (op L))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩))) lL ∈ Set.range ιB0 := by
    rw [hbase_P (pointTrans P.X.toSchPseudofunctor L w) lL hclassP]
    exact hb0B0
  have hξK : dmFiniteTypeProperStacks.pointOfScheme P.X L
      (pointTrans P.X.toSchPseudofunctor L w) lL ∈ K :=
    hKmem (pointTrans P.X.toSchPseudofunctor L w) lL hbaseP
  obtain ⟨i, hi, u, huW, hPu⟩ := hcover _ hξK
  have hφaS : φ (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) = u := by
    have h1 : φ (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) = Sincl ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩) :=
      congrFun (congrArg (fun f : Wfam ⟨i, hi⟩ ⟶ U => (f : Wfam ⟨i, hi⟩ → U))
        (Limits.Sigma.ι_comp_desc Sincl ⟨i, hi⟩)) (⟨u, huW⟩ : Wfam ⟨i, hi⟩)
    rw [h1]
    rfl
  have ha0 : dmFiniteTypeProperStacks.pointOfScheme X.X S
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left))
        (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) =
      dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) x := by
    have s1 : dmFiniteTypeProperStacks.pointOfScheme X.X S
          (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left))
          (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) =
        dmFiniteTypeProperStacks.pointOfScheme X.X U
          (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) u := by
      have e1 : dmFiniteTypeProperStacks.pointOfScheme X.X S
            ((schemeStackMap φ).vcomp
              (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (V.W.inclusionOver Y).left)))
            (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U
            (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left))
            (φ (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩))) := by
        show StackPoints.ofScheme ((schemeStackMap φ).vcomp
          (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)))
          (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩)) = _
        erw [schemeStackMap_def]
        exact StackPoints.ofScheme_precomp
          (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) φ
          (Limits.Sigma.ι Wfam ⟨i, hi⟩ (⟨u, huW⟩ : Wfam ⟨i, hi⟩))
      exact e1.trans (congrArg (dmFiniteTypeProperStacks.pointOfScheme X.X U
        (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left))) hφaS)
    have s2 : dmFiniteTypeProperStacks.pointOfScheme X.X U
          (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) u =
        dmFiniteTypeProperStacks.pointOfScheme X.X L
          ((pointTrans P.X.toSchPseudofunctor L w).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)) lL := by
      have e1 : φfst (dmFiniteTypeProperStacks.pointOfScheme P.X U pU u) =
          dmFiniteTypeProperStacks.pointOfScheme X.X U
            (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)) u :=
        aux_hφ_gen (show StackInGroupoids.Hom
            (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
          φfst hφfst_mk pU u
      have e2 : φfst (dmFiniteTypeProperStacks.pointOfScheme P.X L
            (pointTrans P.X.toSchPseudofunctor L w) lL) =
          dmFiniteTypeProperStacks.pointOfScheme X.X L
            ((pointTrans P.X.toSchPseudofunctor L w).vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (V.W.inclusionOver Y).left)) lL :=
        aux_hφ_gen (show StackInGroupoids.Hom
            (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
          φfst hφfst_mk (pointTrans P.X.toSchPseudofunctor L w) lL
      rw [← e1, hPu, e2]
    have s3 : dmFiniteTypeProperStacks.pointOfScheme X.X L
          ((pointTrans P.X.toSchPseudofunctor L w).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)) lL =
        (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨L, hL, w.fst⟩) := by
      have e2 : φfst (dmFiniteTypeProperStacks.pointOfScheme P.X L
            (pointTrans P.X.toSchPseudofunctor L w) lL) =
          dmFiniteTypeProperStacks.pointOfScheme X.X L
            ((pointTrans P.X.toSchPseudofunctor L w).vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (V.W.inclusionOver Y).left)) lL :=
        aux_hφ_gen (show StackInGroupoids.Hom
            (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
          φfst hφfst_mk (pointTrans P.X.toSchPseudofunctor L w) lL
      rw [← e2, hptP]
      exact hφfst_mk ⟨L, hL, w⟩
    exact s1.trans (s2.trans (s3.trans hXwit.symm))
  obtain ⟨a, ha_gen, T', t', x', hz'_gen, haX⟩ := hmax S p hpE _ ha0
  let 𝒵 : StackOver B := Z.W.toStackOver X
  have hbase_z' : (𝒵.str ((t'.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))) x' ∈ Set.range ιB0 := by
    have e1 : (𝒵.str ((t'.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))) x' =
        (X.str ((((t'.vcomp (Z.W.inclusionOver X).left).app (.mk (op T'))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)))) x' := rfl
    have e2 := aux_hstr_of_point_eq (t'.vcomp (Z.W.inclusionOver X).left) x'
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (V.W.inclusionOver Y).left)) a haX.symm
    have e3 : (X.str (((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (V.W.inclusionOver Y).left)).app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) a = sU (φ a) := by
      have h2 : (X.str (((pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)).app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) = sU := rfl
      have e3a : (X.str (((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)).app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) =
          (X.str ((((schemeStackMap φ).vcomp
            (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left))).app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) := rfl
      have e3b : (X.str ((((schemeStackMap φ).vcomp
            (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left))).app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) =
          φ ≫ (X.str (((pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)).app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
        aux_hchart_str (𝒳 := X)
          (pU.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (V.W.inclusionOver Y).left)) φ
      rw [e3a, e3b, h2]
      rfl
    have e123 : (𝒵.str ((t'.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))) x' = sU (φ a) :=
      e1.trans (e2.trans e3)
    have hmemU : sU (φ a) ∈ Set.range ιB0 := by
      obtain ⟨j, aj, haj⟩ := (sigmaOpenCover Wfam).exists_eq a
      have hφaj : φ a = Sincl j aj := by
        have h1 : φ (Limits.Sigma.ι Wfam j aj) = Sincl j aj :=
          congrFun (congrArg (fun f : Wfam j ⟶ U => (f : Wfam j → U))
            (Limits.Sigma.ι_comp_desc Sincl j)) aj
        rw [← haj]
        exact h1
      rw [hφaj]
      have hmem : Sincl j aj ∈ (j.1.1 : Set U) := aj.2
      exact j.1.2 hmem
    rw [e123]
    exact hmemU
  have hbase_x : (𝒵.str ((t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) x ∈ Set.range ιB0 := by
    have e1 : (𝒵.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) x =
        (X.str ((((t.vcomp (Z.W.inclusionOver X).left).app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) x := rfl
    have hptX : dmFiniteTypeProperStacks.pointOfScheme X.X T
          (t.vcomp (Z.W.inclusionOver X).left) x =
        dmFiniteTypeProperStacks.pointOfScheme X.X L
          ((pointTrans P.X.toSchPseudofunctor L w).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left)) lL := by
      have e2 : φfst (dmFiniteTypeProperStacks.pointOfScheme P.X L
            (pointTrans P.X.toSchPseudofunctor L w) lL) =
          dmFiniteTypeProperStacks.pointOfScheme X.X L
            ((pointTrans P.X.toSchPseudofunctor L w).vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (V.W.inclusionOver Y).left)) lL :=
        aux_hφ_gen (show StackInGroupoids.Hom
            (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X from
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
          φfst hφfst_mk (pointTrans P.X.toSchPseudofunctor L w) lL
      rw [hXwit, ← e2, hptP]
      exact (hφfst_mk ⟨L, hL, w⟩).symm
    have e2 := aux_hstr_of_point_eq (t.vcomp (Z.W.inclusionOver X).left) x
      ((pointTrans P.X.toSchPseudofunctor L w).vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) lL hptX
    have e3 : (X.str ((((pointTrans P.X.toSchPseudofunctor L w).vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)).app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩))) lL =
        (P.str (((pointTrans P.X.toSchPseudofunctor L w).app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩))) lL := rfl
    have e123 : (𝒵.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) x =
        (P.str (((pointTrans P.X.toSchPseudofunctor L w).app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩))) lL :=
      e1.trans (e2.trans e3)
    rw [e123]
    exact hbaseP
  have hgen_eq : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T' t' x' =
      dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x :=
    genericPoint_eq_of_mem_base Z B0o hB0noeth
      t x t' x' hgen hz'_gen hbase_x hbase_z'
  refine ⟨a, ⟨closure {a}, ha_gen, rfl⟩, ?_⟩
  exact haX.trans ((hιZ_scheme T' t' x').symm.trans
    ((congrArg ιZ hgen_eq).trans ((hιZ_scheme T t x).trans hXwit)))

end HodgeAtoms.Stack
