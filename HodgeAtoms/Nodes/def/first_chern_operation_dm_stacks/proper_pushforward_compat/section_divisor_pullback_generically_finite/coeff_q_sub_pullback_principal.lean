module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio.whole_inclusion_isRepresentableEtale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_unit_eq_chart_ratio
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_sub_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.divisorial_order_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.induced_coarse_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_pullback_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_sub_pullback_principal.chart_scalar
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_sub_pullback_principal.chart_field
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open scoped AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory

private theorem ratio_field_exists
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A)) :
    ∃ ψ : substackFunctionField Y V →+* substackFunctionField X W,
      SubstackFunctionFieldPullback Y X V W factor ψ := by
    classical
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aW.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology aW.source.toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points aV.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology aV.source.toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ClosedSubstack.toStackOver X W.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver X W.W).toOver.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ClosedSubstack.toStackOver Y V.W).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver Y V.W).toOver.left
    obtain ⟨gW, hgW, hgWEq⟩ := stackPoints_map_continuous aW.nu.left
    obtain ⟨gV, hgV, hgVEq⟩ := stackPoints_map_continuous aV.nu.left
    obtain ⟨gFactor, hgFactor, hgFactorEq⟩ := stackPoints_map_continuous factor.left
    have hgWMap : gW = stackPointsMap aW.nu.left := by
      funext z
      obtain ⟨a0, rfl⟩ := Quot.exists_rep z
      exact (hgWEq a0).trans (stackPointsMap_mk aW.nu.left a0.S a0.isSpecOfField a0.x).symm
    have hgVMap : gV = stackPointsMap aV.nu.left := by
      funext z
      obtain ⟨a0, rfl⟩ := Quot.exists_rep z
      exact (hgVEq a0).trans (stackPointsMap_mk aV.nu.left a0.S a0.isSpecOfField a0.x).symm
    have hgFactorMap : gFactor = stackPointsMap factor.left := by
      funext z
      obtain ⟨a0, rfl⟩ := Quot.exists_rep z
      exact (hgFactorEq a0).trans (stackPointsMap_mk factor.left a0.S a0.isSpecOfField a0.x).symm
    let fW := stackPointsMap aW.nu.left
    let fV := stackPointsMap aV.nu.left
    let fFactor := stackPointsMap factor.left
    have hfW : Continuous fW := by
      change Continuous (stackPointsMap aW.nu.left)
      rw [← hgWMap]
      exact hgW
    have hfV : Continuous fV := by
      change Continuous (stackPointsMap aV.nu.left)
      rw [← hgVMap]
      exact hgV
    have hfFactor : Continuous fFactor := by
      change Continuous (stackPointsMap factor.left)
      rw [← hgFactorMap]
      exact hgFactor
    have hfWScheme : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
        fW (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t aW.nu.left) x := by
      intro T t x
      exact stackPointsMap_ofScheme_comp t aW.nu.left x
    have hfVScheme : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) aV.source.X) (x : T),
        fV (dmFiniteTypeProperStacks.pointOfScheme aV.source.X T t x) =
          dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t aV.nu.left) x := by
      intro T t x
      exact stackPointsMap_ofScheme_comp t aV.nu.left x
    have hfFactorScheme : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (x : T),
        fFactor (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
          dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t factor.left) x := by
      intro T t x
      exact stackPointsMap_ofScheme_comp t factor.left x
    obtain ⟨US, pS, hpSe, hpSs⟩ := aW.sourceWhole.isDeligneMumford.exists_etale_atlas
    let AS : SmoothAtlas aW.source.X.toSchPseudofunctor :=
      { U := US
        map := pS
        isSmooth := ⟨hpSe.1, hpSe.2.1, fun S s => by
          obtain ⟨R, π, hπ⟩ := hpSe.2.2 S s
          have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hpSs }
    have hAtlasSurj : Function.Surjective
        (fun s : AS.U => dmFiniteTypeProperStacks.pointOfScheme aW.source.X AS.U AS.map s) :=
      (points_atlas_and_space_agreement.2 AS).2.2
    obtain ⟨hcomm⟩ := hqcomm
    have hcommAS : Pseudofunctor.StrongTrans.Modification
        (AS.map.vcomp (aW.nu.left.vcomp factor.left))
        (AS.map.vcomp (q.left.vcomp aV.nu.left)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft AS.map hcomm.hom).as
    have hfactorImageDense : DenseRange fFactor := by
      rw [DenseRange, dense_iff_inter_open]
      intro O hO hOne
      have hODense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) O :=
        @IsOpen.dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) O
          V.irreducible.toPreirreducibleSpace hO hOne
      have hPreOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X)
          (fV ⁻¹' O) := hO.preimage hfV
      have hPreDense := normalization_points_dense_preimage Y V aV fV hfV hfVScheme O hO hODense
      have hQPreDense := hPullQ (fV ⁻¹' O) hPreOpen hPreDense
      have hSourceNonempty : Nonempty (dmFiniteTypeProperStacks.points aW.source.X) := by
        obtain ⟨z⟩ := aW.sourceWhole.irreducible.toNonempty
        obtain ⟨f, -, -⟩ := stackPoints_map_continuous
          (aW.sourceWhole.W.inclusionOver aW.source).left
        exact ⟨f z⟩
      obtain ⟨x, hx⟩ := @Dense.nonempty _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
        (qPts ⁻¹' (fV ⁻¹' O)) hSourceNonempty hQPreDense
      obtain ⟨s, hs⟩ := hAtlasSurj x
      have hsq : fV (qPts x) = fFactor (fW x) := by
        rw [← hs, hqPtsEq AS.U AS.map s, hfVScheme AS.U (AS.map.vcomp q.left) s,
          hfWScheme AS.U AS.map s, hfFactorScheme AS.U (AS.map.vcomp aW.nu.left) s]
        have hAssocW := StackPoints.ofScheme_eq_of_modification
          (Pseudofunctor.StrongTrans.associator AS.map aW.nu.left factor.left).hom.as s
        have hAssocV := StackPoints.ofScheme_eq_of_modification
          (Pseudofunctor.StrongTrans.associator AS.map q.left aV.nu.left).hom.as s
        exact (hAssocW.trans
          ((StackPoints.ofScheme_eq_of_modification hcommAS s).trans hAssocV.symm)).symm
      refine ⟨fFactor (fW x), ?_, ⟨fW x, rfl⟩⟩
      exact hsq ▸ hx
    let a := selectedCoarseDenseAffineOpen Y V
    let b := selectedCoarseDenseAffineOpen X W
    have hc0 := inducedCoarseMorphism (W.W.toStackOver X) V.W.toStack.toSchPseudofunctor
      b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.1.left a.1.left
      b.2.1.left a.2.1.left b.2.2.2.2.2.2.2.1 factor.left
    obtain ⟨c0, ⟨hmod0, -⟩⟩ := hc0
    have hbase : c0 ≫ a.1.hom = b.1.hom := by
      have huniq := b.2.2.2.2.2.2.2.1.1
        (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))
        (W.W.toStackOver X).toBase
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (b.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom b.1.hom.hom))
          (W.W.toStackOver X).toBase) := by
        have heq : b.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom b.1.hom.hom) =
            (W.W.toStackOver X).toBase := Over.w b.2.1
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (b.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (c0 ≫ a.1.hom).hom))
          (W.W.toStackOver X).toBase) := by
        have heq : b.2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (c0 ≫ a.1.hom).hom) =
            (W.W.toStackOver X).toBase := by
          apply strongTrans_eq_of_pt
          intro T x
          obtain ⟨mod⟩ := hmod0
          have hm : c0.hom.app (op T)
              (pt b.1.left.obj ((b.2.1.left.app ⟨op T⟩).toFunctor.obj x)) =
              pt a.1.left.obj ((a.2.1.left.app ⟨op T⟩).toFunctor.obj
                ((factor.left.app ⟨op T⟩).toFunctor.obj x)) :=
            hom_eq a.1.left.obj ((mod.app ⟨op T⟩).toNatTrans.app x)
          have hstep := congrArg (a.1.hom.hom.app (op T)) hm
          exact hstep.trans (a.2.1.str_app T ((factor.left.app ⟨op T⟩).toFunctor.obj x)
            |>.trans (factor.str_app T x))
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      exact huniq.unique h2 h1
    let c : b.1 ⟶ a.1 := Over.homMk c0 hbase
    have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
        (b.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (factor.left.vcomp a.2.1.left)) := hmod0
    obtain ⟨eV, heV⟩ := pointsAgreement_coarseOpenPointMap a.1.left
    obtain ⟨eW, heW⟩ := pointsAgreement_coarseOpenPointMap b.1.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver Y V.W).X) :=
      dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver Y V.W).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X W.W).X) :=
      dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver X W.W).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace a.1.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace a.1.left)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace b.1.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace b.1.left)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    obtain ⟨hVcoarse, hhVcoarse⟩ := coarseMap_pointsHomeomorph_overBase
      (V.W.toStackOver Y) a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1
      a.1.left a.2.1.left a.2.2.2.2.2.2.2.1
    obtain ⟨hWcoarse, hhWcoarse⟩ := coarseMap_pointsHomeomorph_overBase
      (W.W.toStackOver X) b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1
      b.1.left b.2.1.left b.2.2.2.2.2.2.2.1
    let hVpts : dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver Y V.W).X ≃ₜ
        Points a.1.left.obj :=
      hVcoarse.trans eV.symm
    let hWpts : dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X W.W).X ≃ₜ
        Points b.1.left.obj :=
      hWcoarse.trans eW.symm
    have hhVpts : ∀ a0 : StackFieldPoint (ClosedSubstack.toStackOver Y V.W).X.toSchPseudofunctor,
        hVpts (Quot.mk _ ⟨a0.S, a0.isSpecOfField, a0.x⟩) =
          coarseOpenPointMap a.2.1.left (Quot.mk _ ⟨a0.S, a0.isSpecOfField, a0.x⟩) := by
      intro a0
      apply eV.injective
      change eV (eV.symm (hVcoarse (Quot.mk _ a0))) =
        eV (coarseOpenPointMap a.2.1.left (Quot.mk _ a0))
      refine (eV.apply_symm_apply _).trans ?_
      exact (hhVcoarse a0).trans
        ((stackPointsMap_mk a.2.1.left a0.S a0.isSpecOfField a0.x).symm.trans
          (heV a.2.1.left _).symm)
    have hhWpts : ∀ a0 : StackFieldPoint (ClosedSubstack.toStackOver X W.W).X.toSchPseudofunctor,
        hWpts (Quot.mk _ ⟨a0.S, a0.isSpecOfField, a0.x⟩) =
          coarseOpenPointMap b.2.1.left (Quot.mk _ ⟨a0.S, a0.isSpecOfField, a0.x⟩) := by
      intro a0
      apply eW.injective
      change eW (eW.symm (hWcoarse (Quot.mk _ a0))) =
        eW (coarseOpenPointMap b.2.1.left (Quot.mk _ a0))
      refine (eW.apply_symm_apply _).trans ?_
      exact (hhWcoarse a0).trans
        ((stackPointsMap_mk b.2.1.left a0.S a0.isSpecOfField a0.x).symm.trans
          (heW b.2.1.left _).symm)
    have hcoarse_comm : ∀ z : dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver X W.W).X,
        Points.map c.left.hom (hWpts z) = hVpts (fFactor z) := by
      intro z
      refine Quot.inductionOn z ?_
      intro a0
      obtain ⟨mod⟩ := hmod
      have hm : c.left.hom.app (op a0.S)
          (pt b.1.left.obj ((b.2.1.left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) =
          pt a.1.left.obj ((a.2.1.left.app ⟨op a0.S⟩).toFunctor.obj
            ((factor.left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) :=
        hom_eq a.1.left.obj ((mod.app ⟨op a0.S⟩).toNatTrans.app a0.x)
      have hleft : Points.map c.left.hom (hWpts (Quot.mk _ a0)) =
          Points.mk ⟨a0.S, a0.isSpecOfField,
            c.left.hom.app (op a0.S)
              (pt b.1.left.obj ((b.2.1.left.app ⟨op a0.S⟩).toFunctor.obj a0.x))⟩ := by
        exact (congrArg (Points.map c.left.hom)
          ((hhWpts a0).trans (coarseOpenPointMap_mk b.2.1.left a0))).trans
          (Points.map_mk c.left.hom _)
      have hright : hVpts (fFactor (Quot.mk _ a0)) =
          Points.mk ⟨a0.S, a0.isSpecOfField,
            pt a.1.left.obj ((a.2.1.left.app ⟨op a0.S⟩).toFunctor.obj
              ((factor.left.app ⟨op a0.S⟩).toFunctor.obj a0.x))⟩ := by
        let a1 : StackFieldPoint V.W.toStack.toSchPseudofunctor :=
          ⟨a0.S, a0.isSpecOfField, (factor.left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩
        exact (congrArg hVpts
          (stackPointsMap_mk factor.left a0.S a0.isSpecOfField a0.x)).trans
          ((hhVpts a1).trans (coarseOpenPointMap_mk a.2.1.left a1))
      exact hleft.trans
        ((congrArg (fun z => (Points.mk ⟨a0.S, a0.isSpecOfField, z⟩ : Points a.1.left.obj)) hm).trans
          hright.symm)
    have hcdense : DenseRange (Points.map c.left.hom) := by
      rw [DenseRange, dense_iff_inter_open]
      intro O hO hOne
      have hpreOpen : IsOpen (hVpts ⁻¹' O) := hVpts.continuous.isOpen_preimage O hO
      have hpreNe : (hVpts ⁻¹' O).Nonempty := by
        obtain ⟨z, hz⟩ := hOne
        exact ⟨hVpts.symm z, by simpa using hz⟩
      obtain ⟨z, hzO⟩ := hfactorImageDense.exists_mem_open hpreOpen hpreNe
      refine ⟨hVpts (fFactor z), hzO, ⟨hWpts z, hcoarse_comm z⟩⟩
    let VZ : Scheme.{u} := b.2.2.1
    let jZ : yoneda.obj VZ ⟶ b.1.left.obj := b.2.2.2.1
    let VS : Scheme.{u} := a.2.2.1
    let jS : yoneda.obj VS ⟶ a.1.left.obj := a.2.2.2.1
    letI : AlgebraicGeometry.IsIntegral VZ :=
      (selectedCoarseDenseAffineOpen_properties X W).2.2
    letI : AlgebraicGeometry.IsIntegral VS :=
      (selectedCoarseDenseAffineOpen_properties Y V).2.2
    have hjS : (@IsOpenImmersion).presheaf jS := a.2.2.2.2.2.2.2.2.2.1
    have hdS : DenseRange (Points.map jS) := a.2.2.2.2.2.2.2.2.2.2
    have hcompDense : DenseRange (Points.map (jZ ≫ c.left.hom)) := by
      have hfun : Points.map (jZ ≫ c.left.hom) =
          Points.map c.left.hom ∘ Points.map jZ :=
        funext fun x => pointsMap_comp jZ c.left.hom x
      rw [hfun]
      exact hcdense.comp (b.2.2.2.2.2.2.2.2.2.2)
        (pointsMap_continuous c.left.hom)
    obtain ⟨U, i, j, hchart, hiopen, hidense, hUint, hidom, hjdom⟩ :=
      chartPullbackOpen_of_dense jZ jS hjS hdS c.left.hom hcompDense
    let ψ' : VS.functionField →+* VZ.functionField :=
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).inv.hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j).hom
    let ψ : substackFunctionField Y V →+* substackFunctionField X W :=
      ψ'
    refine ⟨ψ, ?_⟩
    refine (substackFunctionFieldPullback_def Y X V W factor ψ).mpr
      ⟨c, U, i, j, hmod, hchart, hiopen, hidense, hUint, hidom, hjdom, ?_⟩
    intro _ _ _ x
    change (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
      ((asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).inv.hom
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap j).hom x)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x
    have hkey : ∀ y : U.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom
          ((asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).inv.hom y) = y := by
      intro y
      have h := IsIso.inv_hom_id (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
      have hy := congrFun (congrArg (fun φ : U.functionField ⟶ U.functionField =>
        (ConcreteCategory.hom φ : U.functionField → U.functionField)) h) y
      simpa using hy
    exact hkey _

private theorem ratio_divisor {K : Type u} [Field K] (m : ℤ) (hm1 : 1 ≤ m) :
    let Computes := fun
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M)
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M)
    (f : (substackFunctionField Y W)ˣ) =>
      letI := hM
      ∀ (D : IntegralClosedSubstack a.source)
        (c : sectionOrderChartEtale Y W a D),
        letI : IsIntegral c.U := c.hIntegral
        ∀ (triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c)
          (triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c)
          (hM : triv₁.Mchart = triv₂.Mchart)
          (_hMiso : hM ▸ triv₁.hMchart = triv₂.hMchart)
          (ρ : substackFunctionField Y W →+* c.U.functionField)
          (hρ : letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
              (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
            ∃ (pW : StackInGroupoids.Hom (schemeStack c.U) a.sourceWhole.W.toStack)
              (e : Spec c.U.functionField ⟶
                (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
              IsDominant e ∧
              Nonempty (Pseudofunctor.StrongTrans.Modification
                (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) c.p) ∧
              Nonempty (Pseudofunctor.StrongTrans.Modification
                ((HodgeAtoms.Stack.ofPresheafHom
                  (yoneda.map (c.U.fromSpecStalk (genericPoint c.U)))).vcomp
                  (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left))
                (HodgeAtoms.Stack.ofPresheafHom
                  (yoneda.map e ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1))) ∧
              ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
                ρ (a.fieldIso.symm
                    ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
                  (Scheme.ΓSpecIso c.U.functionField).hom (e.appTop s)),
          letI : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
          letI : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
          ρ (f : substackFunctionField Y W) =
            ((Scheme.Modules.trivializationGeneratorRationalUnit triv₂.Mchart triv₂.e
                triv₂.hDense triv₂.e *
              (Scheme.Modules.trivializationGeneratorRationalUnit triv₁.Mchart triv₁.e
                triv₁.hDense (hM.symm ▸ triv₂.e))⁻¹ : c.U.functionFieldˣ) :
              c.U.functionField)
    ∀
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    (hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M)
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M)
    (f : (substackFunctionField Y W)ˣ)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥),
    Computes Y W a M hM t₁ t₂ ht₁ ht₂ f →
      @sectionDivisor _ _ _ _ Y W a M hM t₁ ht₁ (m - 1) -
        @sectionDivisor _ _ _ _ Y W a M hM t₂ ht₂ (m - 1) =
      principalDivisor K Y (m - 1) W hW a f := by
    classical
    intro Computes S Z a L hL t t' ht ht' f hZ hf
    letI := hL
    ext i
    have hD : i.val.dimension =
        if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥ := by
      rw [if_pos i.property.2]
      exact i.property.1
    simp only [Finsupp.sub_apply, sectionDivisor_apply, coeff_principalDivisor]
    obtain ⟨c, v₁, v₂, hv, he, -, -, hdiff⟩ :=
      sectionOrderSub_eq_schemeOrd_chart S Z a L t t' ht ht' i.val
    letI : IsIntegral c.U := c.hIntegral
    letI : IsLocallyNoetherian c.U := c.hLocallyNoetherian
    obtain ⟨ρ, hρ, hval⟩ :=
      divisorialOrder_eq_schemeOrd_chart S Z m hm1 hZ a i.val hD c.U c.p c.hp c.u c.hGeneric
    have hvf := hf i.val c v₁ v₂ hv he ρ hρ
    letI : Nonempty v₁.O := v₁.hDense.nonempty.to_subtype
    letI : Nonempty v₂.O := v₂.hDense.nonempty.to_subtype
    have hdiffQ : (sectionOrder S Z a L t ht i.val : ℚ) -
        (sectionOrder S Z a L t' ht' i.val : ℚ) =
        (Scheme.ord
          ((Scheme.Modules.trivializationGeneratorRationalUnit v₂.Mchart v₂.e
              v₂.hDense v₂.e *
            (Scheme.Modules.trivializationGeneratorRationalUnit v₁.Mchart v₁.e
              v₁.hDense (hv.symm ▸ v₂.e))⁻¹ : c.U.functionFieldˣ) : c.U.functionField) c.u : ℚ) := by
      exact_mod_cast hdiff
    rw [hdiffQ, ← hvf]
    exact_mod_cast (hval f).symm

attribute [local irreducible] CategoryTheory.Sheaf.modulePullback
  SheafOfModules.pullback SheafOfModules.pushforward CategoryTheory.Sheaf.moduleInverseImage

theorem ratio_divisor_data
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (m : ℤ) (hm1 : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M)
    (r₁ r₂ : rationalSectionRepresentative a.source.X M)
    (hr₁ : rationalSection.mk r₁ = t₁)
    (hr₂ : rationalSection.mk r₂ = t₂) :
    letI : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
      ∃ (U_V : { U : Scheme.{u} // IsAffine U ∧ Nonempty U }),
        ∃ (i_V : U_V.1 ⟶ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
          ∃ (hi_V : IsOpenImmersion i_V),
            ∃ (s_lam : globalFunctions (yoneda.obj U_V.1)),
              ∃ (lam : (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.functionField),
                ∃ (hlam_ne : lam ≠ 0),
                  ∃ (hlam_eq : letI : IsOpenImmersion i_V := hi_V
                letI : Nonempty U_V.1 := U_V.2.2
                letI : Nonempty i_V.opensRange :=
                  Nonempty.map (fun x : U_V.1 =>
                    (⟨i_V x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i_V.opensRange)) U_V.2.2
                lam = (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
                  i_V.opensRange ((IsOpenImmersion.ΓIsoTop i_V).hom
                    (representedGlobalSectionsEvaluation U_V.1 s_lam))),
                    ∃ (B_W : {s : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) //
                      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s ∧
                      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s}),
        (∀ (T : Scheme.{u})
        (pW : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack)
        (hpW : IsRepresentableWith (HoldsViaSome @Etale) pW)
        (hB : ∀ (T' : Scheme.{u})
          (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
          dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) pW) t ∈ B_W.val),
          ∃ (ψ : T ⟶ U_V.1),
            yoneda.map (ψ ≫ i_V) ≫
                (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1 =
              homOfStrongTrans
                (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left) ∧
            let S_X : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj T,
                pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left,
                HodgeAtoms.Stack.compositionRepresentableEtale pW
                  (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left hpW
                  (whole_inclusion_isRepresentableEtale Y W a).1⟩
            ∃ (h₁ : ∀ (T' : Scheme.{u})
                (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
                  (Pseudofunctor.StrongTrans.vcomp
                    (HodgeAtoms.Stack.ofPresheafHom g.hom)
                    (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left))
                  t ∈ r₁.denseOpen.val)
              (h₂ : ∀ (T' : Scheme.{u})
                (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
                  (Pseudofunctor.StrongTrans.vcomp
                    (HodgeAtoms.Stack.ofPresheafHom g.hom)
                    (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left))
                  t ∈ r₂.denseOpen.val),
              (show M.val.obj (op S_X) from r₁.sectionData.val (op ⟨S_X, h₁⟩)) =
                (show (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S_X) from
                  (CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
                    (structurePresheaf a.source.X.toSchPseudofunctor ⋙
                      forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_X)
                    (globalFunctionsMap (yoneda.map ψ) s_lam)) •
                (show M.val.obj (op S_X) from r₂.sectionData.val (op ⟨S_X, h₂⟩)) ∧
              Function.Injective (fun x : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S_X) =>
                x • (show M.val.obj (op S_X) from r₂.sectionData.val (op ⟨S_X, h₂⟩)))) ∧
        @sectionDivisor _ _ _ _ Y W a M hM t₁ ht₁ (m - 1) -
          @sectionDivisor _ _ _ _ Y W a M hM t₂ ht₂ (m - 1) =
          principalDivisor K Y (m - 1) W hW a
            (Units.map a.fieldIso.symm.toRingHom.toMonoidHom (Units.mk0 lam hlam_ne)) := by
  classical
  have : IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
  obtain ⟨r, hrs, -, hre, hcancel, U, i, hi, s, lam, hn, he, B, hb, hc⟩ :=
    exists_unit_eq_chartRatioData Y W a M t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂
  refine ⟨U, i, hi, s, lam, hn, he, B, ?_, ratio_divisor m hm1 Y W a M hM t₁ t₂ ht₁ ht₂ _ hW hc⟩
  intro T p hp hB
  obtain ⟨v, hmem, hv, hreg⟩ := hb T p hp hB
  let S : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj T, p.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left,
      compositionRepresentableEtale p _ hp (whole_inclusion_isRepresentableEtale Y W a).1⟩
  have h₁ := fun D b x => (hrs (hmem D b x)).1
  have h₂ := fun D b x => (hrs (hmem D b x)).2
  refine ⟨v, hv, h₁, h₂, ?_, hcancel ⟨S, hmem⟩ h₂⟩
  exact (hre S hmem h₁ h₂).trans (congrArg (fun x :
    (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S) =>
      x • (show M.val.obj (op S) from r₂.sectionData.val (op ⟨S, h₂⟩))) hreg)

private theorem ratio_regular_pair {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) f)
    (he : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t q) x)
    (hd : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (f ⁻¹' A))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (p : (sectionPairPresheaf q V hY hX).obj (op W))
    (a b : rationalSectionRepresentative Y M)
    (r : globalFunctions V.V.obj) (s : globalFunctions W.V.obj) :
    let L := rationalSectionPullbackTarget q hX hY M
    let pull := rationalSectionRepresentative.pullback q hX hY M f hf he hd
    ∀ (ha : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme Y T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp V.v) t ∈ a.denseOpen.val)
      (hb : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme Y T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp V.v) t ∈ b.denseOpen.val)
      (ha' : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp W.v) t ∈ (pull a).denseOpen.val)
      (hb' : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp W.v) t ∈ (pull b).denseOpen.val),
    let x : M.val.obj (op V) := a.sectionData.val (op ⟨V, ha⟩)
    let y : M.val.obj (op V) := b.sectionData.val (op ⟨V, hb⟩)
    let x' : L.val.obj (op W) := (pull a).sectionData.val (op ⟨W, ha'⟩)
    let y' : L.val.obj (op W) := (pull b).sectionData.val (op ⟨W, hb'⟩)
    x = (show (structureSheaf Y.toSchPseudofunctor).obj.obj (op V) from
      (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op V) r) • y →
    x' = (show (structureSheaf X.toSchPseudofunctor).obj.obj (op W) from
      (toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op W) s) • y' →
    Function.Injective (fun c : (structureSheaf X.toSchPseudofunctor).obj.obj (op W) => c • y') →
    s = globalFunctionsMap p.1.hom r := by
  intro L pull ha hb ha' hb' x y x' y'
  exact ratio_section_pair_compare q hY hX M V W p x y r s x' y'
    (pulledSection_unit_eval hY hX q M a f hf he hd V W p ha ha')
    (pulledSection_unit_eval hY hX q M b f hf he hd V W p hb hb')

theorem ratio_chart_germs
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (V : IntegralClosedSubstack Y)
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (M' : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (ψ : substackFunctionField Y V →+* substackFunctionField X W)
    (hψ : SubstackFunctionFieldPullback Y X V W factor ψ)
    (r₁ r₂ : rationalSectionRepresentative aV.source.X M') :
    let Local := fun
      (Y : StackOver (Spec (CommRingCat.of K)))
      (W : IntegralClosedSubstack Y) (a : normalizationDatum Y W)
      (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
      (r₁ r₂ : rationalSectionRepresentative a.source.X M)
      (U_V : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i_V : U_V.1 ⟶ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1)
      (s_lam : globalFunctions (yoneda.obj U_V.1))
      (B_W : {s : Set (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) s}) =>
      (∀ (T : Scheme.{u})
        (pW : StackInGroupoids.Hom (schemeStack T) a.sourceWhole.W.toStack)
        (hpW : IsRepresentableWith (HoldsViaSome @Etale) pW)
        (hB : ∀ (T' : Scheme.{u})
          (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
          dmFiniteTypeProperStacks.pointOfScheme a.sourceWhole.W.toStack T'
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) pW) t ∈ B_W.val),
          ∃ (ψ : T ⟶ U_V.1),
            yoneda.map (ψ ≫ i_V) ≫
                (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1 =
              homOfStrongTrans
                (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left) ∧
            let S_X : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj T,
                pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left,
                HodgeAtoms.Stack.compositionRepresentableEtale pW
                  (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left hpW
                  (whole_inclusion_isRepresentableEtale Y W a).1⟩
            ∃ (h₁ : ∀ (T' : Scheme.{u})
                (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
                  (Pseudofunctor.StrongTrans.vcomp
                    (HodgeAtoms.Stack.ofPresheafHom g.hom)
                    (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left))
                  t ∈ r₁.denseOpen.val)
              (h₂ : ∀ (T' : Scheme.{u})
                (g : AlgSpace.ofScheme.obj T' ⟶ AlgSpace.ofScheme.obj T) (t : T'),
                dmFiniteTypeProperStacks.pointOfScheme a.source.X T'
                  (Pseudofunctor.StrongTrans.vcomp
                    (HodgeAtoms.Stack.ofPresheafHom g.hom)
                    (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left))
                  t ∈ r₂.denseOpen.val),
              (show M.val.obj (op S_X) from r₁.sectionData.val (op ⟨S_X, h₁⟩)) =
                (show (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S_X) from
                  (CategoryTheory.toSheafify (etaleTopology a.source.X.toSchPseudofunctor)
                    (structurePresheaf a.source.X.toSchPseudofunctor ⋙
                      forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op S_X)
                    (globalFunctionsMap (yoneda.map ψ) s_lam)) •
                (show M.val.obj (op S_X) from r₂.sectionData.val (op ⟨S_X, h₂⟩)) ∧
              Function.Injective (fun x : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op S_X) =>
                x • (show M.val.obj (op S_X) from r₂.sectionData.val (op ⟨S_X, h₂⟩))))
    let M'q := rationalSectionPullbackTarget q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M'
    let pull := rationalSectionRepresentative.pullback q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ
    let BV := selectedCoarseDenseAffineOpen aV.source aV.sourceWhole
    let BW := selectedCoarseDenseAffineOpen aW.source aW.sourceWhole
    letI : IsIntegral BV.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    letI : IsIntegral BW.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
    ∀ (U U' : { S : Scheme.{u} // IsAffine S ∧ Nonempty S })
      (i : U.1 ⟶ BV.2.2.1) (i' : U'.1 ⟶ BW.2.2.1)
      [IsOpenImmersion i] [IsOpenImmersion i'] [Nonempty i.opensRange] [Nonempty i'.opensRange]
      (s : globalFunctions (yoneda.obj U.1)) (s' : globalFunctions (yoneda.obj U'.1))
      (B : {D : Set (dmFiniteTypeProperStacks.points aV.sourceWhole.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.sourceWhole.W.toStack) D ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.sourceWhole.W.toStack) D})
      (B' : {D : Set (dmFiniteTypeProperStacks.points aW.sourceWhole.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aW.sourceWhole.W.toStack) D ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.sourceWhole.W.toStack) D}),
      Local Y V aV M' r₁ r₂ U i s B →
      Local X W aW M'q (pull r₁) (pull r₂) U' i' s' B' →
      aW.fieldIso.symm (BW.2.2.1.germToFunctionField i'.opensRange
        ((IsOpenImmersion.ΓIsoTop i').hom (representedGlobalSectionsEvaluation U'.1 s'))) =
      ψ (aV.fieldIso.symm (BV.2.2.1.germToFunctionField i.opensRange
        ((IsOpenImmersion.ΓIsoTop i).hom (representedGlobalSectionsEvaluation U.1 s)))) := by
    intro Local M'q pull BV BW U U' i i' hi hi' hn hn' s s' B B' hb hb'
    obtain ⟨T, U₀, t, p, g, z, ht, hp, htgen, hpgen, hT, hU, ⟨e⟩⟩ :=
      ratio_charts_generic aW.sourceWhole aV.sourceWhole aW.source_is_whole
        aV.source_is_whole q.left qPts hqPts hqPtsEq hPullQ B'.2.1 B'.2.2 B.2.1 B.2.2
    obtain ⟨w, hw, hw₁, hw₂, hwreg, hcancel⟩ := hb' T t ht (ratio_chart_mem t B'.1 hT)
    obtain ⟨v, hv, hv₁, hv₂, hvreg, -⟩ := hb U₀ p hp (ratio_chart_mem p B.1 hU)
    let SW : AlgebraicSpaceEtaleObject aW.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj T, t.vcomp (ClosedSubstack.inclusionOver aW.source aW.sourceWhole.W).left,
        compositionRepresentableEtale t _ ht (whole_inclusion_isRepresentableEtale X W aW).1⟩
    let SV : AlgebraicSpaceEtaleObject aV.source.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj U₀, p.vcomp (ClosedSubstack.inclusionOver aV.source aV.sourceWhole.W).left,
        compositionRepresentableEtale p _ hp (whole_inclusion_isRepresentableEtale Y V aV).1⟩
    let hX := aW.sourceWhole.isDeligneMumford
    let hY := aV.sourceWhole.isDeligneMumford
    let sp : (sectionPairPresheaf q.left SV hY hX).obj (op SW) :=
      ⟨AlgSpace.ofScheme.map g, e.symm⟩
    have hreg : globalFunctionsMap (yoneda.map w) s' =
        globalFunctionsMap (yoneda.map g) (globalFunctionsMap (yoneda.map v) s) := by
      exact ratio_regular_pair q.left hY hX M' qPts hqPts hqPtsEq hPullQ SV SW sp r₁ r₂
        (globalFunctionsMap (yoneda.map v) s) (globalFunctionsMap (yoneda.map w) s')
        hv₁ hv₂ hw₁ hw₂ hvreg hwreg hcancel
    obtain ⟨hq⟩ := hqcomm
    exact ratio_field_compare aW aV hψ q ⟨hq.hom.as⟩ t p g z htgen hpgen
      ⟨e.hom.as⟩ i i' v w s s' hv hw hreg


/-- Compatibility of the section-divisor difference formula with pullback along `q`: the ratio of
two nonzero rational sections `t₁, t₂` on `aV.source` gives a unit `f ∈ K(V)^×` such that
`div(t₁) - div(t₂) = div(f)` and `div(q^* t₁) - div(q^* t₂) = div(ψ f)`. -/
@[blueprint "section_divisor_pullback_generically_finite.coeff_q.sub_pullback_principal"]
theorem sectionDivisor_pullback_generically_finite_coeff_q_sub_pullback_principal
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (m : ℤ) (hm1 : 1 ≤ m)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V)
    (q : StackOver.Hom aW.source aV.source)
    (hqcomm : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
          W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            factor.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
            aV.nu.left))))
    (M' : SheafOfModules.{u + 1} (structureSheaf aV.source.X.toSchPseudofunctor))
    (hM' : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M')
    (qPts : dmFiniteTypeProperStacks.points aW.source.X →
      dmFiniteTypeProperStacks.points aV.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X)
      (dmFiniteTypeProperStacks.pointsTopology aV.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) aW.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme aW.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme aV.source.X T
          (Pseudofunctor.StrongTrans.vcomp t q.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points aV.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aV.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology aW.source.X) (qPts ⁻¹' A))
    (t₁ t₂ : rationalSection aV.source.X M')
    (ht₁ : t₁ ≠ zeroRationalSection aV.source.X M')
    (ht₂ : t₂ ≠ zeroRationalSection aV.source.X M')
    (ht₁Pull : @rationalSectionPullback aW.source.X aV.source.X q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ t₁ ≠
      zeroRationalSection aW.source.X _)
    (ht₂Pull : @rationalSectionPullback aW.source.X aV.source.X q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ t₂ ≠
      zeroRationalSection aW.source.X _) :
    let M'q := @rationalSectionPullbackTarget aW.source.X aV.source.X q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M'
    let hM'q := @isInvertible_rationalSectionPullbackTarget aW.source.X aV.source.X q.left
      aW.sourceWhole.isDeligneMumford aV.sourceWhole.isDeligneMumford M' hM'
    let t₁Pull : rationalSection aW.source.X M'q :=
      @rationalSectionPullback aW.source.X aV.source.X q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ t₁
    let t₂Pull : rationalSection aW.source.X M'q :=
      @rationalSectionPullback aW.source.X aV.source.X q.left aW.sourceWhole.isDeligneMumford
        aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ t₂
    ∃ (ψ : substackFunctionField Y V →+* substackFunctionField X W)
      (_ : SubstackFunctionFieldPullback Y X V W factor ψ)
      (f : (substackFunctionField Y V)ˣ),
      @sectionDivisor _ _ _ _ Y V aV M' hM' t₁ ht₁ (m - 1) -
        @sectionDivisor _ _ _ _ Y V aV M' hM' t₂ ht₂ (m - 1) =
        principalDivisor K Y (m - 1) V
          (by rw [sub_add_cancel, if_pos (by omega : 0 ≤ m)]; exact hVdim)
          aV f ∧
      @sectionDivisor _ _ _ _ X W aW M'q hM'q t₁Pull ht₁Pull (m - 1) -
        @sectionDivisor _ _ _ _ X W aW M'q hM'q t₂Pull ht₂Pull (m - 1) =
        principalDivisor K X (m - 1) W
          (by rw [sub_add_cancel, if_pos (by omega : 0 ≤ m)]; exact hWdim)
          aW (Units.map ψ.toMonoidHom f) := by
  classical
  intro M'q hM'q t₁Pull t₂Pull
  obtain ⟨ψ, hψ⟩ := ratio_field_exists W V factor aW aV q hqcomm qPts hqPtsEq hPullQ
  letI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aV.source.X.toSchPseudofunctor) M' := hM'
  letI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf aW.source.X.toSchPseudofunctor) M'q := hM'q
  let BV := selectedCoarseDenseAffineOpen aV.source aV.sourceWhole
  let BW := selectedCoarseDenseAffineOpen aW.source aW.sourceWhole
  have : IsIntegral BV.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aV.source aV.sourceWhole).2.2
  have : IsIntegral BW.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties aW.source aW.sourceWhole).2.2
  have hex : ∀ s : rationalSection aV.source.X M',
      ∃ r : rationalSectionRepresentative aV.source.X M', rationalSection.mk r = s :=
    fun s => rationalSection.inductionOn s (fun r => ⟨r, rfl⟩)
  obtain ⟨r₁, hr₁⟩ := hex t₁
  obtain ⟨r₂, hr₂⟩ := hex t₂
  obtain ⟨U, i, hi, s, lam, hn, he, B, hb, h₁⟩ :=
    ratio_divisor_data Y V aV m hm1
      (by rw [sub_add_cancel, if_pos (by omega : 0 ≤ m)]; exact hVdim)
      M' t₁ t₂ ht₁ ht₂ r₁ r₂ hr₁ hr₂
  let pull := rationalSectionRepresentative.pullback q.left aW.sourceWhole.isDeligneMumford
    aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ
  have hm (t : rationalSectionRepresentative aV.source.X M') :
      rationalSection.mk (pull t) =
        rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
          aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ (rationalSection.mk t) := by
    exact ((congrFun (rationalSectionPullback.eq_def q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ) (rationalSection.mk t)).trans
      (rationalSection.lift_mk _ _ t)).symm
  have hr₁' : rationalSection.mk (pull r₁) = t₁Pull :=
    (hm r₁).trans (congrArg (rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ) hr₁)
  have hr₂' : rationalSection.mk (pull r₂) = t₂Pull :=
    (hm r₂).trans (congrArg (rationalSectionPullback q.left aW.sourceWhole.isDeligneMumford
      aV.sourceWhole.isDeligneMumford M' qPts hqPts hqPtsEq hPullQ) hr₂)
  obtain ⟨U', i', hi', s', lam', hn', he', B', hb', hW⟩ :=
    ratio_divisor_data X W aW m hm1
      (by rw [sub_add_cancel, if_pos (by omega : 0 ≤ m)]; exact hWdim)
      M'q t₁Pull t₂Pull ht₁Pull ht₂Pull (pull r₁) (pull r₂) hr₁' hr₂'
  let f := Units.map aV.fieldIso.symm.toRingHom.toMonoidHom (Units.mk0 lam hn)
  let fW := Units.map aW.fieldIso.symm.toRingHom.toMonoidHom (Units.mk0 lam' hn')
  have hfield : fW = Units.map ψ.toMonoidHom f := by
    apply Units.ext
    change aW.fieldIso.symm lam' = ψ (aV.fieldIso.symm lam)
    letI : IsOpenImmersion i := hi
    letI : IsOpenImmersion i' := hi'
    letI : Nonempty i.opensRange := Nonempty.map (fun x : U.1 =>
      (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
    letI : Nonempty i'.opensRange := Nonempty.map (fun x : U'.1 =>
      (⟨i' x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i'.opensRange)) U'.2.2
    rw [he, he']
    exact ratio_chart_germs W V factor aW aV q hqcomm M' qPts hqPts hqPtsEq hPullQ ψ hψ
      r₁ r₂ U U' i i' s s' B B' hb hb'
  refine ⟨ψ, hψ, f, h₁, ?_⟩
  rw [← hfield]
  exact hW

end HodgeAtoms.Stack
