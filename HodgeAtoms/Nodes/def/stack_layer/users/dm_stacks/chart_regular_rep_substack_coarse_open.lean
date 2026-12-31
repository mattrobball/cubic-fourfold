module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.open_constructible_retrocompact
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.dm_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_transport_composite
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The inverse image of the selected coarse dense affine open of a normalization source is a
 dense representable open substack, and its coarse map factors through that affine open. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_substack.coarse_open"]
theorem chartRegularRep_substack_coarseOpen {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let ASBase : AS.2.2.1 ⟶ B :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let ASStack : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ASBase))
    ∃ (V : StackOver B) (jV : StackOver.Hom V N.source)
      (_hjV : dmStackOpenImmersion N.source V jV)
      (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
      (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
          dmFiniteTypeProperStacks.pointsTopology V.X
        Continuous fV) ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
          fV (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X T (t.vcomp jV.left) s) ∧
        DenseRange fV)
      (q : StackOver.Hom V ASStack)
      (tS : StackInGroupoids.Hom V.X N.sourceWhole.W.toStack),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
        jV.left) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp AS.2.1.left)
        (q.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom
            AS.2.2.2.1))) ∧
      IsTwoCartesian tS q.left AS.2.1.left
        (HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1) := by
  classical
  intro AS ASBase ASStack
  have hProps : IsAffine AS.2.2.1 ∧ Nonempty AS.2.2.1 ∧ IsIntegral AS.2.2.1 :=
    selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole
  clear_value AS
  let S' : StackOver B := N.sourceWhole.W.toStackOver N.source
  have hDM : IsDeligneMumford S'.X := AS.2.2.2.2.1
  have hSep : dmFiniteTypeProperStacks.IsSeparatedStack S' := AS.2.2.2.2.2.1
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack S' := AS.2.2.2.2.2.2.1
  have hCoarse : coarseModuliSpaceDMStack S' hDM hSep hFT AS.1.left AS.2.1.left :=
    AS.2.2.2.2.2.2.2.1
  have hjOpen : (@IsOpenImmersion).presheaf AS.2.2.2.1 := AS.2.2.2.2.2.2.2.2.2.1
  have hjDense : DenseRange (Points.map AS.2.2.2.1) := AS.2.2.2.2.2.2.2.2.2.2
  let πS : StackOver.Hom S' (StackOver.ofAlgSpace AS.1) := AS.2.1
  -- The inclusion `S' ⟶ S` is a fibrewise equivalence, since `S'` is the whole of `S`.
  have hinclEquiv :
      (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    haveI : N.sourceWhole.W.objects.IsClosedUnderMapObj := N.sourceWhole.W.isClosedUnderMapObj
    show ((N.sourceWhole.W.objects.prop (.mk (op T))).ι).IsEquivalence
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro X Y f g h
      apply CategoryTheory.ObjectProperty.hom_ext
      rw [CategoryTheory.ObjectProperty.ι_map, CategoryTheory.ObjectProperty.ι_map] at h
      exact h
    · intro X Y f
      refine ⟨CategoryTheory.ObjectProperty.homMk f, ?_⟩
      rw [CategoryTheory.ObjectProperty.ι_map]
      rfl
    · intro x
      exact ⟨⟨x, by rw [N.source_is_whole]; trivial⟩, ⟨Iso.refl _⟩⟩
  have hEquiv := equivalence_invariance
    (ClosedSubstack.inclusionOver N.source N.sourceWhole.W) hinclEquiv
  have hSepS : dmFiniteTypeProperStacks.IsSeparatedStack N.source := hEquiv.2.2.1.mp hSep
  have hFtS : dmFiniteTypeProperStacks.IsFiniteTypeStack N.source := hEquiv.1.mp hFT
  have hDMS : IsDeligneMumford N.source.X := by
    have hdiagS' : IsAlgebraicStack S'.X ∧
        ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) S'.X)
          (R : SpaceRep a b),
          ∃ π : EtalePresentation R.isomSpace,
            FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
              LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) :=
      ⟨hDM.isAlgebraicStack, unramified_diagonal_of_dm S'.X hDM⟩
    have hdiagS := equivalence_invariance_dm_diagonal
      (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left hinclEquiv hdiagS'
    exact etale_atlas_of_unramified_diagonal N.source.X hdiagS.1 hdiagS.2
  -- The coarse-open preimage in `S'`: open and dense.
  have hOpenDense := coarsePairPointPreimage_open_dense N.source N.sourceWhole AS.1.left
    hDM hSep hFT πS.left hCoarse AS.2.2.1 hProps AS.2.2.2.1 hjOpen hjDense
    ⟨AS.2.2.1, hProps.1, hProps.2.1⟩ (𝟙 AS.2.2.1)
  rw [yoneda.map_id, Category.id_comp] at hOpenDense
  set O : Set (dmFiniteTypeProperStacks.points S'.X) :=
    coarseOpenPointPreimage πS.left AS.2.2.2.1 with hOdef
  have hOopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology S'.X) O := hOpenDense.1
  have hOdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology S'.X) O := hOpenDense.2
  have hretro : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack),
      IsRetrocompact ((fun s : T =>
        dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack T t s) ⁻¹' O) := by
    intro T t
    let u : yoneda.obj T ⟶ AS.1.left.obj := homOfStrongTrans (t.vcomp πS.left)
    have hSepM : IsSeparatedHom AS.1.hom.hom :=
      coarseModuliSpace_isSeparatedHom S' hDM hSep hFT AS.1.left πS.left hCoarse AS.1.hom
        ⟨by
          have hEq : πS.left.vcomp (HodgeAtoms.Stack.ofPresheafHom AS.1.hom.hom) =
              S'.toBase := Over.w πS
          exact hEq ▸ Pseudofunctor.StrongTrans.Modification.id _⟩
    have hΔ : MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion)
        (Limits.pullback.diagonal AS.1.hom.hom) := hSepM
    let bT : T ⟶ B := yoneda.preimage (homOfStrongTrans (t.vcomp S'.toBase))
    have huB : u ≫ AS.1.hom.hom = yoneda.map bT := by
      have h1 : (t.vcomp πS.left) ≫ (HodgeAtoms.Stack.ofPresheafHom AS.1.hom.hom) =
          t.vcomp S'.toBase := by
        apply strongTrans_eq_of_pt
        intro W x
        exact πS.str_app W ((t.app (.mk (op W))).toFunctor.obj x)
      have hg : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom AS.1.hom.hom) =
          AS.1.hom.hom := by
        ext c x
        rfl
      have h2 := homOfStrongTrans_functorial.2.1 (t.vcomp πS.left)
        (HodgeAtoms.Stack.ofPresheafHom AS.1.hom.hom)
      rw [hg] at h2
      show homOfStrongTrans (t.vcomp πS.left) ≫ AS.1.hom.hom =
        yoneda.map (yoneda.preimage (homOfStrongTrans (t.vcomp S'.toBase)))
      rw [yoneda.map_preimage]
      exact h2.symm.trans (congrArg homOfStrongTrans h1)
    have hjB : AS.2.2.2.1 ≫ AS.1.hom.hom = yoneda.map ASBase := by
      show AS.2.2.2.1 ≫ AS.1.hom.hom =
        yoneda.map (yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom))
      exact (yoneda.map_preimage _).symm
    let hf := hjOpen.rep
    let W : Scheme.{u} := hf.pullback u
    let snd : W ⟶ T := hf.snd u
    have hclaim : ∀ s : T, coarseOpenPointMap πS.left
          (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack T t s) =
        Points.map u (schemePoint T s) := by
      intro s
      have hpt : pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
            (((S'.X.toSchPseudofunctor.map
              (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((t.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))))) =
          u.app (op (Spec (T.residueField s))) (T.fromSpecResidueField s) := by
        have hobj : ((schemeStack T).toSchPseudofunctor.map
              (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) =
            (show ULift.{u + 1} (Discrete (Spec (T.residueField s) ⟶ T)) from
              ⟨⟨T.fromSpecResidueField s⟩⟩) := by
          change (show ULift.{u + 1} (Discrete (Spec (T.residueField s) ⟶ T)) from
              ⟨⟨CategoryTheory.CategoryStruct.comp (T.fromSpecResidueField s) (𝟙 T)⟩⟩) = _
          rw [Category.comp_id]
        have e1 : (πS.left.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
              (((S'.X.toSchPseudofunctor.map
                (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
                ((t.app (.mk (op T))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))))
            ≅ ((t.vcomp πS.left).app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Spec (T.residueField s) ⟶ T)) from
                ⟨⟨T.fromSpecResidueField s⟩⟩) :=
          (πS.left.app _).toFunctor.mapIso
              (((Cat.Hom.toNatIso (t.naturality (T.fromSpecResidueField s).op.toLoc)).app
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).symm) ≪≫
            eqToIso (congrArg _ (congrArg _ hobj))
        exact hom_eq AS.1.left.obj e1.hom
      erw [dmFiniteTypeProperStacks_pointOfScheme, schemePoint_eq, Points.map_mk,
        StackPoints.ofScheme_eq_ofObj]
      change Points.mk (⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
            (((S'.X.toSchPseudofunctor.map
              (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((t.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))))⟩ :
            FieldPoint AS.1.left.obj) =
        Points.mk (⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app (op (Spec (T.residueField s))) (T.fromSpecResidueField s)⟩ :
            FieldPoint AS.1.left.obj)
      exact Points.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, by simpa using hpt⟩
    have hpre : (fun s : T =>
          dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack T t s) ⁻¹' O =
        Set.range ⇑snd := by
      ext s
      show coarseOpenPointMap πS.left
          (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack T t s) ∈
        Set.range (Points.map AS.2.2.2.1) ↔ s ∈ Set.range ⇑(hf.snd u)
      rw [hclaim s, ← chartPreimage_eq_sndRange AS.2.2.2.1 hjOpen.rep u]
      exact Iff.rfl
    -- The pullback scheme `W` maps to `T ×_B V_S` by a closed immersion.
    let P : Scheme.{u} := Limits.pullback bT ASBase
    let ψ : yoneda.obj P ⟶ Limits.pullback AS.1.hom.hom AS.1.hom.hom :=
      Limits.pullback.lift (yoneda.map (Limits.pullback.fst bT ASBase) ≫ u)
        (yoneda.map (Limits.pullback.snd bT ASBase) ≫ AS.2.2.2.1) (by
          rw [Category.assoc, Category.assoc, huB, hjB]
          exact (CategoryTheory.Functor.map_comp yoneda (Limits.pullback.fst bT ASBase) bT).symm.trans
            ((congrArg yoneda.map (Limits.pullback.condition (f := bT) (g := ASBase))).trans
              (CategoryTheory.Functor.map_comp yoneda (Limits.pullback.snd bT ASBase) ASBase)))
    set θ : W ⟶ P := Limits.pullback.lift snd (hf.fst' u) (by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, ← huB, ← hjB]
      exact congrArg (· ≫ AS.1.hom.hom) (hf.isPullback' u).w.symm) with hθdef
    have hθfst : ∀ w : W, (Limits.pullback.fst bT ASBase) (θ w) = snd w := by
      intro w
      rw [hθdef, ← Scheme.Hom.comp_apply, Limits.pullback.lift_fst]
    have hθclosed : AlgebraicGeometry.IsClosedImmersion θ := by
      have hψΔ : MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion)
          (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ) := by
        refine ⟨(yoneda.relativelyRepresentable).pullback_snd _ _ hΔ.1, ?_⟩
        intro a b g fst snd hsnd
        exact hΔ.2 (g ≫ ψ) (fst ≫ Limits.pullback.fst _ _) snd
          (hsnd.paste_horiz (IsPullback.of_hasPullback _ _))
      let isoW : yoneda.obj W ≅ Limits.pullback AS.2.2.2.1 u :=
        (hf.isPullback' u).isoIsPullback _ _ (IsPullback.of_hasPullback AS.2.2.2.1 u)
      let isoP : yoneda.obj P ≅ Limits.pullback (yoneda.map bT) (yoneda.map ASBase) :=
        (IsPullback.map yoneda (IsPullback.of_hasPullback bT ASBase)).isoIsPullback _ _
          (IsPullback.of_hasPullback (yoneda.map bT) (yoneda.map ASBase))
      let pm : Limits.pullback AS.2.2.2.1 u ⟶
          Limits.pullback (yoneda.map bT) (yoneda.map ASBase) :=
        Limits.pullback.lift (Limits.pullback.snd AS.2.2.2.1 u)
          (Limits.pullback.fst AS.2.2.2.1 u)
          ((congrArg (Limits.pullback.snd AS.2.2.2.1 u ≫ ·) huB.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ AS.1.hom.hom)
                (Limits.pullback.condition (f := AS.2.2.2.1) (g := u)).symm).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (Limits.pullback.fst AS.2.2.2.1 u ≫ ·) hjB)))))
      let isoQ : Limits.pullback (Limits.pullback.diagonal AS.1.hom.hom) ψ ≅
          Limits.pullback AS.2.2.2.1 u := by
        refine { hom := ?_, inv := ?_, hom_inv_id := ?_, inv_hom_id := ?_ }
        · exact Limits.pullback.lift
            (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase))
            (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) (by
              calc (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase)) ≫
                    AS.2.2.2.1
                  = Limits.pullback.snd _ ψ ≫
                      (yoneda.map (Limits.pullback.snd bT ASBase) ≫ AS.2.2.2.1) :=
                    Category.assoc _ _ _
                _ = Limits.pullback.snd _ ψ ≫
                      (ψ ≫ Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom) :=
                    congrArg (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ ≫ ·)
                      (Limits.pullback.lift_snd _ _ _).symm
                _ = (Limits.pullback.snd _ ψ ≫ ψ) ≫
                      Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom :=
                    (Category.assoc _ _ _).symm
                _ = (Limits.pullback.fst _ ψ ≫ Limits.pullback.diagonal AS.1.hom.hom) ≫
                      Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom :=
                    congrArg (· ≫ Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom)
                      (Limits.pullback.condition
                        (f := Limits.pullback.diagonal AS.1.hom.hom) (g := ψ)).symm
                _ = Limits.pullback.fst _ ψ := by
                    rw [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
                _ = (Limits.pullback.fst _ ψ ≫ Limits.pullback.diagonal AS.1.hom.hom) ≫
                      Limits.pullback.fst AS.1.hom.hom AS.1.hom.hom := by
                    rw [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
                _ = (Limits.pullback.snd _ ψ ≫ ψ) ≫
                      Limits.pullback.fst AS.1.hom.hom AS.1.hom.hom :=
                    congrArg (· ≫ Limits.pullback.fst AS.1.hom.hom AS.1.hom.hom)
                      (Limits.pullback.condition
                        (f := Limits.pullback.diagonal AS.1.hom.hom) (g := ψ))
                _ = Limits.pullback.snd _ ψ ≫
                      (ψ ≫ Limits.pullback.fst AS.1.hom.hom AS.1.hom.hom) :=
                    Category.assoc _ _ _
                _ = Limits.pullback.snd _ ψ ≫
                      (yoneda.map (Limits.pullback.fst bT ASBase) ≫ u) :=
                    congrArg (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ ≫ ·)
                      (Limits.pullback.lift_fst _ _ _)
                _ = (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) ≫ u :=
                    (Category.assoc _ _ _).symm)
        · exact Limits.pullback.lift
            (Limits.pullback.fst AS.2.2.2.1 u ≫ AS.2.2.2.1)
            (pm ≫ isoP.inv) (by
              apply Limits.pullback.hom_ext <;>
                simp [pm, ψ, isoP,
                  Limits.pullback.condition (f := AS.2.2.2.1) (g := u)])
        · apply Limits.pullback.hom_ext
          · calc (Limits.pullback.lift
                  (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase))
                  (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) _
                ≫ Limits.pullback.lift
                  (Limits.pullback.fst AS.2.2.2.1 u ≫ AS.2.2.2.1) (pm ≫ isoP.inv) _)
                ≫ Limits.pullback.fst _ ψ
                = Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase) ≫
                    AS.2.2.2.1 := by
                  simp [pm, ψ, isoP]
              _ = Limits.pullback.snd _ ψ ≫
                    (ψ ≫ Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom) :=
                  congrArg (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ ≫ ·)
                    (Limits.pullback.lift_snd _ _ _).symm
              _ = (Limits.pullback.snd _ ψ ≫ ψ) ≫
                    Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom :=
                  (Category.assoc _ _ _).symm
              _ = (Limits.pullback.fst _ ψ ≫ Limits.pullback.diagonal AS.1.hom.hom) ≫
                    Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom :=
                  congrArg (· ≫ Limits.pullback.snd AS.1.hom.hom AS.1.hom.hom)
                    (Limits.pullback.condition
                      (f := Limits.pullback.diagonal AS.1.hom.hom) (g := ψ)).symm
              _ = Limits.pullback.fst _ ψ := by simp
          · calc (Limits.pullback.lift
                  (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase))
                  (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) _
                ≫ Limits.pullback.lift
                  (Limits.pullback.fst AS.2.2.2.1 u ≫ AS.2.2.2.1) (pm ≫ isoP.inv) _)
                ≫ Limits.pullback.snd _ ψ
                = Limits.pullback.lift
                    (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase))
                    (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) _ ≫
                  (pm ≫ isoP.inv) :=
                    (Category.assoc _ _ _).trans
                      (congrArg ((Limits.pullback.lift
                        (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ ≫
                          yoneda.map (Limits.pullback.snd bT ASBase))
                        (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ ≫
                          yoneda.map (Limits.pullback.fst bT ASBase)) _) ≫ ·)
                        (Limits.pullback.lift_snd _ _ _))
              _ = (Limits.pullback.lift
                    (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.snd bT ASBase))
                    (Limits.pullback.snd _ ψ ≫ yoneda.map (Limits.pullback.fst bT ASBase)) _
                  ≫ pm) ≫ isoP.inv :=
                    (Category.assoc _ _ _).symm
              _ = (Limits.pullback.snd _ ψ ≫ isoP.hom) ≫ isoP.inv :=
                    congrArg (· ≫ isoP.inv) (by
                      apply Limits.pullback.hom_ext <;> simp [pm, ψ, isoP])
              _ = Limits.pullback.snd _ ψ := by simp
        · apply Limits.pullback.hom_ext <;> simp [pm, isoP]
      have hcomm : yoneda.map θ =
          isoW.hom ≫ isoQ.inv ≫ Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ := by
        apply (CategoryTheory.cancel_mono isoP.hom).mp
        apply Limits.pullback.hom_ext <;>
          simp only [hθdef, snd, pm, ψ, isoP, isoW, isoQ, huB, hjB,
            ← CategoryTheory.Functor.map_comp, (hf.map_fst' u),
            Limits.pullback.condition (f := AS.2.2.2.1) (g := u),
            Limits.pullback.condition (f := Limits.pullback.diagonal AS.1.hom.hom) (g := ψ),
            (hf.isPullback' u).w,
            CategoryTheory.IsPullback.isoIsPullback_hom_fst,
            CategoryTheory.IsPullback.isoIsPullback_hom_snd,
            CategoryTheory.IsPullback.isoIsPullback_inv_fst,
            CategoryTheory.IsPullback.isoIsPullback_inv_snd,
            Limits.pullback.lift_fst, Limits.pullback.lift_snd,
            CategoryTheory.Iso.hom_inv_id, CategoryTheory.Iso.inv_hom_id,
            CategoryTheory.Category.assoc,
            CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
      have hpres : MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion)
          (yoneda.map θ) := by
        haveI : (MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion)).RespectsIso :=
          MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion)
            (F := yoneda)
        have harr := (MorphismProperty.arrow_mk_iso_iff
          (P := MorphismProperty.presheaf (@AlgebraicGeometry.IsClosedImmersion))
          (Arrow.isoMk' (yoneda.map θ)
            (Limits.pullback.snd (Limits.pullback.diagonal AS.1.hom.hom) ψ)
            (isoW.trans isoQ.symm) (Iso.refl _) (by simpa using hcomm.symm))).mpr hψΔ
        exact harr
      exact MorphismProperty.relative_map_iff.mp hpres
    rw [hpre]
    intro U hUcompact hUopen
    haveI : IsAffine AS.2.2.1 := hProps.1
    haveI : QuasiCompact ASBase := inferInstance
    have hpr1qc : QuasiCompact (Limits.pullback.fst bT ASBase) := inferInstance
    have hCcompact : IsCompact ((Limits.pullback.fst bT ASBase) ⁻¹' U ∩ Set.range ⇑θ) :=
      (hpr1qc.isCompact_preimage U hUopen hUcompact).inter_right
        hθclosed.isClosedEmbedding.isClosed_range
    have hEq : Set.range ⇑snd ∩ U =
        (Limits.pullback.fst bT ASBase) '' ((Limits.pullback.fst bT ASBase) ⁻¹' U ∩
          Set.range ⇑θ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨⟨w, hw⟩, hxU⟩
        exact ⟨θ w, ⟨by rw [hθfst, hw]; exact hxU, ⟨w, rfl⟩⟩,
          by rw [hθfst]; exact hw⟩
      · rintro ⟨c, ⟨hcU, ⟨w, rfl⟩⟩, rfl⟩
        exact ⟨⟨w, (hθfst w).symm⟩, hcU⟩
    rw [hEq]
    exact hCcompact.image (Limits.pullback.fst bT ASBase).continuous
  obtain ⟨V, i, f, hiOpen, hfcompat, hfrange, hfld⟩ :=
    exists_openSubstack_of_isOpen N.source hSepS hFtS hDMS N.sourceWhole.W O hOopen hretro
  -- The open immersion into `S` and its point map.
  let jV : StackOver.Hom V N.source := StackOver.Hom.mk'
    (i.left.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) (by
      intro T x
      exact ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).str_app T _).trans
        (i.str_app T x))
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
    dmFiniteTypeProperStacks.pointsTopology V.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology V.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.toOver.left
  let fIncl : dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack →
      dmFiniteTypeProperStacks.points N.source.X := N.sourceWhole.W.pointsMap
  obtain ⟨fV, hfVcont, hfVcompat⟩ := points_map_continuous jV.left
  have hfInclCont : @Continuous _ _
      (dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology N.source.X) fIncl :=
    (ClosedSubstack.pointsMap_embedding N.sourceWhole.W).continuous
  have hfInclSurj : Function.Surjective fIncl :=
    ClosedSubstack.pointsMap_surjective_of_objects_top _ N.source_is_whole
  have hfInclCompat : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack) (s : T),
      fIncl (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme N.source.X T
          (t.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) s := by
    intro T t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    rfl
  have hfCont' : @Continuous (StackPoints V.X) (StackPoints N.sourceWhole.W.toStack)
      (StackPoints.instTopologicalSpace V.X)
      (StackPoints.instTopologicalSpace N.sourceWhole.W.toStack) f := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    refine continuous_coinduced_dom.2 ?_
    have hfun : f ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p i.left) := by
      funext s
      exact hfcompat U p s
    exact hfun.symm ▸ continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p i.left)
        continuous_coinduced_rng)
  have hfCont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology V.X)
      (dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack) f := hfCont'
  have hfVeq : fV = fIncl ∘ f := by
    obtain ⟨w, _hw, huniq⟩ := points_map_continuous_existsUnique jV.left
    have hcomp : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology V.X)
          (dmFiniteTypeProperStacks.pointsTopology N.source.X) (fIncl ∘ f) ∧
        ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
          (fIncl ∘ f) (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X T (t.vcomp jV.left) s := by
      refine ⟨hfInclCont.comp hfCont, fun T t s => ?_⟩
      show fIncl (f (dmFiniteTypeProperStacks.pointOfScheme V.X T t s)) = _
      rw [hfcompat T t s, hfInclCompat T (t.vcomp i.left) s,
        dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      rfl
    exact (huniq fV ⟨hfVcont, hfVcompat⟩).trans (huniq (fIncl ∘ f) hcomp).symm
  have hfVdense : DenseRange fV := by
    rw [hfVeq]
    have hdense : Dense (Set.range f) := by
      rw [hfrange]
      exact hOdense
    intro y
    obtain ⟨x, hx⟩ := hfInclSurj y
    have hx2 : x ∈ closure (Set.range f) := hdense x
    have h2 : fIncl x ∈ closure (fIncl '' Set.range f) :=
      image_closure_subset_closure_image hfInclCont ⟨x, hx2, rfl⟩
    rw [hx, ← Set.range_comp] at h2
    exact h2
  have hjVopen : dmStackOpenImmersion N.source V jV :=
    ⟨hDMS, hiOpen.2.1, hSepS, hiOpen.2.2.2.1, hFtS, hiOpen.2.2.2.2.2.1,
      representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right i.left hiOpen.2.2.2.2.2.2
        (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left hinclEquiv⟩
  -- The map from the open substack of `M` to `M`.
  let φj : StackInGroupoids.Hom (schemeStack AS.2.2.1) (ofAlgSpace AS.1.left) :=
    HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1
  have hφjrep : representableOpenImmersion (ofAlgSpace AS.1.left).toSchPseudofunctor
      (schemeStack AS.2.2.1).toSchPseudofunctor φj := by
    rw [representableOpenImmersion_iff]
    refine ⟨fun X => inferInstance, fun X => inferInstance, fun T t => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u : yoneda.obj T ⟶ AS.1.left.obj,
        t = HodgeAtoms.Stack.ofPresheafHom u :=
      ⟨homOfStrongTrans t, by
        apply strongTrans_eq_of_pt
        intro W x
        obtain ⟨⟨g⟩⟩ := x
        rfl⟩
    let W : Scheme.{u} := hjOpen.rep.pullback u
    let e := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq (hjOpen.rep.isPullback' u).w
    let liftT := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} φj (HodgeAtoms.Stack.ofPresheafHom u)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.fst' u)))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.snd u))) e
    let R : SpaceRep φj (HodgeAtoms.Stack.ofPresheafHom u) :=
      SpaceRep.mk (yoneda.obj W) (AlgSpace.ofScheme.obj W).property
        (fun b => TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} φj
          (HodgeAtoms.Stack.ofPresheafHom u)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.fst' u)))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.snd u))) e ⟨b⟩)
        (fun b => TauCeti.Stack.twoFiberProduct.isEquivalence_lift_ofPresheafMap_app e
          (hjOpen.rep.isPullback' u) ⟨b⟩)
        (fun u' => TauCeti.Stack.twoFiberProduct.liftNaturality.{u + 1, u} φj
          (HodgeAtoms.Stack.ofPresheafHom u)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.fst' u)))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.snd u))) e u'.toLoc)
    refine ⟨R, ?_⟩
    refine ⟨W, Iso.refl _, ?_⟩
    have htoBase : yoneda.preimage R.toBase = hjOpen.rep.snd u := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      ext S g
      change Pseudofunctor.ofPresheaf.objEquiv S
          ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} φj
            (HodgeAtoms.Stack.ofPresheafHom u)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.fst' u)))
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (hjOpen.rep.snd u))) e
            ⟨S⟩).obj ⟨⟨g⟩⟩).snd = _
      exact Eq.refl _
    show IsOpenImmersion (yoneda.preimage R.toBase)
    rw [htoBase]
    exact hjOpen.property_snd u
  let qStack : StackOver.Hom ASStack (StackOver.ofAlgSpace AS.1) :=
    StackOver.Hom.mk' φj (by
      intro T x
      obtain ⟨⟨a⟩⟩ := x
      change AS.1.hom.hom.app (op T) (AS.2.2.2.1.app (op T) a) =
        (yoneda.map (yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom))).app (op T) a
      rw [yoneda.map_preimage]
      rfl)
  let pStack : StackOver.Hom V (StackOver.ofAlgSpace AS.1) := StackOver.Hom.mk'
    (i.left.vcomp πS.left) (by
      intro T x
      exact (πS.str_app T _).trans (i.str_app T x))
  have hfiber : ∀ T, ((StackOver.twoFibreProductFst pStack qStack).left.app T).toFunctor.IsEquivalence := by
    intro T
    obtain ⟨Sop⟩ := T
    let S : Scheme.{u} := Sop.unop
    have hmono : Mono AS.2.2.2.1 :=
      MorphismProperty.presheaf_mono_of_le (P := @AlgebraicGeometry.IsOpenImmersion)
        (by intro X Y f hf; haveI := hf; exact inferInstance) hjOpen
    show (CategoryTheory.Limits.CategoricalPullback.π₁ (pStack.left.app ⟨Sop⟩).toFunctor
      (qStack.left.app ⟨Sop⟩).toFunctor).IsEquivalence
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro X Y f g h
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · convert h using 1 <;> first | exact HEq.rfl | exact Eq.refl _
      · haveI : Subsingleton (X.snd ⟶ Y.snd) :=
          ⟨fun a b => Discrete.hom_eq⟩
        exact Subsingleton.elim _ _
    · intro X Y f
      have hψ : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj X.fst) =
          pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj Y.fst) :=
        hom_eq AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.map f)
      have hX : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj X.fst) =
          AS.2.2.2.1.app (op S) X.snd.down.as :=
        hom_eq AS.1.left.obj X.iso.hom
      have hY : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj Y.fst) =
          AS.2.2.2.1.app (op S) Y.snd.down.as :=
        hom_eq AS.1.left.obj Y.iso.hom
      have hjk : AS.2.2.2.1.app (op S) X.snd.down.as =
          AS.2.2.2.1.app (op S) Y.snd.down.as :=
        hX.symm.trans (hψ.trans hY)
      have ha : X.snd.down.as = Y.snd.down.as := by
        have h1 : yoneda.map X.snd.down.as ≫ AS.2.2.2.1 =
            yoneda.map Y.snd.down.as ≫ AS.2.2.2.1 := by
          apply yonedaEquiv.injective
          show AS.2.2.2.1.app (op S) X.snd.down.as = AS.2.2.2.1.app (op S) Y.snd.down.as
          exact hjk
        have h2 := (cancel_mono AS.2.2.2.1).mp h1
        exact congrArg (fun φ => φ.app (op S) (𝟙 S)) h2
      exact ⟨⟨f, eqToHom (ULift.ext (Discrete.ext ha)),
        by
          haveI : Subsingleton ((pStack.left.app ⟨Sop⟩).toFunctor.obj X.fst ⟶
              (qStack.left.app ⟨Sop⟩).toFunctor.obj Y.snd) :=
            ⟨fun a b => Discrete.hom_eq⟩
          exact Subsingleton.elim _ _⟩, Eq.refl _⟩
    · intro v
      let tv : StackInGroupoids.Hom (schemeStack S) V.X :=
        (StackInGroupoids.yonedaEquiv S V.X).inverse.obj
          (show V.X.toSchPseudofunctor.obj ⟨op S⟩ from v)
      obtain ⟨fj, hfjcont, hfjcompat⟩ := points_map_continuous φj
      obtain ⟨eM, heM⟩ := points_space_agreement_homeomorph AS.1.left
      obtain ⟨eV, heV⟩ := points_space_agreement_homeomorph (AlgSpace.ofScheme.obj AS.2.2.1)
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace AS.1.left)) :=
        dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack AS.2.2.1)) :=
        dmFiniteTypeProperStacks.pointsTopology _
      letI : TopologicalSpace
          (dmFiniteTypeProperStacks.points (ofAlgSpace (AlgSpace.ofScheme.obj AS.2.2.1))) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hφjmap : fj = eM ∘ Points.map AS.2.2.2.1 ∘ eV.symm := by
        obtain ⟨w, _hw, huniq⟩ := points_map_continuous_existsUnique φj
        have hcomp : Continuous (eM ∘ Points.map AS.2.2.2.1 ∘ eV.symm) ∧
            ∀ (T' : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T') (schemeStack AS.2.2.1))
              (s : T'), (eM ∘ Points.map AS.2.2.2.1 ∘ eV.symm)
                (dmFiniteTypeProperStacks.pointOfScheme (schemeStack AS.2.2.1) T' t s) =
              dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace AS.1.left) T'
                (t.vcomp φj) s := by
          refine ⟨(eM.continuous.comp (pointsMap_continuous AS.2.2.2.1)).comp eV.symm.continuous,
            fun T' t s => ?_⟩
          have ht : t = HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans t) := by
            apply strongTrans_eq_of_pt
            intro W x
            obtain ⟨⟨g⟩⟩ := x
            rfl
          have h1 : eV.symm (dmFiniteTypeProperStacks.pointOfScheme (schemeStack AS.2.2.1) T' t s) =
              Points.map (homOfStrongTrans t) (schemePoint T' s) := by
            apply EquivLike.injective eV
            rw [show eV (eV.symm (dmFiniteTypeProperStacks.pointOfScheme
                (schemeStack AS.2.2.1) T' t s)) =
              dmFiniteTypeProperStacks.pointOfScheme (schemeStack AS.2.2.1) T' t s from
              Homeomorph.apply_symm_apply eV _]
            rw [dmFiniteTypeProperStacks_pointOfScheme, schemePoint_eq, Points.map_mk]
            erw [heV]
            change (StackPoints.ofScheme t s : StackPoints (schemeStack AS.2.2.1)) =
              Quot.mk _ ⟨Spec (T'.residueField s), ⟨T'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                ⟨⟨(homOfStrongTrans t).app (op (Spec (T'.residueField s)))
                  (T'.fromSpecResidueField s)⟩⟩⟩
            apply Quot.sound
            exact ⟨Spec (T'.residueField s), ⟨T'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              𝟙 _, 𝟙 _, ⟨eqToIso (congrArg _ (ULift.ext (Discrete.ext
                (by
                simp [homOfStrongTrans]
                change pt (yoneda.obj AS.2.2.1) (((schemeStack AS.2.2.1).toSchPseudofunctor.map (T'.fromSpecResidueField s).op.toLoc).toFunctor.obj (((t.app (.mk (op T'))).toFunctor.obj ⟨⟨𝟙 T'⟩⟩))) =
                  pt (yoneda.obj AS.2.2.1) (((t.app (.mk (op (Spec (T'.residueField s))))).toFunctor.obj ⟨⟨T'.fromSpecResidueField s⟩⟩))
                exact Eq.symm (hom_eq (yoneda.obj AS.2.2.1) ((t.naturality (T'.fromSpecResidueField s).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T'⟩⟩))))))⟩⟩
          show eM (Points.map AS.2.2.2.1 (eV.symm _)) = _
          rw [h1, ← pointsMap_comp, schemePoint_eq, Points.map_mk, heM,
            dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj]
          apply Quot.sound
          refine ⟨Spec (T'.residueField s), ⟨T'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, 𝟙 _, ⟨?_⟩⟩
          exact eqToIso (congrArg _ (ULift.ext (Discrete.ext
            (by
            try simp [homOfStrongTrans]
            change pt AS.1.left.obj ((φj.app (.mk (op (Spec (T'.residueField s))))).toFunctor.obj (((t.app (.mk (op (Spec (T'.residueField s))))).toFunctor.obj ⟨⟨T'.fromSpecResidueField s⟩⟩))) =
              pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map (T'.fromSpecResidueField s).op.toLoc).toFunctor.obj (((t.vcomp φj).app (.mk (op T'))).toFunctor.obj ⟨⟨𝟙 T'⟩⟩))
            exact Eq.trans (hom_eq AS.1.left.obj ((φj.app (.mk (op (Spec (T'.residueField s))))).toFunctor.map ((t.naturality (T'.fromSpecResidueField s).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T'⟩⟩))) (hom_eq AS.1.left.obj ((φj.naturality (T'.fromSpecResidueField s).op.toLoc).hom.toNatTrans.app (((t.app (.mk (op T'))).toFunctor.obj ⟨⟨𝟙 T'⟩⟩))))))))
        exact (huniq fj ⟨hfjcont, hfjcompat⟩).trans (huniq _ hcomp).symm
      have hclaimA : ∀ s : S, coarseOpenPointMap πS.left
            (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S
              (tv.vcomp i.left) s) =
          Points.map (homOfStrongTrans ((tv.vcomp i.left).vcomp πS.left)) (schemePoint S s) := by
        intro s
        have hpt : pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
              (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from ((tv.vcomp i.left).app (.mk (op S))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))))) =
            (homOfStrongTrans ((tv.vcomp i.left).vcomp πS.left)).app
              (op (Spec (S.residueField s))) (S.fromSpecResidueField s) := by
          have hobj : ((schemeStack S).toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) =
              (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                ⟨⟨S.fromSpecResidueField s⟩⟩) := by
            change (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                ⟨⟨CategoryTheory.CategoryStruct.comp (S.fromSpecResidueField s) (𝟙 S)⟩⟩) = _
            rw [Category.comp_id]
          have e1 : (πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                  (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                  (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from ((tv.vcomp i.left).app (.mk (op S))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))))
              ≅ (((tv.vcomp i.left).vcomp πS.left).app
                  (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                  ⟨⟨S.fromSpecResidueField s⟩⟩) :=
            (πS.left.app _).toFunctor.mapIso
                (((Cat.Hom.toNatIso ((tv.vcomp i.left).naturality
                  (S.fromSpecResidueField s).op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)).symm) ≪≫
              eqToIso (congrArg (fun x => (πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (S.residueField s))⟩ from
                  ((tv.vcomp i.left).app (.mk (op (Spec (S.residueField s))))).toFunctor.obj x)) hobj)
          exact hom_eq AS.1.left.obj e1.hom
        erw [dmFiniteTypeProperStacks_pointOfScheme, schemePoint_eq, Points.map_mk,
          StackPoints.ofScheme_eq_ofObj]
        change Points.mk (⟨Spec (S.residueField s),
            ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
              (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from ((tv.vcomp i.left).app (.mk (op S))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)))))⟩ :
              FieldPoint AS.1.left.obj) =
          Points.mk (⟨Spec (S.residueField s),
            ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (homOfStrongTrans ((tv.vcomp i.left).vcomp πS.left)).app
              (op (Spec (S.residueField s))) (S.fromSpecResidueField s)⟩ :
              FieldPoint AS.1.left.obj)
        exact Points.sound ⟨Spec (S.residueField s),
          ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, by simpa using hpt⟩
      obtain ⟨OT, hOTcarrier⟩ := chartRegularRep_openRestriction_openSubset φj hφjrep fj
        hfjcompat S ((tv.vcomp i.left).vcomp πS.left)
      have hOT : OT = ⊤ := by
        ext s
        rw [hOTcarrier]
        show (∃ w, fj w = dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace AS.1.left) S
          ((tv.vcomp i.left).vcomp πS.left) s) ↔ s ∈ (⊤ : S.Opens)
        simp only [TopologicalSpace.Opens.mem_top, iff_true]
        have hmem : dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S
            (tv.vcomp i.left) s ∈ O := by
          rw [← hfrange]
          exact ⟨dmFiniteTypeProperStacks.pointOfScheme V.X S tv s, hfcompat S tv s⟩
        obtain ⟨w0, hw0⟩ : ∃ w0, Points.map AS.2.2.2.1 w0 =
            coarseOpenPointMap πS.left
              (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S
                (tv.vcomp i.left) s) := hmem
        refine ⟨eV w0, ?_⟩
        rw [hφjmap]
        show eM (Points.map AS.2.2.2.1 (eV.symm (eV w0))) = _
        calc eM (Points.map AS.2.2.2.1 (eV.symm (eV w0)))
            = eM (Points.map AS.2.2.2.1 w0) :=
              congrArg (fun x => eM (Points.map AS.2.2.2.1 x))
                (Homeomorph.symm_apply_apply eV w0)
          _ = eM (coarseOpenPointMap πS.left
                (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S
                  (tv.vcomp i.left) s)) :=
              congrArg (fun x => eM x) hw0
          _ = eM (Points.map (homOfStrongTrans ((tv.vcomp i.left).vcomp πS.left))
                (schemePoint S s)) :=
              congrArg (fun x => eM x) (hclaimA s)
          _ = dmFiniteTypeProperStacks.pointOfScheme (ofAlgSpace AS.1.left) S
                ((tv.vcomp i.left).vcomp πS.left) s := by
              rw [schemePoint_eq, Points.map_mk, heM,
                dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj]
              apply Quot.sound
              refine ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                𝟙 _, 𝟙 _, ⟨?_⟩⟩
              exact eqToIso (congrArg _ (ULift.ext (Discrete.ext
                (by
              simp [homOfStrongTrans]
              change pt AS.1.left.obj ((((tv.vcomp i.left).vcomp πS.left).app (.mk (op (Spec (S.residueField s))))).toFunctor.obj ⟨⟨S.fromSpecResidueField s⟩⟩) =
                pt AS.1.left.obj (((ofAlgSpace AS.1.left).toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj ((((tv.vcomp i.left).vcomp πS.left).app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩))
              exact hom_eq AS.1.left.obj ((((tv.vcomp i.left).vcomp πS.left).naturality (S.fromSpecResidueField s).op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 S⟩⟩)))))
      obtain ⟨tO, hmod⟩ := chartRegularRep_openRestriction_factorThrough φj hφjrep fj hfjcompat S
        ((tv.vcomp i.left).vcomp πS.left) OT hOTcarrier
      obtain ⟨hmod⟩ := hmod
      haveI : CategoryTheory.IsIso OT.ι :=
        AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
          rw [Scheme.Opens.opensRange_ι]; exact hOT)
      let L : StackInGroupoids.Hom (schemeStack S) (schemeStack AS.2.2.1) :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (CategoryTheory.inv OT.ι))).vcomp tO
      let a : S ⟶ AS.2.2.1 :=
        ((L.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩).down.as
      have hptEq : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj v) =
          AS.2.2.2.1.app (op S) a := by
        have hcounit : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj v) =
            pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj
              ((tv.app ⟨Sop⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) :=
          hom_eq AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.map
            (((StackInGroupoids.yonedaEquiv S V.X).counitIso.app v).inv))
        have hpt2 : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj
              ((tv.app ⟨Sop⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) =
            AS.2.2.2.1.app (op S) a := by
          have h1 : pt AS.1.left.obj ((pStack.left.app ⟨Sop⟩).toFunctor.obj
                ((tv.app ⟨Sop⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) =
              pt AS.1.left.obj ((((tv.vcomp i.left).vcomp πS.left).app
                (.mk (op S))).toFunctor.obj
                ⟨⟨CategoryTheory.inv OT.ι ≫ OT.ι⟩⟩) :=
            congrArg _ (congrArg _ (congrArg _
              (congrArg (fun f => (⟨⟨f⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ S))))
                (CategoryTheory.IsIso.inv_hom_id (f := OT.ι)).symm)))
          have h2 := hom_eq AS.1.left.obj
            ((hmod.app (.mk (op S))).toNatTrans.app ⟨⟨CategoryTheory.inv OT.ι⟩⟩)
          exact h1.trans h2.symm
        exact hcounit.trans hpt2
      exact ⟨⟨v, ⟨⟨a⟩⟩, eqToIso (ULift.ext (Discrete.ext hptEq))⟩, ⟨Iso.refl v⟩⟩
  let q : StackOver.Hom V ASStack := StackOver.twoFibreProductTransport pStack qStack hfiber
  have hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (i.left.vcomp πS.left) (q.left.vcomp φj)) :=
    ⟨(StackOver.twoFibreProductTransportCompIso pStack qStack hfiber).inv.as⟩
  have hcart : IsTwoCartesian i.left q.left πS.left φj := by
    let commIso : @Iso (V.X.toSchPseudofunctor ⟶ (ofAlgSpace AS.1.left).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (i.left.vcomp πS.left) (q.left.vcomp φj) :=
      (StackOver.twoFibreProductTransportCompIso pStack qStack hfiber).symm
    refine ⟨⟨N.sourceWhole.W.toStack.isGroupoid, (ofAlgSpace AS.1.left).isGroupoid,
      ASStack.X.isGroupoid, V.X.toSchPseudofunctor, i.left, q.left, commIso, ?_⟩,
      rfl, HEq.rfl, HEq.rfl⟩
    intro b
    let S : Scheme.{u} := b.unop
    have hi_ff : (i.left.app ⟨b⟩).toFunctor.Faithful ∧ (i.left.app ⟨b⟩).toFunctor.Full := by
      have hiRep := (representableOpenImmersion_iff i.left).mp hiOpen.2.2.2.2.2.2
      refine ⟨⟨fun {u₁ u₂} φ₁ φ₂ h => ?_⟩, ⟨fun {u₁ u₂} α => ?_⟩⟩
      · let t₂ := pointTrans N.sourceWhole.W.toStack.toSchPseudofunctor S
          ((i.left.app ⟨b⟩).toFunctor.obj u₂)
        obtain ⟨R, _, _, _⟩ := hiRep.2.2 S t₂
        let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (𝟙 S))
        let η₂ : (i.left.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
          (Cat.Hom.toNatIso (N.sourceWhole.W.toStack.toSchPseudofunctor.mapId ⟨b⟩)).symm.app
            ((i.left.app ⟨b⟩).toFunctor.obj u₂)
        exact R.map_injective_of_groupoid V.X.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h
      · have : IsGroupoid (N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨b⟩) :=
          N.sourceWhole.W.toStack.isGroupoid S
        have : IsIso α := IsGroupoid.all_isIso α
        let t₂ := pointTrans N.sourceWhole.W.toStack.toSchPseudofunctor S
          ((i.left.app ⟨b⟩).toFunctor.obj u₂)
        obtain ⟨R, U₀, eU, hOpen⟩ := hiRep.2.2 S t₂
        let g : U₀ ⟶ S := yoneda.preimage (eU.inv ≫ R.toBase)
        have : IsOpenImmersion g := hOpen
        have hg_eq : yoneda.map g = eU.inv ≫ R.toBase := yoneda.map_preimage _
        have hR_base_inj : ∀ x y : R.space.obj b, R.toBase.app b x = R.toBase.app b y → x = y := by
          intro x y hxy
          have heq : eU.hom ≫ yoneda.map g = R.toBase := by rw [hg_eq, Iso.hom_inv_id_assoc]
          have hx : (eU.hom.app b x : S ⟶ U₀) ≫ g = R.toBase.app b x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app heq b) x
          have hy : (eU.hom.app b y : S ⟶ U₀) ≫ g = R.toBase.app b y :=
            ConcreteCategory.congr_hom (NatTrans.congr_app heq b) y
          have h_eq : (eU.hom.app b x : S ⟶ U₀) = (eU.hom.app b y : S ⟶ U₀) :=
            (cancel_mono g).1 (hx.trans (hxy.trans hy.symm))
          have h2 := congrArg (eU.inv.app b) h_eq
          have hix : eU.inv.app b (eU.hom.app b x) = x :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) x
          have hiy : eU.inv.app b (eU.hom.app b y) = y :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) y
          exact hix.symm.trans (h2.trans hiy)
        let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ :=
          ULift.up (Discrete.mk (𝟙 S))
        let η₂ : (i.left.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
          (Cat.Hom.toNatIso (N.sourceWhole.W.toStack.toSchPseudofunctor.mapId ⟨b⟩)).symm.app
            ((i.left.app ⟨b⟩).toFunctor.obj u₂)
        let c₁ : Limits.CategoricalPullback (i.left.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
          ⟨u₁, idB, asIso α ≪≫ η₂⟩
        let c₂ : Limits.CategoricalPullback (i.left.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
          ⟨u₂, idB, η₂⟩
        have hbase : ∀ c : Limits.CategoricalPullback (i.left.app ⟨b⟩).toFunctor
            (t₂.app ⟨b⟩).toFunctor,
            R.toBase.app b (R.pointOf c) = pt (yoneda.obj S) c.snd := by
          intro c
          obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1
            (R.pointOf_objOf _)
          exact hom_eq (yoneda.obj S) e.hom.snd
        have hpt : R.pointOf c₁ = R.pointOf c₂ :=
          hR_base_inj _ _ ((hbase c₁).trans (hbase c₂).symm)
        obtain ⟨e⟩ := (R.pointOf_eq_iff).1 hpt
        refine ⟨e.hom.fst, ?_⟩
        have hsnd : e.hom.snd = 𝟙 c₁.snd := Discrete.hom_eq
        have hw := e.hom.w
        rw [hsnd, CategoryTheory.Functor.map_id] at hw
        have hw' : (i.left.app ⟨b⟩).toFunctor.map e.hom.fst ≫ η₂.hom = α ≫ η₂.hom :=
          hw.trans (Category.comp_id (α ≫ η₂.hom))
        exact (Iso.cancel_iso_hom_right _ _ η₂).mp hw'
    have hmono : Mono AS.2.2.2.1 :=
      MorphismProperty.presheaf_mono_of_le (P := @AlgebraicGeometry.IsOpenImmersion)
        (by intro X Y f hf; haveI := hf; exact inferInstance) hjOpen
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro u₁ u₂ φ₁ φ₂ h
      exact hi_ff.1.map_injective (congrArg Limits.CategoricalPullback.Hom.fst h)
    · intro u₁ u₂ ψ
      obtain ⟨φ, hφ⟩ := hi_ff.2.map_surjective ψ.fst
      refine ⟨φ, Limits.CategoricalPullback.hom_ext hφ ?_⟩
      exact Discrete.hom_eq
    · intro c
      let x : N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨b⟩ := c.fst
      let a : S ⟶ AS.2.2.1 := c.snd.down.as
      have he_pt : pt AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.obj x) =
          AS.2.2.2.1.app b a :=
        hom_eq AS.1.left.obj c.iso.hom
      let tx : StackInGroupoids.Hom (schemeStack S) N.sourceWhole.W.toStack :=
        (StackInGroupoids.yonedaEquiv S N.sourceWhole.W.toStack).inverse.obj x
      let hcounit_x : (tx.app ⟨b⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ x :=
        (StackInGroupoids.yonedaEquiv S N.sourceWhole.W.toStack).counitIso.app x
      have hu_eq : homOfStrongTrans (tx.vcomp πS.left) = yoneda.map a ≫ AS.2.2.2.1 := by
        apply yonedaEquiv.injective
        change pt AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.obj
            ((tx.app ⟨b⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) =
          AS.2.2.2.1.app b (𝟙 S ≫ a)
        rw [Category.id_comp]
        exact (hom_eq AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.map hcounit_x.hom)).trans he_pt
      have hclaimX : ∀ s : S, coarseOpenPointMap πS.left
            (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S tx s) =
          Points.map (homOfStrongTrans (tx.vcomp πS.left)) (schemePoint S s) := by
        intro s
        have hpt : pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
              (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from
                  ((tx.app (.mk (op S))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)))))) =
            (homOfStrongTrans (tx.vcomp πS.left)).app
              (op (Spec (S.residueField s))) (S.fromSpecResidueField s) := by
          have hobj : ((schemeStack S).toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) =
              (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                ⟨⟨S.fromSpecResidueField s⟩⟩) := by
            change (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                ⟨⟨CategoryTheory.CategoryStruct.comp (S.fromSpecResidueField s) (𝟙 S)⟩⟩) = _
            rw [Category.comp_id]
          have e1 : (πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                  (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                  (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from
                    ((tx.app (.mk (op S))).toFunctor.obj
                      (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)))))
              ≅ ((tx.vcomp πS.left).app
                  (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (S.residueField s) ⟶ S)) from
                  ⟨⟨S.fromSpecResidueField s⟩⟩) :=
            (πS.left.app _).toFunctor.mapIso
                (((Cat.Hom.toNatIso (tx.naturality
                  (S.fromSpecResidueField s).op.toLoc)).app
                  (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)).symm) ≪≫
              eqToIso (congrArg (fun z => (πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (S.residueField s))⟩ from
                  (tx.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj z)) hobj)
          exact hom_eq AS.1.left.obj e1.hom
        erw [dmFiniteTypeProperStacks_pointOfScheme, schemePoint_eq, Points.map_mk,
          StackPoints.ofScheme_eq_ofObj]
        change Points.mk (⟨Spec (S.residueField s),
            ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            pt AS.1.left.obj ((πS.left.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj
              (((N.sourceWhole.W.toStack.toSchPseudofunctor.map
                (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
                (show N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ from
                  ((tx.app (.mk (op S))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))))))⟩ :
              FieldPoint AS.1.left.obj) =
          Points.mk (⟨Spec (S.residueField s),
            ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (homOfStrongTrans (tx.vcomp πS.left)).app
              (op (Spec (S.residueField s))) (S.fromSpecResidueField s)⟩ :
              FieldPoint AS.1.left.obj)
        exact Points.sound ⟨Spec (S.residueField s),
          ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, by simpa using hpt⟩
      obtain ⟨OT, hOTcarrier⟩ := chartRegularRep_openRestriction_openSubset i.left
        hiOpen.2.2.2.2.2.2 f hfcompat S tx
      have hOT : OT = ⊤ := by
        ext s
        rw [hOTcarrier]
        show (∃ w, f w = dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S tx s) ↔
          s ∈ (⊤ : S.Opens)
        simp only [TopologicalSpace.Opens.mem_top, iff_true]
        show dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S tx s ∈ Set.range f
        rw [hfrange]
        show coarseOpenPointMap πS.left
            (dmFiniteTypeProperStacks.pointOfScheme N.sourceWhole.W.toStack S tx s) ∈
          Set.range (Points.map AS.2.2.2.1)
        rw [hclaimX s, hu_eq, pointsMap_comp]
        exact ⟨Points.map (yoneda.map a) (schemePoint S s), rfl⟩
      obtain ⟨tO, hmodO⟩ := chartRegularRep_openRestriction_factorThrough i.left
        hiOpen.2.2.2.2.2.2 f hfcompat S tx OT hOTcarrier
      obtain ⟨hmodO⟩ := hmodO
      have : CategoryTheory.IsIso OT.ι :=
        AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
          rw [Scheme.Opens.opensRange_ι]; exact hOT)
      let L : StackInGroupoids.Hom (schemeStack S) V.X :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (CategoryTheory.inv OT.ι))).vcomp tO
      let v : V.X.toSchPseudofunctor.obj ⟨b⟩ :=
        (L.app ⟨b⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
      have : IsGroupoid (N.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨b⟩) :=
        N.sourceWhole.W.toStack.isGroupoid S
      let β1 : (i.left.app ⟨b⟩).toFunctor.obj v ⟶
          (tx.app ⟨b⟩).toFunctor.obj ⟨⟨CategoryTheory.inv OT.ι ≫ OT.ι⟩⟩ :=
        (hmodO.app ⟨b⟩).toNatTrans.app ⟨⟨CategoryTheory.inv OT.ι⟩⟩
      have : IsIso β1 := IsGroupoid.all_isIso β1
      let β : (i.left.app ⟨b⟩).toFunctor.obj v ≅ x :=
        asIso β1 ≪≫
          eqToIso (congrArg (tx.app ⟨b⟩).toFunctor.obj
            (ULift.ext (Discrete.ext (CategoryTheory.IsIso.inv_hom_id (f := OT.ι))))) ≪≫
          hcounit_x
      let a' : S ⟶ AS.2.2.1 := ((q.left.app ⟨b⟩).toFunctor.obj v).down.as
      have hpt_a' : AS.2.2.2.1.app b a' = AS.2.2.2.1.app b a := by
        have h1 : AS.2.2.2.1.app b a' =
            pt AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.obj
              ((i.left.app ⟨b⟩).toFunctor.obj v)) :=
          hom_eq AS.1.left.obj ((commIso.inv.as.app ⟨b⟩).toNatTrans.app v)
        have h2 : pt AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.obj
              ((i.left.app ⟨b⟩).toFunctor.obj v)) =
            pt AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.obj x) :=
          hom_eq AS.1.left.obj ((πS.left.app ⟨b⟩).toFunctor.map β.hom)
        exact h1.trans (h2.trans he_pt)
      have ha' : a' = a := by
        have h1 : yoneda.map a' ≫ AS.2.2.2.1 = yoneda.map a ≫ AS.2.2.2.1 := by
          apply yonedaEquiv.injective
          show AS.2.2.2.1.app b a' = AS.2.2.2.1.app b a
          exact hpt_a'
        have h2 := (cancel_mono AS.2.2.2.1).mp h1
        exact congrArg (fun φ => φ.app b (𝟙 S)) h2
      refine ⟨v, ⟨Limits.CategoricalPullback.mkIso β
        (eqToIso (ULift.ext (Discrete.ext ha'))) ?_⟩⟩
      exact Discrete.hom_eq
  refine ⟨V, jV, hjVopen, fV, ⟨hfVcont, hfVcompat, hfVdense⟩, q, i.left,
    ⟨Pseudofunctor.StrongTrans.Modification.id _⟩, hmod2, hcart⟩

end HodgeAtoms.Stack.IntegralSubstack
