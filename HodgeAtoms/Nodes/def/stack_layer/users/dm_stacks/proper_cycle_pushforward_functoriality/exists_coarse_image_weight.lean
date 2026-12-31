module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.degree_over_image_top_pos
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.FieldSpaceSituation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_restriction_good
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_points_homeomorph_tau_ceti
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusCoverProperties
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api

/-!
# Every integral closed substack has its canonical coarse image weight

One-substack step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
let `X` be a separated finite-type Deligne-Mumford stack over `Spec K` with coarse moduli
space `M`, `B` a big fppf site containing `Spec K` and a presentation scheme of `M`, `W` an
integral closed substack of `X`, and suppose the restriction of `M` to `B` is good over the
field dimension situation and `B` also contains the scheme of an étale presentation of the
selected coarse space of `W`. Then the canonical coarse image weight of `W`
(`is_coarse_image_weight`: the degree of the selected coarse space of `W` over its reduced
image in the restriction of `M`) is a positive rational number: the induced morphism `j`
from the selected coarse space to `M` (universal property) restricts to a morphism of good
spaces whose source is integral and whose map on points is a closed embedding, so its degree
over the top subspace is positive by `degree_over_image_top_pos`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The canonical coarse image weight of an integral closed substack `W` exists and is
positive, when the site contains presentations of `M` and of the selected coarse space of
`W`: see the file docstring. The base compatibility `hqMX` is passed as a typed hypothesis
so that no rewriting in the structure map is needed. -/
@[blueprint "exists_coarse_image_weight"]
theorem existsCoarseImageWeightPos {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (πX : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπX : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left πX.left)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hk : B.Contains (Spec (CommRingCat.of K)))
    (hqMX : M.hom.hom ≫ yoneda.map (eqToHom
        (rfl : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).base =
          Spec (CommRingCat.of K))) = M.hom.hom)
    (hX' : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).IsGood
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left)
          M.hom.hom).toFunctor))
    (πM : EtalePresentation
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left))
    (hπM : B.Contains πM.U)
    (W : IntegralClosedSubstack X)
    (hπW : ∃ π : EtalePresentation
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left),
      B.Contains π.U) :
    ∃ m : ℚ, 0 < m ∧
      isCoarseImageWeight (MX := M) (πX := πX)
        (qMX := M.hom.hom) (αX := Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) rfl hqMX
        (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left)
            M.hom.hom).toFunctor) hX' W m := by
  classical
  obtain ⟨πW, hπW⟩ := hπW
  have hDM := (selectedCoarseDenseAffineOpen X W).2.2.2.2.1
  have hSepW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.1
  have hFTW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1
  have hCoarseW := (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.1
  have hWstack : IsSeparatedDMFiniteType (W.W.toStackOver X) := ⟨hDM, hSepW, hFTW⟩
  obtain ⟨j, hjmod, -⟩ := coarseModuliFactorOver_existsUnique hWstack
    (selectedCoarseDenseAffineOpen X W).2.1 hCoarseW
    (show (W.W.toStackOver X).toOver ⟶ (StackOver.ofAlgSpace M).toOver from
      (W.W.inclusionOver X) ≫ πX)
  have hjw : j.left.hom ≫ M.hom.hom =
      (selectedCoarseDenseAffineOpen X W).1.hom.hom :=
    congrArg (fun φ => φ.hom) j.w
  -- The restricted selected coarse space, its structure map, and the restricted `j`.
  set SW := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
      (selectedCoarseDenseAffineOpen X W).1.left) (j.left.hom ≫ M.hom.hom)).toFunctor with hSWdef
  set SX := (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
    (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj M.left) M.hom.hom).toFunctor
    with hSXdef
  set sW : SW ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk SW with hsWdef
  set sX' : SX ⟶ (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec (CommRingCat.of K)) hk SX with hsX'def
  set φ : SW ⟶ SX := StacksBridge.spaceRestrictionMap j.left.hom rfl with hφdef
  have hcompactIso : ∀ {A B' : SchemePresheaf.{u}} (e : A ≅ B'),
      CompactSpace (Points A) ↔ CompactSpace (Points B') := by
    have pcomp : ∀ {A B' C : SchemePresheaf.{u}} (φ : A ⟶ B') (ψ : B' ⟶ C) (x : Points A),
        Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
      fun φ ψ x => pointsMap_comp φ ψ x
    have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
      fun A x => pointsMap_id A x
    have pcont : ∀ {A B' : SchemePresheaf.{u}} (φ : A ⟶ B'), Continuous (Points.map φ) := by
      intro A B' φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have h : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pcomp u φ _).symm
      rw [h]
      exact continuous_iSup_rng (i := U)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have phomeo : ∀ {A B' : SchemePresheaf.{u}} (φ : A ⟶ B') [IsIso φ],
        IsHomeomorph (Points.map φ) := by
      intro A B' φ _
      exact (Homeomorph.mk ⟨Points.map φ, Points.map (inv φ),
        fun x => by rw [← pcomp, IsIso.hom_inv_id, pid],
        fun x => by rw [← pcomp, IsIso.inv_hom_id, pid]⟩
        (pcont φ) (pcont (inv φ))).isHomeomorph
    intro A B' e
    constructor
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.hom).homeomorph)
    · intro h
      exact @Homeomorph.compactSpace _ _ _ _ h ((phomeo e.inv).homeomorph)
  have hgoodW : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).IsGood sW := by
    have hsep : IsSeparatedHom (selectedCoarseDenseAffineOpen X W).1.hom.hom :=
      (algebraic_space_agreement_separated _).mp
        (selectedCoarseDenseAffineOpen_isSeparatedStack_fst X W)
    have hFTMW := (algebraic_space_agreement_finite_type _ inferInstance inferInstance).mp
      (selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst X W)
    have hQS0 : dmFiniteTypeProperStacks.IsQuasiSeparatedHom
        (selectedCoarseDenseAffineOpen X W).1.hom.hom := by
      intro V hV s
      have hd := (isSeparatedHom_iff _).mp hsep
      set P := hd.rep.snd s with hPdef
      set fstP := hd.rep.fst s with hfstPdef
      set sndP := hd.rep.snd s with hsndPdef
      have hpb := hd.rep.isPullback s
      have hciP := hd.property_snd s
      have hsnd : Limits.pullback.snd
            (Limits.pullback.diagonal (selectedCoarseDenseAffineOpen X W).1.hom.hom) s =
          hpb.isoPullback.inv ≫ yoneda.map sndP :=
        (IsPullback.isoPullback_inv_snd hpb).symm
      have hqc2 : IsQuasiCompactHom (hpb.isoPullback.inv ≫ yoneda.map sndP) := by
        intro S hS t
        haveI := hV
        have hqc : IsQuasiCompactHom (yoneda.map sndP) :=
          (scheme_agreement sndP).2.2.2.2.2.2.1.mpr (instQuasiCompactOfIsAffineHom sndP)
        have hp : Limits.pullback (hpb.isoPullback.inv ≫ yoneda.map sndP) (yoneda.map t) ≅
            Limits.pullback (yoneda.map sndP) (yoneda.map t) :=
          ⟨Limits.pullback.lift (Limits.pullback.fst _ _ ≫ hpb.isoPullback.inv)
            (Limits.pullback.snd _ _)
            (by simpa [CategoryTheory.Category.assoc] using Limits.pullback.condition (f := hpb.isoPullback.inv ≫ yoneda.map sndP) (g := yoneda.map t)),
          Limits.pullback.lift (Limits.pullback.fst _ _ ≫ hpb.isoPullback.hom)
            (Limits.pullback.snd _ _)
            (by simp [CategoryTheory.Category.assoc, Limits.pullback.condition]),
          by apply Limits.pullback.hom_ext <;> simp [CategoryTheory.Category.assoc],
          by apply Limits.pullback.hom_ext <;> simp [CategoryTheory.Category.assoc]⟩
        exact (hcompactIso hp).mpr (hqc S hS t)
      exact hsnd.symm ▸ hqc2
    have hQS : dmFiniteTypeProperStacks.IsQuasiSeparatedHom (j.left.hom ≫ M.hom.hom) :=
      hjw ▸ hQS0
    exact (spaceRestrictionGood B hk (selectedCoarseDenseAffineOpen X W).1.left.property
      (j.left.hom ≫ M.hom.hom) πW hπW hQS (hjw ▸ hFTMW)).1
  have hIntMW : integralAlgebraicSpace (selectedCoarseDenseAffineOpen X W).1.left :=
    integral_coarse_moduli_space X W _ ⟨hDM, hSepW, hFTW,
      (selectedCoarseDenseAffineOpen X W).2.1.left, hCoarseW⟩
  have hIntW : Stacks.AlgebraicGeometry.Space.IsIntegralSpace B (Spec (CommRingCat.of K)) hk SW := by
    rw [Stacks.AlgebraicGeometry.Space.isIntegralSpace_iff_isReduced_and_irreducibleSpace_of_isGood
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sW hgoodW]
    constructor
    · obtain ⟨V, x, e, -, hkey⟩ := StacksBridge.exists_chart_spaceRestriction B
        (Spec (CommRingCat.of K)) hk
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
          (selectedCoarseDenseAffineOpen X W).1.left) (j.left.hom ≫ M.hom.hom) πW hπW
      refine ⟨V, yonedaEquiv.symm x, hkey _ πW.isEtaleAtlas.surjective,
        hkey _ πW.isEtaleAtlas.etale, ?_⟩
      haveI : AlgebraicGeometry.IsReduced πW.U := hIntMW.2.1 πW
      exact Stacks.AlgebraicGeometry.isReduced_of_smooth e.hom
    · obtain ⟨eW, -⟩ := spacePointsHomeomorphTauCeti B hk
        (selectedCoarseDenseAffineOpen X W).1.left.property (j.left.hom ≫ M.hom.hom) πW hπW
      exact eW.irreducibleSpace_iff.mpr hIntMW.2.2
  have hEmbφ : Topology.IsClosedEmbedding
      (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SW φ) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨eW, heW⟩ := spacePointsHomeomorphTauCeti B hk
      (selectedCoarseDenseAffineOpen X W).1.left.property (j.left.hom ≫ M.hom.hom) πW hπW
    obtain ⟨eM, heM⟩ := spacePointsHomeomorphTauCeti B hk M.left.property M.hom.hom πM hπM
    have hdiag : ∀ t : Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk SW,
        eM (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SW φ t) =
          Points.map j.left.hom (eW t) := by
      intro t
      obtain ⟨p, rfl⟩ := Quot.exists_rep t
      show eM (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk
          (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
              (selectedCoarseDenseAffineOpen X W).1.left) (j.left.hom ≫ M.hom.hom)).toFunctor
          (StacksBridge.spaceRestrictionMap j.left.hom rfl) (Quot.mk _ p)) =
        Points.map j.left.hom (eW (Quot.mk _ p))
      rw [Stacks.AlgebraicGeometry.Space.pointsMap_class, heW p, heM, Points.map_mk]
      congr
      exact StacksBridge.spaceRestrictionMap_app j.left.hom rfl _ p.value
    have hincl : Topology.IsClosedEmbedding
        (stackPointsMap (W.W.inclusionOver X).left) := by
      have hfun : stackPointsMap (W.W.inclusionOver X).left = W.W.pointsMap := by
        funext t
        obtain ⟨a, rfl⟩ := Quot.exists_rep t
        rw [stackPointsMap_mk]
        rfl
      rw [hfun]
      exact ⟨W.W.pointsMap_embedding, W.W.pointsMap_isClosed_range⟩
    have hmapj : Topology.IsClosedEmbedding (Points.map j.left.hom) := by
      have hZW : IsDeligneMumford (W.W.toStackOver X).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X) :=
        ⟨hDM, hSepW, hFTW⟩
      obtain ⟨eWc, heWc⟩ := coarseMap_pointsHomeomorph hZW
        (selectedCoarseDenseAffineOpen X W).1 (selectedCoarseDenseAffineOpen X W).2.1 hCoarseW
      obtain ⟨eXc, heXc⟩ := coarseMap_pointsHomeomorph hX M πX hπX
      have hfun : Points.map j.left.hom ∘ ⇑eWc =
          ⇑eXc ∘ stackPointsMap (W.W.inclusionOver X).left := by
        funext t
        obtain ⟨a, rfl⟩ := Quot.exists_rep t
        show Points.map j.left.hom (eWc (Quot.mk _ a)) =
          eXc (stackPointsMap (W.W.inclusionOver X).left (Quot.mk _ a))
        rw [show (Quot.mk _ a : dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) =
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ from rfl,
          show (Quot.mk _ a : dmFiniteTypeProperStacks.points (W.W.toStackOver X).toOver.left) =
            (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ : StackPoints (W.W.toStackOver X).X) from rfl,
          heWc a]
        have hmk : stackPointsMap (W.W.inclusionOver X).left
              (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
                dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) =
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              ((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :=
          stackPointsMap_mk _ _ _ _
        have hmk2 : eXc (Quot.mk _ ⟨a.S, a.isSpecOfField,
              ((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
              dmFiniteTypeProperStacks.points X.X) =
            Points.mk ⟨a.S, a.isSpecOfField,
              pt M.left.obj ((πX.left.app ⟨op a.S⟩).toFunctor.obj
                (((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ :=
          heXc ⟨a.S, a.isSpecOfField,
            ((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
        calc Points.map j.left.hom (Points.mk ⟨a.S, a.isSpecOfField,
                pt _ (((selectedCoarseDenseAffineOpen X W).2.1.left.app ⟨op a.S⟩).toFunctor.obj
                  a.x)⟩)
            = Points.mk ⟨a.S, a.isSpecOfField,
                pt M.left.obj ((πX.left.app ⟨op a.S⟩).toFunctor.obj
                  (((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ := by
              rw [Points.map_mk]
              congr
              · have heq := strongTrans_eq_of_modification_ofAlgSpace hjmod
                have hsec := congrArg
                  (fun η => pt _ ((η.app ⟨op a.S⟩).toFunctor.obj a.x)) heq
                exact hsec
          _ = eXc (Quot.mk _ ⟨a.S, a.isSpecOfField,
                ((W.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) := hmk2.symm
          _ = eXc (stackPointsMap (W.W.inclusionOver X).left
                (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) := (congrArg eXc hmk).symm
      have hfun2 : Points.map j.left.hom =
          ⇑eXc ∘ stackPointsMap (W.W.inclusionOver X).left ∘ ⇑eWc.symm := by
        funext y
        obtain ⟨t, rfl⟩ := eWc.surjective y
        show Points.map j.left.hom (eWc t) =
          eXc (stackPointsMap (W.W.inclusionOver X).left (eWc.symm (eWc t)))
        rw [Homeomorph.symm_apply_apply]
        exact congrFun hfun t
      rw [hfun2]
      exact eXc.isClosedEmbedding.comp (hincl.comp eWc.symm.isClosedEmbedding)
    have hφeq : Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk SW φ =
        ⇑eM.symm ∘ Points.map j.left.hom ∘ ⇑eW := by
      funext t
      apply eM.injective
      simp [hdiag t]
    rw [hφeq]
    exact eM.symm.isClosedEmbedding.comp (hmapj.comp eW.isClosedEmbedding)
  have hφbase : φ ≫ sX' = sW := by
    rw [Stacks.AlgebraicGeometry.Stack.eq_toYonedaId B (Spec (CommRingCat.of K)) hk (φ ≫ sX')]
  have hJacD : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space
      (fun T : Scheme.{u} => JacobsonSpace T) :=
    Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_of_representable B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space
      (fun T : Scheme.{u} => JacobsonSpace T)
      (Stacks.AlgebraicGeometry.Space.baseObject K B hk) (Iso.refl _)
      (inferInstanceAs (JacobsonSpace (Spec (CommRingCat.of K))))
  have hδ0D : ∀ b : Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).space)) →
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).delta b = 0 :=
    fun b _ => Stacks.AlgebraicGeometry.Space.fieldSpaceSituation_delta K B hk b
  have hpos := degreeOverImage_top_pos (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk)
    hJacD hδ0D sW sX' hgoodW hX' φ hφbase hIntW hEmbφ
  have hgoodW' : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).IsGood
      ((φ ≫ (Iso.refl SX).hom) ≫ sX') := by
    have heq : (φ ≫ (Iso.refl SX).hom) ≫ sX' = sW := by
      rw [show (Iso.refl SX).hom = 𝟙 SX from rfl, CategoryTheory.Category.comp_id, hφbase]
    rw [heq]
    exact hgoodW
  have hmpos : 0 < (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) ((φ ≫ (Iso.refl SX).hom) ≫ sX') sX'
      hgoodW' hX' (φ ≫ (Iso.refl SX).hom)
      (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top B (Spec (CommRingCat.of K)) hk
        hgoodW.1 hIntW) : ℚ) := by
    have heqdeg : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) ((φ ≫ (Iso.refl SX).hom) ≫ sX') sX'
        hgoodW' hX' (φ ≫ (Iso.refl SX).hom)
        (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top B (Spec (CommRingCat.of K)) hk
          hgoodW.1 hIntW) =
        Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage
          (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) sW sX' hgoodW hX' φ
          (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top B (Spec (CommRingCat.of K)) hk
            hgoodW.1 hIntW) := by
      show Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage
          B (Spec (CommRingCat.of K)) hk hX'.1 _ _ (φ ≫ (Iso.refl SX).hom) _ =
        Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage
          B (Spec (CommRingCat.of K)) hk hX'.1 _ _ φ _
      rw [show (Iso.refl SX).hom = 𝟙 SX from rfl, CategoryTheory.Category.comp_id]
    rw [heqdeg]
    exact_mod_cast hpos
  refine ⟨(Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) ((φ ≫ (Iso.refl SX).hom) ≫ sX') sX'
      hgoodW' hX' (φ ≫ (Iso.refl SX).hom)
      (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top B (Spec (CommRingCat.of K)) hk
        hgoodW.1 hIntW) : ℚ), hmpos,
    (isCoarseImageWeight_iff _ _ _ _ _ _ _).mpr ⟨hmpos, j.left, j.w, hjmod, hgoodW',
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top B (Spec (CommRingCat.of K)) hk
        hgoodW.1 hIntW, rfl, rfl⟩⟩

end HodgeAtoms.Stack
