module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_quasicompact_quasiseparated_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_fst_surjective_of_range
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.quasi_comp_of_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.of_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_space_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated.isom_space_postcomp_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.space_rep_postcomp_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Quasi-compact separated maps representable by schemes preserve quasi-compactness and
quasi-separatedness of the base on passage to the source. -/
@[blueprint "dm_proper_representable_source_qcqs"]
theorem dmProperRepresentableSourceQcqs {Y T : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Y T)
    (hT : IsDeligneMumford T)
    (hTCompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology T))
    (hTDiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal T)
    (hqQuasiCompact : IsRepresentableWith IsQuasiCompactHom q)
    (hqSeparated : IsRepresentableWith IsSeparatedHom q)
    (hqScheme : IsRepresentableWith (fun F _ _ => F.IsRepresentable) q) :
    @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology Y) ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal Y := by
  classical
  -- Transfer of quasi-compactness along an isomorphism over the base scheme.
  have hisoOverQC : ∀ {X Y : SchemePresheaf.{u}} {S : Scheme.{u}}
      {qa : X ⟶ yoneda.obj S} {qb : Y ⟶ yoneda.obj S} (e : X ≅ Y),
      e.hom ≫ qb = qa → IsQuasiCompactHom qb → IsQuasiCompactHom qa := by
    intro X Y S qa qb e he hq'
    have pcomp : ∀ {A B C : SchemePresheaf.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
        (x : Points A), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
      fun φ ψ x => pointsMap_comp φ ψ x
    have pid : ∀ (A : SchemePresheaf.{u}) (x : Points A), Points.map (𝟙 A) x = x :=
      fun A x => pointsMap_id A x
    have pcont : ∀ {A B : SchemePresheaf.{u}} (φ : A ⟶ B), Continuous (Points.map φ) := by
      intro A B φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pcomp u φ _).symm
      rw [hcomp]
      exact continuous_iSup_rng (i := U)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have compactIso : ∀ {A B : SchemePresheaf.{u}} (d : A ≅ B),
        CompactSpace (Points A) ↔ CompactSpace (Points B) := by
      intro A B d
      let H : Points A ≃ₜ Points B :=
        Homeomorph.mk ⟨Points.map d.hom, Points.map d.inv,
          fun x => by rw [← pcomp, d.hom_inv_id, pid],
          fun x => by rw [← pcomp, d.inv_hom_id, pid]⟩
          (pcont d.hom) (pcont d.inv)
      exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA H,
        fun hB => @Homeomorph.compactSpace _ _ _ _ hB H.symm⟩
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ S),
      CompactSpace (Points (pullback qb (yoneda.map s))) at hq'
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ S),
      CompactSpace (Points (pullback qa (yoneda.map s)))
    intro V hV s
    have D : pullback qa (yoneda.map s) ≅ pullback qb (yoneda.map s) := asIso
      (pullback.map qa (yoneda.map s) qb (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
        (by simpa using he.symm) (by simp))
    exact (compactIso D).mpr (hq' V hV s)
  -- Compactness of the points of a representable presheaf is compactness of the scheme.
  have hptsYoneda_iff : ∀ (Z : Scheme.{u}),
      CompactSpace (Points (yoneda.obj Z)) ↔ CompactSpace Z := by
    intro Z
    obtain ⟨h⟩ := points_atlas_and_space_agreement.1
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z))) :=
      dmFiniteTypeProperStacks.pointsTopology _
    constructor
    · intro hc
      haveI : CompactSpace (Points
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z).obj) := hc
      haveI : CompactSpace (StackPoints (schemeStack Z)) := h.compactSpace
      exact (isHomeomorph_stackPointsOfScheme_id Z).homeomorph.symm.compactSpace
    · intro hc
      haveI := hc
      haveI : CompactSpace (dmFiniteTypeProperStacks.points
          (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Z))) :=
        (isHomeomorph_stackPointsOfScheme_id Z).homeomorph.compactSpace
      exact h.symm.compactSpace
  -- A quasi-compact morphism of schemes induces a quasi-compact presheaf homomorphism.
  have hqcYoneda : ∀ {A B : Scheme.{u}} (φ : A ⟶ B) [QuasiCompact φ],
      IsQuasiCompactHom (yoneda.map φ) := by
    intro A B φ _
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ B),
      CompactSpace (Points (pullback (yoneda.map φ) (yoneda.map s)))
    intro V hV s
    haveI : IsAffine V := hV
    haveI : CompactSpace V := inferInstance
    haveI hqc2 : QuasiCompact (pullback.snd φ s) := inferInstance
    haveI hZ : CompactSpace ↥(pullback φ s) :=
      (quasiCompact_iff_compactSpace (pullback.snd φ s)).mp hqc2
    haveI : CompactSpace (Points (yoneda.obj (pullback φ s))) :=
      (hptsYoneda_iff _).mpr hZ
    exact (pointsMap_isHomeomorph
      (Limits.PreservesPullback.iso yoneda φ s).hom).homeomorph.compactSpace
  -- Continuity of the map on stack points.
  have hcontStackPointsMap : ∀ {A C : StackInGroupoids.{u}}
      (ψ : StackInGroupoids.Hom A C),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology C) (stackPointsMap ψ) := by
    intro A C ψ
    have hchoose : Classical.choose (points_map_continuous ψ) = stackPointsMap ψ := by
      rw [pointsMaps_choose_eq]
      funext x
      induction x using Quot.ind with
      | _ p =>
        rw [stackPointsMap_mk]
        exact (Classical.choose_spec (stackPoints_map_continuous ψ)).2 p
    have h := (Classical.choose_spec (points_map_continuous ψ)).1
    rwa [hchoose] at h
  -- The isom presheaf of a representation is an algebraic space.
  have hisomAlg : ∀ {G : SchPseudofunctor.{u}} {TW : Scheme.{u}}
      {a b : (schemeStack TW).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b),
      TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R.isomSpace := by
    intro G TW a b R
    rw [SpaceRep.isomSpace_eq]
    have hprod : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
        (prod (yoneda.obj TW) (yoneda.obj TW)) :=
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj (prod TW TW)).of_iso
        (asIso (prodComparison yoneda TW TW))
    have hpb : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
        (pullback (prod.lift R.toSource R.toBase)
          (prod.lift (𝟙 (yoneda.obj TW)) (𝟙 (yoneda.obj TW)))) :=
      isAlgebraicSpace_pullback _ _ R.isAlgebraicSpace
        (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj TW) hprod
    exact hpb.of_iso (Limits.isPullback_equalizer_prod R.toSource R.toBase).isoPullback.symm
  constructor
  · -- Compactness of the points of `Y`, via the qcqs atlas of `T`.
    obtain ⟨A, hAcomp, hAqs⟩ := dmQuasicompactQuasiseparatedSmoothAtlas T hT hTCompact
    letI := hAcomp
    letI := hAqs
    obtain ⟨Rsch, hsch⟩ := hqScheme.2.2 A.U A.map
    obtain ⟨Rqc, hqcR⟩ := hqQuasiCompact.2.2 A.U A.map
    haveI : Rsch.space.IsRepresentable := hsch
    let U : Scheme.{u} := Rsch.space.reprX
    let eU : yoneda.obj U ≅ Rsch.space := Rsch.space.reprW
    let g : U ⟶ A.U := yoneda.preimage (eU.hom ≫ Rsch.toBase)
    have hg : eU.hom ≫ Rsch.toBase = yoneda.map g := (yoneda.map_preimage _).symm
    obtain ⟨ψ, -, -⟩ := spaceRep_fibFactor q A.U A.map Rsch U eU g hg
    obtain ⟨φiso, hφiso⟩ := spaceRep_space_iso Rsch Rqc
    have hqc_g : IsQuasiCompactHom (yoneda.map g) :=
      hisoOverQC (eU ≪≫ φiso) (by
        simp only [Iso.trans_hom, Category.assoc]
        rw [hφiso, hg]) hqcR
    have hQCg : QuasiCompact g := by
      rw [quasiCompact_iff_forall_isAffineOpen]
      intro Uo hUo
      haveI : IsAffine Uo.toScheme := hUo
      haveI hcomp : CompactSpace (Points (pullback (yoneda.map g) (yoneda.map Uo.ι))) :=
        hqc_g Uo.toScheme inferInstance Uo.ι
      haveI hP : CompactSpace ↥(pullback g Uo.ι) := by
        haveI : CompactSpace (Points (yoneda.obj (pullback g Uo.ι))) :=
          (pointsMap_isHomeomorph
            (Limits.PreservesPullback.iso yoneda g Uo.ι).inv).homeomorph.compactSpace
        exact (hptsYoneda_iff _).mp inferInstance
      have hcompact : IsCompact (Set.range (pullback.fst g Uo.ι)) :=
        isCompact_range (pullback.fst g Uo.ι).continuous
      have hrange : (pullback.fst g Uo.ι).opensRange = g ⁻¹ᵁ Uo := by
        rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
      rw [← hrange]
      exact hcompact
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
      dmFiniteTypeProperStacks.pointsTopology Y
    letI : CompactSpace U := (quasiCompact_iff_compactSpace g).mp hQCg
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        (twoFibreProductStack q A.map)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : CompactSpace (dmFiniteTypeProperStacks.points
        (twoFibreProductStack q A.map)) := ψ.compactSpace
    let fstHom : StackInGroupoids.Hom (twoFibreProductStack q A.map) Y :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q A.map
    have hsurj : Function.Surjective (stackPointsMap fstHom) := by
      apply stackPointsMap_twoFiberProduct_fst_surjective_of_range_subset
      intro t ht
      obtain ⟨y, rfl⟩ := ht
      obtain ⟨s, hs⟩ := (points_atlas_and_space_agreement.2 A).2.2 (stackPointsMap q y)
      refine ⟨StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack A.U).toSchPseudofunctor) s, ?_⟩
      rw [stackPointsMap_ofScheme_comp]
      exact hs
    have himage : IsCompact (Set.image
        (stackPointsMap fstHom)
        Set.univ) :=
      isCompact_univ.image (hcontStackPointsMap _)
    rw [Set.image_univ_of_surjective hsurj] at himage
    exact isCompact_univ_iff.mp himage
  · -- The diagonal of `Y` is quasi-compact and quasi-separated.
    intro W a b
    obtain ⟨RT, hRTqc, hRTqs⟩ := hTDiagonal W (a.vcomp q) (b.vcomp q)
    obtain ⟨Ssep, hSsep⟩ := hqSeparated.2.2 W (b.vcomp q)
    obtain ⟨RY⟩ := spaceRep_of_postcomp a q b Ssep RT
    obtain ⟨m, hmBase, hmSource, hmPt⟩ := exists_spaceRep_isom_postcomp_map q RY RT
    obtain ⟨qmap, hqPt⟩ := exists_spaceRep_postcomp_map a q b Ssep RT
    let cT : CategoricalPullback (q.app ⟨op W⟩).toFunctor
        ((b.vcomp q).app ⟨op W⟩).toFunctor :=
      ⟨(b.app ⟨op W⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩),
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩), Iso.refl _⟩
    let k : yoneda.obj W ⟶ Ssep.space := yonedaEquiv.symm (Ssep.pointOf cT)
    have hk : ∀ (U' : Scheme.{u}ᵒᵖ) (y : U'.unop ⟶ W),
        k.app U' y = Ssep.pointOf
          ⟨(b.app ⟨U'⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U'.unop ⟶ W)) from ⟨⟨y⟩⟩),
            (show ULift.{u + 1} (Discrete (U'.unop ⟶ W)) from ⟨⟨y⟩⟩), Iso.refl _⟩ := by
      intro U' y
      change Ssep.space.map (Quiver.Hom.op y) (Ssep.pointOf cT) = _
      rw [← Ssep.pointOf_restrict (Quiver.Hom.op y) cT]
      apply (Ssep.pointOf_eq_iff).2
      let v : op W ⟶ U' := Quiver.Hom.op y
      let xT : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ :=
        show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩
      have hcompNatHom :
          ((b.vcomp q).naturality v.toLoc).hom.toNatTrans.app xT =
            (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).hom.toNatTrans.app xT) ≫
              (q.naturality v.toLoc).hom.toNatTrans.app
                ((b.app ⟨op W⟩).toFunctor.obj xT) := by
        change 𝟙 _ ≫ (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).hom.toNatTrans.app xT) ≫
            𝟙 _ ≫ (q.naturality v.toLoc).hom.toNatTrans.app
              ((b.app ⟨op W⟩).toFunctor.obj xT) ≫ 𝟙 _ = _
        simp only [Category.id_comp, Category.comp_id]
      have hcompNatInv :
          ((b.vcomp q).naturality v.toLoc).inv.toNatTrans.app xT =
            (q.naturality v.toLoc).inv.toNatTrans.app
                ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
              (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app xT) := by
        have hi : IsIso (((b.vcomp q).naturality v.toLoc).hom.toNatTrans.app xT) :=
          ⟨((b.vcomp q).naturality v.toLoc).inv.toNatTrans.app xT,
            Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
        apply (cancel_mono (((b.vcomp q).naturality v.toLoc).hom.toNatTrans.app xT)).1
        have h1 := Cat.Hom.inv_hom_id_toNatTrans_app ((b.vcomp q).naturality v.toLoc) xT
        have h2 := Cat.Hom.inv_hom_id_toNatTrans_app (q.naturality v.toLoc)
          ((b.app ⟨op W⟩).toFunctor.obj xT)
        have h3 : (q.naturality v.toLoc).inv.toNatTrans.app
              ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
            (q.naturality v.toLoc).hom.toNatTrans.app
              ((b.app ⟨op W⟩).toFunctor.obj xT) =
          ((q.naturality v.toLoc).inv.toNatTrans.app
              ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
            (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app xT)) ≫
            ((b.vcomp q).naturality v.toLoc).hom.toNatTrans.app xT := by
          rw [hcompNatHom]
          erw [Category.assoc, ← Category.assoc ((q.app ⟨U'⟩).toFunctor.map _),
            ← CategoryTheory.Functor.map_comp,
            Cat.Hom.inv_hom_id_toNatTrans_app (b.naturality v.toLoc) xT,
            CategoryTheory.Functor.map_id, Category.id_comp]
          rfl
        exact h1.trans (h2.symm.trans h3)
      refine ⟨CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (b.naturality v.toLoc)).app xT).symm (Iso.refl _) ?_⟩
      have hs : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q (b.vcomp q) v).obj cT).iso.hom = _ :=
        twoFibreProduct_map_obj_iso_hom.{u, u + 1} q (b.vcomp q) v cT
      rw [hs, hcompNatInv]
      change (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app xT) ≫
          𝟙 _ =
        ((q.naturality v.toLoc).hom.toNatTrans.app ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
          (T.toSchPseudofunctor.map v.toLoc).toFunctor.map (𝟙 _) ≫
          (q.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
          (q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app xT)) ≫
          ((b.vcomp q).app ⟨U'⟩).toFunctor.map (𝟙 _)
      have hgi : (q.naturality v.toLoc).hom.toNatTrans.app
            ((b.app ⟨op W⟩).toFunctor.obj xT) ≫
          (q.naturality v.toLoc).inv.toNatTrans.app
            ((b.app ⟨op W⟩).toFunctor.obj xT) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (q.naturality v.toLoc)
          ((b.app ⟨op W⟩).toFunctor.obj xT)
      simp [Category.assoc, hgi]
      exact (Category.comp_id
        ((q.app ⟨U'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app xT))).symm
    have hcart : IsPullback m RY.toBase qmap k :=
      spaceRep_postcomp_cartesian q a b RY RT Ssep m qmap k hmPt hqPt hk
    let j : RY.isomSpace ⟶ RT.isomSpace :=
      equalizer.lift (equalizer.ι RY.toSource RY.toBase ≫ m) (by
        show (equalizer.ι RY.toSource RY.toBase ≫ m) ≫ RT.toSource =
          (equalizer.ι RY.toSource RY.toBase ≫ m) ≫ RT.toBase
        rw [Category.assoc, Category.assoc, hmSource, hmBase]
        exact equalizer.condition _ _)
    have hjι : j ≫ equalizer.ι RT.toSource RT.toBase =
        equalizer.ι RY.toSource RY.toBase ≫ m := equalizer.lift_ι _ _
    have hjBase : j ≫ RT.isomToBase = RY.isomToBase :=
      (congrArg (fun φ => j ≫ φ) (SpaceRep.isomToBase_eq RT)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun φ => φ ≫ RT.toBase) hjι).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fun φ => equalizer.ι RY.toSource RY.toBase ≫ φ) hmBase).trans
                (SpaceRep.isomToBase_eq RY).symm))))
    let qI : RT.isomSpace ⟶ Ssep.space :=
      equalizer.ι RT.toSource RT.toBase ≫ qmap
    have hpoint_snd : ∀ (s : Scheme.{u}ᵒᵖ)
        (c : CategoricalPullback (q.app ⟨s⟩).toFunctor
          ((b.vcomp q).app ⟨s⟩).toFunctor),
        Ssep.toBase.app s (Ssep.pointOf c) =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) s c.snd := by
      intro s c
      rw [Ssep.toBase_app]
      obtain ⟨e⟩ : Nonempty (Ssep.objOf (Ssep.pointOf c) ≅ c) :=
        (Ssep.pointOf_eq_iff).1 (Ssep.pointOf_objOf _)
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    have hqmapBase : qmap ≫ Ssep.toBase = RT.toBase := by
      ext s x
      change Ssep.toBase.app s (qmap.app s x) = RT.toBase.app s x
      rw [hqPt, hpoint_snd, RT.toBase_app]
      rfl
    have hkBase : k ≫ Ssep.toBase = 𝟙 (yoneda.obj W) := by
      ext s y
      change Ssep.toBase.app s (k.app s y) = y
      rw [hk, hpoint_snd]
      rfl
    have hqIbase : qI ≫ Ssep.toBase = RT.isomToBase := by
      show (equalizer.ι RT.toSource RT.toBase ≫ qmap) ≫ Ssep.toBase = _
      rw [Category.assoc, hqmapBase]
      exact (SpaceRep.isomToBase_eq RT).symm
    have hcond : j ≫ qI = RY.isomToBase ≫ k :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun φ => φ ≫ qmap) hjι).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => equalizer.ι RY.toSource RY.toBase ≫ φ) hcart.w).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (fun φ => φ ≫ k) (SpaceRep.isomToBase_eq RY).symm)))))
    have hLcond : (pullback.fst qI k ≫ equalizer.ι RT.toSource RT.toBase) ≫ qmap =
        pullback.snd qI k ≫ k :=
      (Category.assoc _ _ _).trans pullback.condition
    let L : pullback qI k ⟶ RY.space :=
      hcart.lift (pullback.fst qI k ≫ equalizer.ι RT.toSource RT.toBase)
        (pullback.snd qI k) hLcond
    have hLm : L ≫ m = pullback.fst qI k ≫ equalizer.ι RT.toSource RT.toBase :=
      hcart.lift_fst _ _ hLcond
    have hLbase : L ≫ RY.toBase = pullback.snd qI k := hcart.lift_snd _ _ hLcond
    have hLeq : L ≫ RY.toSource = L ≫ RY.toBase :=
      calc L ≫ RY.toSource = L ≫ (m ≫ RT.toSource) :=
            congrArg (fun φ => L ≫ φ) hmSource.symm
        _ = (L ≫ m) ≫ RT.toSource := (Category.assoc _ _ _).symm
        _ = (pullback.fst qI k ≫ equalizer.ι RT.toSource RT.toBase) ≫ RT.toSource :=
            congrArg (fun φ => φ ≫ RT.toSource) hLm
        _ = pullback.fst qI k ≫ (equalizer.ι RT.toSource RT.toBase ≫ RT.toSource) :=
            Category.assoc _ _ _
        _ = pullback.fst qI k ≫ (equalizer.ι RT.toSource RT.toBase ≫ RT.toBase) :=
            congrArg (fun φ => pullback.fst qI k ≫ φ) (equalizer.condition _ _)
        _ = pullback.fst qI k ≫ RT.isomToBase :=
            congrArg (fun φ => pullback.fst qI k ≫ φ) (SpaceRep.isomToBase_eq RT).symm
        _ = pullback.fst qI k ≫ (qI ≫ Ssep.toBase) :=
            congrArg (fun φ => pullback.fst qI k ≫ φ) hqIbase.symm
        _ = (pullback.fst qI k ≫ qI) ≫ Ssep.toBase := (Category.assoc _ _ _).symm
        _ = (pullback.snd qI k ≫ k) ≫ Ssep.toBase :=
            congrArg (fun φ => φ ≫ Ssep.toBase) pullback.condition
        _ = pullback.snd qI k ≫ (k ≫ Ssep.toBase) := Category.assoc _ _ _
        _ = pullback.snd qI k ≫ 𝟙 (yoneda.obj W) :=
            congrArg (fun φ => pullback.snd qI k ≫ φ) hkBase
        _ = pullback.snd qI k := Category.comp_id _
        _ = L ≫ RY.toBase := hLbase.symm
    let homL : pullback qI k ⟶ RY.isomSpace := equalizer.lift L hLeq
    let invL : RY.isomSpace ⟶ pullback qI k := pullback.lift j RY.isomToBase hcond
    have hhomι : homL ≫ equalizer.ι RY.toSource RY.toBase = L :=
      equalizer.lift_ι L hLeq
    have hhomj : homL ≫ j = pullback.fst qI k := by
      apply equalizer.hom_ext
      calc (homL ≫ j) ≫ equalizer.ι RT.toSource RT.toBase
          = homL ≫ (j ≫ equalizer.ι RT.toSource RT.toBase) := Category.assoc _ _ _
        _ = homL ≫ (equalizer.ι RY.toSource RY.toBase ≫ m) :=
            congrArg (fun φ => homL ≫ φ) hjι
        _ = (homL ≫ equalizer.ι RY.toSource RY.toBase) ≫ m :=
            (Category.assoc _ _ _).symm
        _ = L ≫ m := congrArg (fun φ => φ ≫ m) hhomι
        _ = pullback.fst qI k ≫ equalizer.ι RT.toSource RT.toBase := hLm
    have hhomπ : homL ≫ RY.isomToBase = pullback.snd qI k :=
      calc homL ≫ RY.isomToBase
          = homL ≫ (equalizer.ι RY.toSource RY.toBase ≫ RY.toBase) :=
            congrArg (fun φ => homL ≫ φ) (SpaceRep.isomToBase_eq RY)
        _ = (homL ≫ equalizer.ι RY.toSource RY.toBase) ≫ RY.toBase :=
            (Category.assoc _ _ _).symm
        _ = L ≫ RY.toBase := congrArg (fun φ => φ ≫ RY.toBase) hhomι
        _ = pullback.snd qI k := hLbase
    let e : pullback qI k ≅ RY.isomSpace :=
      { hom := homL
        inv := invL
        hom_inv_id := by
          apply pullback.hom_ext
          · calc (homL ≫ invL) ≫ pullback.fst qI k
                = homL ≫ (invL ≫ pullback.fst qI k) := Category.assoc _ _ _
              _ = homL ≫ j :=
                  congrArg (fun φ => homL ≫ φ) (pullback.lift_fst j RY.isomToBase hcond)
              _ = pullback.fst qI k := hhomj
              _ = 𝟙 (pullback qI k) ≫ pullback.fst qI k :=
                  (Category.id_comp _).symm
          · calc (homL ≫ invL) ≫ pullback.snd qI k
                = homL ≫ (invL ≫ pullback.snd qI k) := Category.assoc _ _ _
              _ = homL ≫ RY.isomToBase :=
                  congrArg (fun φ => homL ≫ φ) (pullback.lift_snd j RY.isomToBase hcond)
              _ = pullback.snd qI k := hhomπ
              _ = 𝟙 (pullback qI k) ≫ pullback.snd qI k :=
                  (Category.id_comp _).symm
        inv_hom_id := by
          apply equalizer.hom_ext
          have hinvL : invL ≫ L = equalizer.ι RY.toSource RY.toBase := by
            apply hcart.hom_ext
            · exact (Category.assoc _ _ _).trans
                ((congrArg (fun φ => invL ≫ φ) hLm).trans
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (fun φ => φ ≫ equalizer.ι RT.toSource RT.toBase)
                      (pullback.lift_fst j RY.isomToBase hcond)).trans hjι)))
            · exact (Category.assoc _ _ _).trans
                ((congrArg (fun φ => invL ≫ φ) hLbase).trans
                  ((pullback.lift_snd j RY.isomToBase hcond).trans
                    (SpaceRep.isomToBase_eq RY)))
          exact ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => invL ≫ φ) hhomι).trans hinvL)).trans
            (Category.id_comp _).symm }
    have h1 : IsPullback j RY.isomToBase qI k :=
      IsPullback.of_iso_pullback ⟨hcond⟩ e.symm
        (pullback.lift_fst j RY.isomToBase hcond)
        (pullback.lift_snd j RY.isomToBase hcond)
    have hISTalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace RT.isomSpace :=
      hisomAlg RT
    have hISYalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace RY.isomSpace :=
      hisomAlg RY
    have hjPull : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ RT.isomSpace),
        ∃ (P0 : SchemePresheaf.{u}) (k0 : P0 ⟶ RY.isomSpace)
          (q0 : P0 ⟶ yoneda.obj Z), IsPullback k0 q0 j z ∧ IsQuasiCompactHom q0 := by
      intro Z z
      have hd := (isSeparatedHom_iff Ssep.toBase).mp hSsep
      have hℓcond : (z ≫ qI) ≫ Ssep.toBase =
          (z ≫ RT.isomToBase ≫ k) ≫ Ssep.toBase :=
        (Category.assoc _ _ _).trans
          ((congrArg (fun φ => z ≫ φ) hqIbase).trans (by
            simp only [Category.assoc, hkBase, Category.comp_id]))
      let ℓ : yoneda.obj Z ⟶ pullback Ssep.toBase Ssep.toBase :=
        pullback.lift (z ≫ qI) (z ≫ RT.isomToBase ≫ k) hℓcond
      have hℓfst : ℓ ≫ pullback.fst Ssep.toBase Ssep.toBase = z ≫ qI :=
        pullback.lift_fst _ _ hℓcond
      have hℓsnd : ℓ ≫ pullback.snd Ssep.toBase Ssep.toBase = z ≫ RT.isomToBase ≫ k :=
        pullback.lift_snd _ _ hℓcond
      haveI := hd.property_snd ℓ
      -- The pullback of `j` along `z`, as a presheaf.
      let P0 : SchemePresheaf.{u} := pullback j z
      let k0 : P0 ⟶ RY.isomSpace := pullback.fst j z
      let q0 : P0 ⟶ yoneda.obj Z := pullback.snd j z
      -- Its comparison map to the pullback of the diagonal of `Ssep.toBase` along `ℓ`.
      have hαcond : (k0 ≫ RY.isomToBase ≫ k) ≫ pullback.diagonal Ssep.toBase =
          q0 ≫ ℓ := by
        apply pullback.hom_ext
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => (k0 ≫ RY.isomToBase ≫ k) ≫ φ)
              (pullback.diagonal_fst Ssep.toBase)).trans (Category.comp_id _))).trans
            ((congrArg (fun φ => k0 ≫ φ) h1.w.symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (fun φ => φ ≫ qI) pullback.condition).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg (fun φ => q0 ≫ φ) hℓfst.symm)))))
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => (k0 ≫ RY.isomToBase ≫ k) ≫ φ)
              (pullback.diagonal_snd Ssep.toBase)).trans (Category.comp_id _))).trans
            ((congrArg (fun φ => k0 ≫ φ ≫ k) hjBase.symm).trans
              ((congrArg (fun φ => k0 ≫ φ) (Category.assoc _ _ _)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (fun φ => φ ≫ (RT.isomToBase ≫ k))
                    pullback.condition).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (fun φ => q0 ≫ φ) hℓsnd.symm))))))
      let α : P0 ⟶ pullback (pullback.diagonal Ssep.toBase) ℓ :=
        pullback.lift (k0 ≫ RY.isomToBase ≫ k) q0 hαcond
      have hαfst : α ≫ pullback.fst (pullback.diagonal Ssep.toBase) ℓ =
          k0 ≫ RY.isomToBase ≫ k := pullback.lift_fst _ _ hαcond
      have hαsnd : α ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ = q0 :=
        pullback.lift_snd _ _ hαcond
      -- The inverse comparison map, through `h1`.
      have hmapcond : (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z) ≫ qI =
          (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z ≫ RT.isomToBase) ≫ k := by
        exact ((Category.assoc _ _ _).trans
              ((congrArg (fun φ => pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ φ)
                hℓfst.symm).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (fun φ => φ ≫ pullback.fst Ssep.toBase Ssep.toBase)
                    (pullback.condition (f := pullback.diagonal Ssep.toBase) (g := ℓ)).symm).trans
                    ((Category.assoc _ _ _).trans
                      ((congrArg (fun φ =>
                        pullback.fst (pullback.diagonal Ssep.toBase) ℓ ≫ φ)
                        (pullback.diagonal_fst Ssep.toBase)).trans
                        (Category.comp_id _))))))).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (fun φ => pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ φ)
                  (Category.assoc z RT.isomToBase k)).trans
                  ((congrArg (fun φ =>
                    pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ φ)
                    hℓsnd.symm).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (fun φ => φ ≫ pullback.snd Ssep.toBase Ssep.toBase)
                        (pullback.condition (f := pullback.diagonal Ssep.toBase) (g := ℓ)).symm).trans
                        ((Category.assoc _ _ _).trans
                          ((congrArg (fun φ =>
                            pullback.fst (pullback.diagonal Ssep.toBase) ℓ ≫ φ)
                            (pullback.diagonal_snd Ssep.toBase)).trans
                            (Category.comp_id _)))))))).symm
      let mapISY : pullback (pullback.diagonal Ssep.toBase) ℓ ⟶ RY.isomSpace :=
        h1.lift (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z)
          (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z ≫ RT.isomToBase) hmapcond
      have hβcond : mapISY ≫ j =
          pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z :=
        h1.lift_fst _ _ hmapcond
      have hmapsnd : mapISY ≫ RY.isomToBase =
          pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z ≫ RT.isomToBase :=
        h1.lift_snd _ _ hmapcond
      let β : pullback (pullback.diagonal Ssep.toBase) ℓ ⟶ P0 :=
        pullback.lift mapISY (pullback.snd (pullback.diagonal Ssep.toBase) ℓ) hβcond
      have hβfst : β ≫ k0 = mapISY := pullback.lift_fst _ _ hβcond
      have hβsnd : β ≫ q0 = pullback.snd (pullback.diagonal Ssep.toBase) ℓ :=
        pullback.lift_snd _ _ hβcond
      have hαmap : α ≫ mapISY = k0 := by
        apply h1.hom_ext
        · calc (α ≫ mapISY) ≫ j = α ≫ (mapISY ≫ j) := Category.assoc _ _ _
            _ = α ≫ (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z) := by
                  rw [hβcond]
            _ = (α ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ) ≫ z :=
                  (Category.assoc _ _ _).symm
            _ = q0 ≫ z := by rw [hαsnd]
            _ = k0 ≫ j := (pullback.condition (f := j) (g := z)).symm
        · calc (α ≫ mapISY) ≫ RY.isomToBase
              = α ≫ (mapISY ≫ RY.isomToBase) := Category.assoc _ _ _
            _ = α ≫ (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z ≫
                  RT.isomToBase) := by rw [hmapsnd]
            _ = (α ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ) ≫
                  (z ≫ RT.isomToBase) := (Category.assoc _ _ _).symm
            _ = q0 ≫ (z ≫ RT.isomToBase) := by rw [hαsnd]
            _ = (q0 ≫ z) ≫ RT.isomToBase := (Category.assoc _ _ _).symm
            _ = (k0 ≫ j) ≫ RT.isomToBase := by
                  rw [pullback.condition (f := j) (g := z)]
            _ = k0 ≫ (j ≫ RT.isomToBase) := Category.assoc _ _ _
            _ = k0 ≫ RY.isomToBase := by rw [hjBase]
      have hαβ : α ≫ β = 𝟙 P0 := by
        apply pullback.hom_ext
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => α ≫ φ) hβfst).trans hαmap)).trans
            (Category.id_comp _).symm
        · exact ((Category.assoc _ _ _).trans
            ((congrArg (fun φ => α ≫ φ) hβsnd).trans hαsnd)).trans
            (Category.id_comp _).symm
      have hβα : β ≫ α = 𝟙 (pullback (pullback.diagonal Ssep.toBase) ℓ) := by
        apply pullback.hom_ext
        · calc (β ≫ α) ≫ pullback.fst (pullback.diagonal Ssep.toBase) ℓ
              = β ≫ (α ≫ pullback.fst (pullback.diagonal Ssep.toBase) ℓ) :=
                Category.assoc _ _ _
            _ = β ≫ (k0 ≫ RY.isomToBase ≫ k) := by rw [hαfst]
            _ = (β ≫ k0) ≫ (RY.isomToBase ≫ k) := (Category.assoc _ _ _).symm
            _ = mapISY ≫ (RY.isomToBase ≫ k) := by rw [hβfst]
            _ = (mapISY ≫ RY.isomToBase) ≫ k := (Category.assoc _ _ _).symm
            _ = (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ z ≫
                  RT.isomToBase) ≫ k := by rw [hmapsnd]
            _ = pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫
                  ((z ≫ RT.isomToBase) ≫ k) := Category.assoc _ _ _
            _ = pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫
                  (z ≫ (RT.isomToBase ≫ k)) := by
                  rw [Category.assoc z RT.isomToBase k]
            _ = pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫
                  (ℓ ≫ pullback.snd Ssep.toBase Ssep.toBase) := by rw [hℓsnd]
            _ = (pullback.snd (pullback.diagonal Ssep.toBase) ℓ ≫ ℓ) ≫
                  pullback.snd Ssep.toBase Ssep.toBase := (Category.assoc _ _ _).symm
            _ = (pullback.fst (pullback.diagonal Ssep.toBase) ℓ ≫
                  pullback.diagonal Ssep.toBase) ≫
                  pullback.snd Ssep.toBase Ssep.toBase := by
                  rw [pullback.condition (f := pullback.diagonal Ssep.toBase) (g := ℓ)]
            _ = pullback.fst (pullback.diagonal Ssep.toBase) ℓ := by
                  rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
            _ = 𝟙 (pullback (pullback.diagonal Ssep.toBase) ℓ) ≫
                  pullback.fst (pullback.diagonal Ssep.toBase) ℓ :=
                (Category.id_comp _).symm
        · calc (β ≫ α) ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ
              = β ≫ (α ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ) :=
                Category.assoc _ _ _
            _ = β ≫ q0 := by rw [hαsnd]
            _ = pullback.snd (pullback.diagonal Ssep.toBase) ℓ := hβsnd
            _ = 𝟙 (pullback (pullback.diagonal Ssep.toBase) ℓ) ≫
                  pullback.snd (pullback.diagonal Ssep.toBase) ℓ :=
                (Category.id_comp _).symm
      -- The isomorphism with the representing scheme, over `Z`.
      have hpbΔ := hd.rep.isPullback ℓ
      let e : P0 ≅ yoneda.obj (hd.rep.pullback ℓ) :=
        { hom := α ≫ hpbΔ.isoPullback.inv
          inv := hpbΔ.isoPullback.hom ≫ β
          hom_inv_id := (Category.assoc _ _ _).trans
            ((congrArg (fun φ => α ≫ φ)
              (Category.assoc _ _ _).symm).trans
              ((congrArg (fun φ => α ≫ φ ≫ β) hpbΔ.isoPullback.inv_hom_id).trans
                ((congrArg (fun φ => α ≫ φ) (Category.id_comp _)).trans hαβ)))
          inv_hom_id := (Category.assoc _ _ _).trans
            ((congrArg (fun φ => hpbΔ.isoPullback.hom ≫ φ)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (fun φ => φ ≫ hpbΔ.isoPullback.inv) hβα).trans
                  (Category.id_comp _)))).trans
              hpbΔ.isoPullback.hom_inv_id) }
      refine ⟨P0, k0, q0, IsPullback.of_hasPullback j z, ?_⟩
      have hqcΔ : IsQuasiCompactHom (yoneda.map (hd.rep.snd ℓ)) :=
        (scheme_agreement (hd.rep.snd ℓ)).2.2.2.2.2.2.1.mpr
          (instQuasiCompactOfIsAffineHom (hd.rep.snd ℓ))
      refine hisoOverQC e ?_ hqcΔ
      calc e.hom ≫ yoneda.map (hd.rep.snd ℓ)
          = α ≫ (hpbΔ.isoPullback.inv ≫ yoneda.map (hd.rep.snd ℓ)) :=
            Category.assoc _ _ _
        _ = α ≫ pullback.snd (pullback.diagonal Ssep.toBase) ℓ :=
            congrArg (fun φ => α ≫ φ) hpbΔ.isoPullback_inv_snd
        _ = q0 := hαsnd
    refine ⟨RY, ?_, ?_⟩
    · rw [← hjBase]
      exact isQuasiCompactHom_comp_of_pullbacks j RT.isomToBase hISYalg hISTalg
        hRTqc hjPull
    · intro V hV s
      let sT : yoneda.obj V ⟶ pullback RT.isomToBase RT.isomToBase :=
        s ≫ pullback.map RY.isomToBase RY.isomToBase RT.isomToBase RT.isomToBase j j
          (𝟙 (yoneda.obj W))
          ((Category.comp_id _).trans hjBase.symm)
          ((Category.comp_id _).trans hjBase.symm)
      have hsTfst : sT ≫ pullback.fst RT.isomToBase RT.isomToBase =
          s ≫ pullback.fst RY.isomToBase RY.isomToBase ≫ j := by
        simp only [sT, Category.assoc, pullback.map, pullback.lift_fst]
      have hsTsnd : sT ≫ pullback.snd RT.isomToBase RT.isomToBase =
          s ≫ pullback.snd RY.isomToBase RY.isomToBase ≫ j := by
        simp only [sT, Category.assoc, pullback.map, pullback.lift_snd]
      have hδcond : (pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j) ≫
            pullback.diagonal RT.isomToBase =
          pullback.snd (pullback.diagonal RY.isomToBase) s ≫ sT := by
        apply pullback.hom_ext
        · calc ((pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j) ≫
                pullback.diagonal RT.isomToBase) ≫
                pullback.fst RT.isomToBase RT.isomToBase
              = pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j := by
                  rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
            _ = (pullback.fst (pullback.diagonal RY.isomToBase) s ≫
                  pullback.diagonal RY.isomToBase) ≫
                  pullback.fst RY.isomToBase RY.isomToBase ≫ j := by
                  simp only [Category.assoc, pullback.diagonal_fst_assoc, Category.comp_id]
            _ = (pullback.snd (pullback.diagonal RY.isomToBase) s ≫ s) ≫
                  pullback.fst RY.isomToBase RY.isomToBase ≫ j := by
                  rw [pullback.condition (f := pullback.diagonal RY.isomToBase) (g := s)]
            _ = pullback.snd (pullback.diagonal RY.isomToBase) s ≫ sT ≫
                  pullback.fst RT.isomToBase RT.isomToBase := by
                  simp only [Category.assoc, ← hsTfst]
            _ = (pullback.snd (pullback.diagonal RY.isomToBase) s ≫ sT) ≫
                  pullback.fst RT.isomToBase RT.isomToBase :=
                (Category.assoc _ _ _).symm
        · calc ((pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j) ≫
                pullback.diagonal RT.isomToBase) ≫
                pullback.snd RT.isomToBase RT.isomToBase
              = pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j := by
                  rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
            _ = (pullback.fst (pullback.diagonal RY.isomToBase) s ≫
                  pullback.diagonal RY.isomToBase) ≫
                  pullback.snd RY.isomToBase RY.isomToBase ≫ j := by
                  simp only [Category.assoc, pullback.diagonal_snd_assoc, Category.comp_id]
            _ = (pullback.snd (pullback.diagonal RY.isomToBase) s ≫ s) ≫
                  pullback.snd RY.isomToBase RY.isomToBase ≫ j := by
                  rw [pullback.condition (f := pullback.diagonal RY.isomToBase) (g := s)]
            _ = pullback.snd (pullback.diagonal RY.isomToBase) s ≫ sT ≫
                  pullback.snd RT.isomToBase RT.isomToBase := by
                  simp only [Category.assoc, ← hsTsnd]
            _ = (pullback.snd (pullback.diagonal RY.isomToBase) s ≫ sT) ≫
                  pullback.snd RT.isomToBase RT.isomToBase :=
                (Category.assoc _ _ _).symm
      let δ : pullback (pullback.diagonal RY.isomToBase) s ⟶
          pullback (pullback.diagonal RT.isomToBase) sT :=
        pullback.lift (pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j)
          (pullback.snd (pullback.diagonal RY.isomToBase) s) hδcond
      have hδfst : δ ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT =
          pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j :=
        pullback.lift_fst _ _ hδcond
      have hδsnd : δ ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT =
          pullback.snd (pullback.diagonal RY.isomToBase) s :=
        pullback.lift_snd _ _ hδcond
      have hDTqc : IsQuasiCompactHom (pullback.snd (pullback.diagonal RT.isomToBase) sT) :=
        hRTqs V hV sT
      have hDYalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
          (pullback (pullback.diagonal RY.isomToBase) s) :=
        isAlgebraicSpace_pullback _ _ (hisomAlg RY)
          (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj V)
          (isAlgebraicSpace_pullback _ _ hISYalg hISYalg
            (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj W))
      have hDTalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
          (pullback (pullback.diagonal RT.isomToBase) sT) :=
        isAlgebraicSpace_pullback _ _ (hisomAlg RT)
          (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj V)
          (isAlgebraicSpace_pullback _ _ hISTalg hISTalg
            (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj W))
      have hcongr : pullback.snd (pullback.diagonal RY.isomToBase) s =
          δ ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT := hδsnd.symm
      rw [hcongr]
      refine isQuasiCompactHom_comp_of_pullbacks δ
        (pullback.snd (pullback.diagonal RT.isomToBase) sT) hDYalg hDTalg hDTqc ?_
      intro Z z
      obtain ⟨P0, k0, q0, hpb0, hqc0⟩ :=
        hjPull Z (z ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT ≫
          pullback.diagonal RT.isomToBase ≫ pullback.fst RT.isomToBase RT.isomToBase)
      have hzI : z ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT =
          z ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT ≫
            pullback.diagonal RT.isomToBase ≫ pullback.fst RT.isomToBase RT.isomToBase := by
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      have hliftcond : k0 ≫ pullback.diagonal RY.isomToBase =
          (q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) ≫ s := by
        apply pullback.hom_ext
        · have hi_j : ((k0 ≫ pullback.diagonal RY.isomToBase) ≫
                pullback.fst RY.isomToBase RY.isomToBase) ≫ j =
              ((q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) ≫ s) ≫
                pullback.fst RY.isomToBase RY.isomToBase ≫ j := by
            simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_fst_assoc,
              Category.comp_id, ← hsTfst,
              ← pullback.condition_assoc (f := pullback.diagonal RT.isomToBase) (g := sT),
              hzI, hpb0.w]
          have hi_π : ((k0 ≫ pullback.diagonal RY.isomToBase) ≫
                pullback.fst RY.isomToBase RY.isomToBase) ≫ RY.isomToBase =
              ((q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) ≫ s) ≫
                pullback.fst RY.isomToBase RY.isomToBase ≫ RY.isomToBase := by
            have h := congrArg (fun φ => φ ≫ RT.isomToBase) hi_j
            simpa only [Category.assoc, ← hjBase] using h
          exact h1.hom_ext hi_j hi_π
        · have hii_j : ((k0 ≫ pullback.diagonal RY.isomToBase) ≫
                pullback.snd RY.isomToBase RY.isomToBase) ≫ j =
              ((q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) ≫ s) ≫
                pullback.snd RY.isomToBase RY.isomToBase ≫ j := by
            simp only [Category.assoc, pullback.diagonal_snd, pullback.diagonal_snd_assoc,
              Category.comp_id, ← hsTsnd,
              ← pullback.condition_assoc (f := pullback.diagonal RT.isomToBase) (g := sT),
              hzI, hpb0.w]
          have hii_π : ((k0 ≫ pullback.diagonal RY.isomToBase) ≫
                pullback.snd RY.isomToBase RY.isomToBase) ≫ RY.isomToBase =
              ((q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) ≫ s) ≫
                pullback.snd RY.isomToBase RY.isomToBase ≫ RY.isomToBase := by
            have h := congrArg (fun φ => φ ≫ RT.isomToBase) hii_j
            simpa only [Category.assoc, ← hjBase] using h
          exact h1.hom_ext hii_j hii_π
      let liftMapDY : P0 ⟶ pullback (pullback.diagonal RY.isomToBase) s :=
        pullback.lift k0 (q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT)
          hliftcond
      have hliftfst : liftMapDY ≫ pullback.fst (pullback.diagonal RY.isomToBase) s = k0 :=
        pullback.lift_fst _ _ hliftcond
      have hliftsnd : liftMapDY ≫ pullback.snd (pullback.diagonal RY.isomToBase) s =
          q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT :=
        pullback.lift_snd _ _ hliftcond
      have hφcond : liftMapDY ≫ δ = q0 ≫ z := by
        apply pullback.hom_ext
        · simp only [Category.assoc, hδfst, hzI, ← hpb0.w]
          simp only [← Category.assoc, hliftfst]
        · simp only [Category.assoc, hδsnd, hliftsnd]
      let φ : P0 ⟶ pullback δ z := pullback.lift liftMapDY q0 hφcond
      have hφfst : φ ≫ pullback.fst δ z = liftMapDY := pullback.lift_fst _ _ hφcond
      have hφsnd : φ ≫ pullback.snd δ z = q0 := pullback.lift_snd _ _ hφcond
      have hψcond : (pullback.fst δ z ≫
            pullback.fst (pullback.diagonal RY.isomToBase) s) ≫ j =
          pullback.snd δ z ≫
            (z ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT ≫
              pullback.diagonal RT.isomToBase ≫
                pullback.fst RT.isomToBase RT.isomToBase) := by
        calc (pullback.fst δ z ≫
              pullback.fst (pullback.diagonal RY.isomToBase) s) ≫ j
            = pullback.fst δ z ≫
                (pullback.fst (pullback.diagonal RY.isomToBase) s ≫ j) :=
              Category.assoc _ _ _
          _ = pullback.fst δ z ≫
                (δ ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT) := by
                rw [← hδfst]
          _ = (pullback.fst δ z ≫ δ) ≫
                pullback.fst (pullback.diagonal RT.isomToBase) sT :=
              (Category.assoc _ _ _).symm
          _ = (pullback.snd δ z ≫ z) ≫
                pullback.fst (pullback.diagonal RT.isomToBase) sT := by
                rw [pullback.condition (f := δ) (g := z)]
          _ = pullback.snd δ z ≫
                (z ≫ pullback.fst (pullback.diagonal RT.isomToBase) sT ≫
                  pullback.diagonal RT.isomToBase ≫
                    pullback.fst RT.isomToBase RT.isomToBase) := by
                rw [← hzI, Category.assoc]
      let ψ : pullback δ z ⟶ P0 :=
        hpb0.lift (pullback.fst δ z ≫ pullback.fst (pullback.diagonal RY.isomToBase) s)
          (pullback.snd δ z) hψcond
      have hψfst : ψ ≫ k0 =
          pullback.fst δ z ≫ pullback.fst (pullback.diagonal RY.isomToBase) s :=
        hpb0.lift_fst _ _ hψcond
      have hψsnd : ψ ≫ q0 = pullback.snd δ z := hpb0.lift_snd _ _ hψcond
      have hψlift : ψ ≫ liftMapDY = pullback.fst δ z := by
        apply pullback.hom_ext
        · calc ψ ≫ liftMapDY ≫ pullback.fst (pullback.diagonal RY.isomToBase) s
              = ψ ≫ k0 := by rw [hliftfst]
            _ = pullback.fst δ z ≫ pullback.fst (pullback.diagonal RY.isomToBase) s :=
                hψfst
        · calc ψ ≫ liftMapDY ≫ pullback.snd (pullback.diagonal RY.isomToBase) s
              = ψ ≫ (q0 ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT) := by
                  rw [hliftsnd]
            _ = (ψ ≫ q0) ≫ z ≫ pullback.snd (pullback.diagonal RT.isomToBase) sT :=
                (Category.assoc _ _ _).symm
            _ = pullback.snd δ z ≫ z ≫
                  pullback.snd (pullback.diagonal RT.isomToBase) sT := by
                  rw [hψsnd]
            _ = (pullback.fst δ z ≫ δ) ≫
                  pullback.snd (pullback.diagonal RT.isomToBase) sT := by
                  rw [pullback.condition (f := δ) (g := z), Category.assoc]
            _ = pullback.fst δ z ≫ pullback.snd (pullback.diagonal RY.isomToBase) s := by
                  rw [← hδsnd, Category.assoc]
      let φiso : P0 ≅ pullback δ z :=
        { hom := φ
          inv := ψ
          hom_inv_id := by
            apply hpb0.hom_ext
            · calc (φ ≫ ψ) ≫ k0 = φ ≫ (ψ ≫ k0) := Category.assoc _ _ _
                _ = φ ≫ (pullback.fst δ z ≫
                      pullback.fst (pullback.diagonal RY.isomToBase) s) := by
                      rw [hψfst]
                _ = (φ ≫ pullback.fst δ z) ≫
                      pullback.fst (pullback.diagonal RY.isomToBase) s :=
                    (Category.assoc _ _ _).symm
                _ = liftMapDY ≫ pullback.fst (pullback.diagonal RY.isomToBase) s := by
                      rw [hφfst]
                _ = k0 := hliftfst
                _ = 𝟙 P0 ≫ k0 := (Category.id_comp _).symm
            · calc (φ ≫ ψ) ≫ q0 = φ ≫ (ψ ≫ q0) := Category.assoc _ _ _
                _ = φ ≫ pullback.snd δ z := by rw [hψsnd]
                _ = q0 := hφsnd
                _ = 𝟙 P0 ≫ q0 := (Category.id_comp _).symm
          inv_hom_id := by
            apply pullback.hom_ext
            · calc (ψ ≫ φ) ≫ pullback.fst δ z = ψ ≫ (φ ≫ pullback.fst δ z) :=
                    Category.assoc _ _ _
                _ = ψ ≫ liftMapDY := by rw [hφfst]
                _ = pullback.fst δ z := hψlift
                _ = 𝟙 (pullback δ z) ≫ pullback.fst δ z :=
                    (Category.id_comp _).symm
            · calc (ψ ≫ φ) ≫ pullback.snd δ z = ψ ≫ (φ ≫ pullback.snd δ z) :=
                    Category.assoc _ _ _
                _ = ψ ≫ q0 := by rw [hφsnd]
                _ = pullback.snd δ z := hψsnd
                _ = 𝟙 (pullback δ z) ≫ pullback.snd δ z :=
                    (Category.id_comp _).symm }
      exact ⟨P0, liftMapDY, q0,
        IsPullback.of_iso_pullback ⟨hφcond⟩ φiso hφfst hφsnd, hqc0⟩

end HodgeAtoms.Stack
