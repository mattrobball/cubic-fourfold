module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.module_pullback_square_iso
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Pullbacks along the pieces of a finite clopen partition jointly reflect isomorphisms of
sheaves of modules on the small étale site of the ambient stack. -/
theorem pot_piece_pullbacks_jointlyReflectIsomorphisms
    {S : Scheme.{u}} {X : StackOver S} {ι : Type} [Finite ι]
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X)) :
    JointlyReflectIsomorphisms (fun i : ι =>
      Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left
          hX.1 (hPiece i).1)) := by
  classical
  let O_X := structureSheafCommRing X.X.toSchPseudofunctor
  obtain ⟨W, p, hpE, hpS⟩ := hX.1.exists_etale_atlas
  have hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  let O_W := structureSheafCommRing (schemeStack W).toSchPseudofunctor
  let x0 : X.X.toSchPseudofunctor.obj ⟨op W⟩ :=
    (p.app ⟨op W⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)
  choose Wi hWic hWi_iff using fun i =>
    partition.exists_clopen_mem_iff i W x0
  -- The open pieces `Wi i` cover `W`.
  have hcover : ∀ w : W, ∃ i, w ∈ Wi i := by
    intro w
    let V : Scheme.{u} := Spec (W.residueField w)
    let hV : IsSpecOfField V :=
      ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let g : V ⟶ W := W.fromSpecResidueField w
    have hg : ∀ v : V, g v = w := fun v => W.fromSpecResidueField_apply w v
    let xV := (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0
    have hmem : (Quot.mk _ ⟨V, hV, xV⟩ : StackPoints X.X) ∈
        (⋃ i, (Set.range
          (points_map_continuous ((partition.piece i).inclusionOver X).left).choose :
            Set (StackPoints X.X))) := by
      rw [partition.covers]
      trivial
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp hmem
    induction z using Quot.ind with
    | mk b =>
      refine ⟨j, ?_⟩
      have hprop : (partition.piece j).objects.prop ⟨op V⟩ xV := by
        refine ClosedSubstack.mem_of_points_eq (partition.piece j)
          ⟨V, hV, xV⟩ ⟨b.S, b.isSpecOfField, b.x.obj⟩ ?_ b.x.property
        exact hz.symm.trans
          (pointsMap_mk ((partition.piece j).inclusionOver X).left b.S b.isSpecOfField b.x)
      have hWj : ∀ v : V, g v ∈ Wi j := (hWi_iff j V g).mp hprop
      haveI : Nonempty V := (isSpecOfField_subsingleton hV).2
      let v : V := Classical.arbitrary V
      have hv : g v = w := hg v
      rw [← hv]
      exact hWj v
  -- Each `Wi i` maps into piece `i`.
  have hlift : ∀ i : ι, ∃ r : StackInGroupoids.Hom
      (schemeStack (Wi i).toScheme) (partition.piece i).toStack,
      r.vcomp ((partition.piece i).inclusionOver X).left =
        (HodgeAtoms.schemeStackMap (Wi i).ι).vcomp p := by
    intro i
    let q : StackInGroupoids.Hom (schemeStack (Wi i).toScheme) X.X :=
      (HodgeAtoms.schemeStackMap (Wi i).ι).vcomp p
    have hq : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack (Wi i).toScheme).toSchPseudofunctor.obj T),
        (partition.piece i).objects.prop T ((q.app T).toFunctor.obj w) := by
      intro T w
      rcases T with ⟨Tas⟩
      let V : Scheme.{u} := Tas.unop
      let e := Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Wi i).toScheme) Tas
      let a : V ⟶ (Wi i).toScheme := e w
      let g : V ⟶ W := a ≫ (Wi i).ι
      have hmem : ∀ v : V, g v ∈ Wi i := fun v => by
        have hv : (Wi i).ι (a v) ∈ (Wi i : Set W) := by
          rw [← AlgebraicGeometry.Scheme.Opens.range_ι (U := Wi i)]
          exact Set.mem_range_self (a v)
        exact hv
      have hbase : (partition.piece i).objects.prop ⟨op V⟩
          ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0) :=
        (hWi_iff i V g).mpr hmem
      have hw : w = e.symm a := (e.symm_apply_apply w).symm
      let wW : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op W)).symm (𝟙 W)
      let gW : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) (op V)).symm g
      have hF : ((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW = gW := by
        have h := StacksBridge.schemeStack_map_toLoc_mapObj (S := W) g.op (𝟙 W)
        rw [StacksBridge.mapObj_eq (𝟙 W),
          StacksBridge.mapObj_eq (g.op.unop ≫ 𝟙 W)] at h
        rw [Category.comp_id] at h
        exact h
      have hnat : (p.app ⟨Tas⟩).toFunctor.obj gW ≅
          (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x0 := by
        have h := Cat.Hom.toNatIso (p.naturality g.op.toLoc)
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor] at h
        have hx := h.app wW
        change (p.app ⟨Tas⟩).toFunctor.obj
              (((schemeStack W).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj wW) ≅
            (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((p.app ⟨op W⟩).toFunctor.obj wW) at hx
        rw [hF] at hx
        exact hx
      have hqobj : (q.app ⟨Tas⟩).toFunctor.obj w =
          (p.app ⟨Tas⟩).toFunctor.obj gW := by
        rw [hw]
        change (p.app ⟨Tas⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (Wi i).ι).app ⟨Tas⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj (Wi i).toScheme) Tas).symm a)) = _
        rw [HodgeAtoms.Stack.schemeStackMap_app_obj_point (Wi i).ι a]
      rw [hqobj]
      haveI := (partition.piece i).isClosedUnderIsomorphisms
      exact CategoryTheory.ObjectProperty.prop_of_iso
        ((partition.piece i).objects.prop ⟨Tas⟩) hnat.symm hbase
    haveI := (partition.piece i).isClosedUnderMapObj
    refine ⟨ClosedSubstack.lift (partition.piece i) q hq, ?_⟩
    change (Pseudofunctor.StrongTrans.vcomp
      (ClosedSubstack.lift (partition.piece i) q hq)
      (partition.piece i).objects.ι) = q
    exact ClosedSubstack.lift_comp_inclusion (partition.piece i) q hq
  choose ri hri using hlift
  -- Exactness of the pullback along the atlas `p`.
  have hExact :
      (Sheaf.modulePullback O_X O_W
        (inducedEtaleRingedToposMorphism p hX.1 hW)).Additive ∧
      PreservesFiniteLimits (Sheaf.modulePullback O_X O_W
        (inducedEtaleRingedToposMorphism p hX.1 hW)) ∧
      PreservesFiniteColimits (Sheaf.modulePullback O_X O_W
        (inducedEtaleRingedToposMorphism p hX.1 hW)) := by
    have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p := by
      refine ⟨hpE.1, hpE.2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := hpE.2.2 T t
      haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    let φ := inducedEtaleRingedToposMorphism p hX.1 hW
    let α := (sheafCompose (etaleTopology (schemeStack W).toSchPseudofunctor)
        (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
        (etaleTopology (schemeStack W).toSchPseudofunctor)).inv.app
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
    letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := etaleTopology (schemeStack W).toSchPseudofunctor)
      (K := etaleTopology (schemeStack W).toSchPseudofunctor) α).isRightAdjoint
    refine ⟨?_, (Sheaf.modulePullback_preserves_flat _ _ φ).2
      (representableFlat_induces_ringedToposFlat p hX.1 hW hflat)⟩
    exact Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ)
  -- Joint lifting of points through the atlas `p`.
  have hjoint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
      (x : T),
      ∃ (i : PUnit.{u + 1}) (R : SpaceRep p t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    obtain ⟨R, hS⟩ := hpS.2.2 T t
    rcases hS with ⟨π, hsurj⟩
    let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    have hg : Surjective g := hsurj
    obtain ⟨u, hu⟩ := hg.surj x
    refine ⟨PUnit.unit, R, Points.map π.a (schemePoint π.U u), ?_⟩
    calc
      Points.map R.toBase (Points.map π.a (schemePoint π.U u))
          = Points.map (π.a ≫ R.toBase) (schemePoint π.U u) :=
            (pointsMap_comp π.a R.toBase _).symm
      _ = Points.map (yoneda.map g) (schemePoint π.U u) := by
            rw [yoneda.map_preimage]
      _ = schemePoint T (g u) := schemePoint_map g u
      _ = schemePoint T x := by rw [hu]
  refine ⟨?_⟩
  intro M N f hf
  let Pfun := Sheaf.modulePullback O_X O_W
    (inducedEtaleRingedToposMorphism p hX.1 hW)
  have hAtlas : IsIso (Pfun.map f) := by
    refine isIso_of_modulePullback_openCover hW (fun i => Wi i) hcover
      (fun i => schemeStack_isDeligneMumford (Wi i).toScheme) (Pfun.map f) ?_
    intro i
    let Jfun := Sheaf.modulePullback O_X
      (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left
        hX.1 (hPiece i).1)
    let Qfun := Sheaf.modulePullback O_W
      (structureSheafCommRing (schemeStack (Wi i).toScheme).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap (Wi i).ι)
        hW (schemeStack_isDeligneMumford (Wi i).toScheme))
    let Rfun := Sheaf.modulePullback
      (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (Wi i).toScheme).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (ri i) (hPiece i).1
        (schemeStack_isDeligneMumford (Wi i).toScheme))
    haveI hJ : IsIso (Jfun.map f) := hf i
    haveI hR : IsIso (Rfun.map (Jfun.map f)) := inferInstance
    have hLR : IsIso ((Jfun ⋙ Rfun).map f) := hR
    obtain ⟨e⟩ := HodgeAtoms.Stack.modulePullback_square_iso
      (schemeStack_isDeligneMumford W) hX.1
      (schemeStack_isDeligneMumford (Wi i).toScheme) (hPiece i).1
      p (HodgeAtoms.schemeStackMap (Wi i).ι)
      (((partition.piece i).inclusionOver X).left) (ri i)
      (eqToIso (hri i))
    exact (CategoryTheory.NatIso.isIso_map_iff e f).mp hLR
  have hJR := HodgeAtoms.jointEtaleCharts_jointlyReflectIsomorphisms
    (X := X.X) (ι := PUnit.{u + 1}) (instLim := fun _ => hExact.2.1)
    (instColim := fun _ => hExact.2.2) hX.1
    (fun _ : PUnit.{u + 1} => W) (fun _ : PUnit.{u + 1} => p)
    (fun _ : PUnit.{u + 1} => hpE) hjoint
    (fun _ : PUnit.{u + 1} => schemeStack_isDeligneMumford W)
  haveI : ∀ _ : PUnit.{u + 1}, IsIso ((Sheaf.modulePullback O_X O_W
      (inducedEtaleRingedToposMorphism p hX.1 hW)).map f) := fun _ => hAtlas
  exact hJR.isIso f

end HodgeAtoms.Stack

