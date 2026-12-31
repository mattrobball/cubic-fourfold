module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stack_chart_tools
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.quotient_chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_not_fixed
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_family_stabilizer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
import Mathlib.AlgebraicGeometry.Noetherian

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.Groupoids
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "T1" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

/-- For a closed equivariant map to a Deligne-Mumford stack, the points of the target quotient
that come from the source quotient form a closed set. -/
theorem isClosed_range_quotientMap (H : Grp (Over S)) [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [QuasiCompact H.X.hom] (X Y : FppfSliceStack S)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val) (f : A.action ⟶ B.action)
    (hf : Stack.IsClosedImmersion (coherentActionUnderlyingMap H X A Y B f).left) :
    @IsClosed _ (StackPoints.instTopologicalSpace (stackActionQuotient H Y B).X)
      (Set.range (stackPointsMap (stackActionQuotientMap H X Y A B f).left)) := by
  obtain ⟨n₀, t', n, t, hsq, sq, ht, hiso, -⟩ :=
    stackActionQuotientMap_unit_isTwoCartesian_forget H X Y A B f
  obtain ⟨hcont, hopen, hsurj⟩ := stackActionQuotient_unit_points_continuous_open_surjective H
    Y B hY.1 n t sq ht
  have hcl := isClosedMap_stackPointsMap_of_isProper hX hY _
    (isProperMorphismDMStacks_of_isClosedImmersion hX hY _ hf)
  rw [dmFiniteTypeProperStacks_pointsTopology, dmFiniteTypeProperStacks_pointsTopology]
    at hcont hopen hcl
  have key : ∀ {P Q R : Type (u + 1)} [TopologicalSpace P] [TopologicalSpace Q]
      [TopologicalSpace R] (q : P → Q) (g : R → P) (s : Set Q), Continuous q → IsOpenMap q →
      Function.Surjective q → IsClosedMap g → q ⁻¹' s = Set.range g → IsClosed s :=
    fun q g s hc ho hs hg h => (ho.isQuotientMap hc hs).isCoinducing.isClosed_preimage.mp
      (h ▸ hg.isClosed_range)
  refine @key _ _ _ (_) (_) (_) _ _ _ hcont hopen hsurj hcl ?_
  ext y
  exact (iff_of_eq (congrArg (fun φ : StackPoints _ → StackPoints _ => φ y ∈ Set.range
    (stackPointsMap (stackActionQuotientMap H X Y A B f).left))
      (stackPointsMap_eq_of_obj_iso n t' hiso))).trans
    (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ (isTwoCartesian_swap hsq) y)

/-- The part of a quotient of a Deligne-Mumford stack away from the image of a closed equivariant
map has a chart whose groupoid has locally quasi-finite stabilizer, when the automorphisms of
every geometric point of that part are points of a finite scheme. -/
theorem exists_finite_stabilizer_chart_of_closed (H : Grp (Over S)) [IsAffineHom H.X.hom]
    [Smooth H.X.hom] [QuasiCompact H.X.hom] (X Y : FppfSliceStack S)
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val) (f : A.action ⟶ B.action)
    (hcl : @IsClosed _ (StackPoints.instTopologicalSpace (stackActionQuotient H Y B).X)
      (Set.range (stackPointsMap (stackActionQuotientMap H X Y A B f).left)))
    (hfin : ∀ (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver H.X (Over.mk (𝟙 S))).X)
      (_ : ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice H.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor H).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice H.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
      (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ S)
      (c : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stackActionQuotient H Y B).X)
      (_ : Nonempty (@Iso ((schemeStack (Spec (.of K))).toSchPseudofunctor ⟶
        (quotientStackOver H.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (stackActionQuotientForget H Y B).left) ((schemeStackMap b).vcomp t)))
      (_ : ∀ p : (stackActionQuotient H X A).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
        IsEmpty (((stackActionQuotientMap H X Y A B f).left.app
          ⟨op (Spec (.of K))⟩).toFunctor.obj p ≅
            (c.app ⟨op (Spec (.of K))⟩).toFunctor.obj (mapObj (𝟙 _)))),
      let C := fun W : Over (Spec (.of K)) => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
      ∃ (E : Over (Spec (.of K))) (_ : IsFinite E.hom)
        (β : ∀ W : Over (Spec (.of K)), (C W ≅ C W) → (W ⟶ E)),
        (∀ W, Function.Injective (β W)) ∧
        ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
          (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
            β (Over.mk (g ≫ W.hom))
              (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)) :
    ∃ (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver H.X (Over.mk (𝟙 S))).X)
      (_ : ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice H.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor H).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice H.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
      (U : Over S) (_ : IsSeparated U.hom) (_ : LocallyOfFiniteType U.hom) (_ : QuasiCompact U.hom)
      (c : StackInGroupoids.Hom (schemeStack U.left) (stackActionQuotient H Y B).X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) c)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) c)
      (_ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
        (quotientStackOver H.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (stackActionQuotientForget H Y B).left) ((schemeStackMap U.hom).vcomp t)))
      (G : GroupoidScheme S) (o : G.objects ⟶ U), IsOpenImmersion o.left ∧
      (∀ x, x ∈ Set.range o.left ↔ StackPoints.ofScheme c x ∉
        Set.range (stackPointsMap (stackActionQuotientMap H X Y A B f).left)) ∧
      IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left)
        ((schemeStackMap o.left).vcomp c) ((schemeStackMap o.left).vcomp c) ∧
      QuasiCompact G.source.left ∧ Smooth G.source.left ∧ Smooth G.target.left ∧
      LocallyQuasiFinite (stabilizer G).hom := by
  obtain ⟨n, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian H Y B
  obtain ⟨U, p, hAff, hLFT, hEt, hSurj⟩ := exists_affine_etale_atlas
    (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY.1 hY.2.2
  obtain ⟨hts, htu⟩ := trivialTorsorMap_isRepresentableWith H t ht
  obtain ⟨c, hc⟩ : ∃ c, c = p.left.vcomp n := ⟨_, rfl⟩
  have hcs : IsRepresentableWith (HoldsViaSome @Smooth) c := by
    rw [hc]
    exact compositionRepresentableEtaleSmooth p.left n hEt
      (isRepresentableWith_fst_of_isTwoCartesian sq hts)
  have hcu : IsRepresentableWith (HoldsViaSome @Surjective) c := by
    rw [hc]
    exact compositionRepresentableSurjective p.left n hEt hSurj
      (isRepresentableWith_fst_of_isTwoCartesian sq htu)
  have hpb : p.left.vcomp (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase =
      schemeStackMap U.hom := Over.w p
  have θ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      (quotientStackOver H.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget H Y B).left) ((schemeStackMap U.hom).vcomp t)) := by
    rw [hc]
    exact (congrArg (fun q => Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      (quotientStackOver H.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((p.left.vcomp n).vcomp (stackActionQuotientForget H Y B).left)
      (Pseudofunctor.StrongTrans.vcomp q t))) hpb).mp
      (nonempty_vcomp_iso_of_isTwoCartesian sq p.left)
  let W : U.left.Opens := ⟨{x | StackPoints.ofScheme c x ∉ Set.range (stackPointsMap
      (stackActionQuotientMap H X Y A B f).left)},
    StackPoints.isOpen_iff_ofScheme.mp hcl.isOpen_compl _ c⟩
  let V : Over S := Over.mk (W.ι ≫ U.hom)
  let o : V ⟶ U := Over.homMk W.ι
  have hoo : IsOpenImmersion o.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hsep : IsSeparated U.hom := inferInstance
  have hqc : QuasiCompact U.hom := inferInstance
  have hln : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have hqo : QuasiCompact o.left := inferInstance
  have hVs : IsSeparated V.hom := inferInstanceAs (IsSeparated (o.left ≫ U.hom))
  have hVf : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (o.left ≫ U.hom))
  have hVq : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (o.left ≫ U.hom))
  let p' : StackOver.Hom ⟨schemeStack V.left, schemeStackMap V.hom⟩
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2) :=
    Over.homMk ((schemeStackMap o.left).vcomp p.left) (by
      refine (strongTrans_vcomp_assoc _ _ _).trans ?_
      refine (congrArg (fun q => (schemeStackMap o.left).vcomp q) hpb).trans ?_
      exact (schemeStackMap_comp_eq o.left U.hom).symm)
  have hp' : IsRepresentableWith (HoldsViaSome @Etale) p'.left :=
    compositionRepresentableEtale _ _ (schemeStackMap_representableEtale o.left) hEt
  obtain ⟨R, a, b, sqR, hsa, hsb, hqa, -⟩ := exists_quotient_chart_square_of_unit_torsor H
    Y B hY n t sq ht V p' hp'
  have hc' : p'.left.vcomp n = (schemeStackMap o.left).vcomp c :=
    (strongTrans_vcomp_assoc _ _ _).trans
      (congrArg (fun q => (schemeStackMap o.left).vcomp q) hc.symm)
  rw [hc'] at sqR
  obtain ⟨G, o', hoo', hr, hh, sqG, hqG, hsG, htG⟩ := exists_groupoid_of_open_square o a b c sqR
  have ho (x : U.left) : x ∈ Set.range o'.left ↔ StackPoints.ofScheme c x ∉
      Set.range (stackPointsMap (stackActionQuotientMap H X Y A B f).left) := by
    rw [hr]
    change x ∈ Set.range W.ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hGs : IsSeparated G.objects.hom := by rw [hh]; infer_instance
  obtain ⟨hlf, hlq⟩ := stabilizer_finiteType G
  refine ⟨t, ht, U, hsep, hLFT, hqc, c, hcs, hcu, θ, G, o', hoo', ho, sqG, hqG, hsG, htG, ?_⟩
  refine locallyQuasiFinite_stabilizer_of_finite_families G ((schemeStackMap o'.left).vcomp c) sqG ?_
  intro K _ _ v
  refine hfin t ht K (v ≫ o'.left ≫ U.hom)
    ((schemeStackMap v).vcomp ((schemeStackMap o'.left).vcomp c))
    (nonempty_schemeStackMap_vcomp_iso v o'.left U.hom c _ t θ) fun q => ⟨fun e => ?_⟩
  let x : Spec (CommRingCat.of K) := Classical.arbitrary _
  have h := ofScheme_mem_range_of_iso _
    (⟨CommRingCat.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩ : IsSpecOfField (Spec (.of K))) _ q e x
  have he : StackPoints.ofScheme ((schemeStackMap v).vcomp ((schemeStackMap o'.left).vcomp c)) x =
      StackPoints.ofScheme c (o'.left (v x)) :=
    (ofScheme_schemeStackMap_comp v _ x).trans (ofScheme_schemeStackMap_comp o'.left c (v x))
  exact (ho (o'.left (v x))).mp ⟨_, rfl⟩ ((congrArg (fun z => z ∈ Set.range (stackPointsMap
    (stackActionQuotientMap H X Y A B f).left)) he).mp h)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The part of the quotient of the ambient stack away from the fixed stack has a chart whose
groupoid has locally quasi-finite stabilizer. -/
theorem exists_finite_stabilizer_chart (D : TorusObstructionFixedData k) :
    ∃ (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T1).X (Over.mk (𝟙 S))).X)
      (_ : ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (T1).X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T1).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (T1).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
      (U : Over S) (_ : IsSeparated U.hom) (_ : LocallyOfFiniteType U.hom) (_ : QuasiCompact U.hom)
      (c : StackInGroupoids.Hom (schemeStack U.left)
        (stackActionQuotient T1 D.ambient.stack D.ambient.action).X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) c)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) c)
      (_ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (stackActionQuotientForget T1 D.ambient.stack D.ambient.action).left)
        ((schemeStackMap U.hom).vcomp t)))
      (G : GroupoidScheme S) (o : G.objects ⟶ U), IsOpenImmersion o.left ∧
      (∀ x, x ∈ Set.range o.left ↔ StackPoints.ofScheme c x ∉
        Set.range (stackPointsMap (stackActionQuotientMap T1 D.fixed.stack D.ambient.stack
          D.fixed.action D.ambient.action D.equivariantInclusion).left)) ∧
      IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left)
        ((schemeStackMap o.left).vcomp c) ((schemeStackMap o.left).vcomp c) ∧
      QuasiCompact G.source.left ∧ Smooth G.source.left ∧ Smooth G.target.left ∧
      LocallyQuasiFinite (stabilizer G).hom := by
  have := splitTorus_smooth (k := k) 1
  exact exists_finite_stabilizer_chart_of_closed T1 D.fixed.stack D.ambient.stack D.ambient.isDM
    D.fixed.action D.ambient.action D.equivariantInclusion
    (isClosed_range_quotientMap T1 D.fixed.stack D.ambient.stack D.fixed.isDM D.ambient.isDM
      D.fixed.action D.ambient.action D.equivariantInclusion D.inclusion.closed)
    (fun t ht K _ _ b c θ hc => exists_finite_family_of_not_fixed D t ht b c θ hc)

end HodgeAtoms.Stack
