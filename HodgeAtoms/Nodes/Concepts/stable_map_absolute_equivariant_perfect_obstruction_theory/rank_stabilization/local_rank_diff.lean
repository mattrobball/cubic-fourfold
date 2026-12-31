module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPoint
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.flat_stalk
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.ranked_module_stalk
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullbacks_reflect
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_of_piece_pullbacks
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPointPair
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.TargetSitePoint
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

/-- A sheaf of modules whose sections are subsingleton over every refinement of a neighborhood
seen by a site point has zero stalk at that point. -/
theorem isZero_sheafModuleFiber_of_subsingleton_over
    {D : Type 1} [SmallCategory.{1} D] {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    (S : Sheaf Ktop CommRingCat.{1}) (q : Ktop.Point.{1})
    (M : SheafOfModules.{1} (ringCatSheaf S))
    {V₀ : D} (z₀ : q.fiber.obj V₀)
    (hsub : ∀ (W : D) (_g : W ⟶ V₀), Subsingleton (M.val.obj (op W))) :
    IsZero ((Stacks.sheafModuleFiberOfCommRing q S).obj M) := by
  have hsub_stalk : Subsingleton (Stacks.moduleStalk q S M) := by
    refine ⟨fun m₁ m₂ => ?_⟩
    have hzero : ∀ m : Stacks.moduleStalk q S M, m = 0 := by
      intro m
      obtain ⟨U, x, s, rfl⟩ := Stacks.moduleStalkGerm_jointly_surjective q S M m
      obtain ⟨W, w, g₁, g₂, hg₁, _hg₂⟩ :=
        Stacks.exists_common_neighborhood₂ q
          (fun _ : PUnit.{1} => U) (fun _ : PUnit.{1} => V₀) (fun _ => x) (fun _ => z₀)
      have hm : Stacks.moduleStalkGerm q S M W w ((M.val.map (g₁ PUnit.unit).op).hom s) =
          Stacks.moduleStalkGerm q S M U x s := by
        rw [Stacks.moduleStalkGerm_restrict q S M (g₁ PUnit.unit) w s, hg₁ PUnit.unit]
      rw [← hm]
      have := hsub W (g₂ PUnit.unit)
      have hs0 : (M.val.map (g₁ PUnit.unit).op).hom s = (0 : M.val.obj (op W)) :=
        Subsingleton.elim (α := M.val.obj (op W)) _ _
      rw [hs0]
      exact map_zero (Stacks.moduleStalkGerm q S M W w)
    rw [hzero m₁, hzero m₂]
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

/-- A finite locally free sheaf on a separated finite-type DM stack whose restriction to a piece
of a finite clopen partition has constant étale rank `r` has free stalk of rank `r` at any
Čech-site point whose image point sees an étale neighborhood factoring through that piece. -/
theorem stalk_modulePullback_free_of_piece_rank
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k)
    {D : Type 1} [SmallCategory.{1} D] {Ktop : GrothendieckTopology D}
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify Ktop AddCommGrpCat.{1}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (S : Sheaf Ktop CommRingCat.{1})
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing M.X.toSchPseudofunctor) S)
    (q : Ktop.Point.{1})
    (V₀ : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor)
    (hV₀_piece : ∀ (W : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor) (_g : W ⟶ V₀)
      (l : Fin k), l ≠ i →
      ∀ Y : DifferentialStackModules ((part.piece l).toStackOver M).X,
        Subsingleton (((potPieceDirectImage hM part hPiece l).obj Y).val.obj (op W)))
    (hV₀_seen : ∀ (f : Stacks.Sheaves.RingedToposModules.RingedToposHom
        ⟨D, Ktop, S⟩ ⟨AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor,
          etaleTopology M.X.toSchPseudofunctor, structureSheafCommRing M.X.toSchPseudofunctor⟩),
      f.toToposHom.inverseImage = φ.geometric.L →
      Nonempty ((Stacks.Sheaves.StalkPullback.targetSitePoint.{1, 1, 1, 1, 1} f q).fiber.obj V₀))
    (N : DifferentialStackModules M.X) (r : ℕ)
    (hr : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj N)) r) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj
        ((Sheaf.modulePullback _ S φ).obj N) ≅
      ModuleCat.of _ (ULift.{1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{1})).obj S.obj)) := by
  classical
  let hReflect := pot_piece_pullbacks_jointlyReflectIsomorphisms hM part hPiece
  let eN := (pot_piece_direct_image_natural_iso hM part hPiece hReflect).choose N
  -- Build a comparison sheaf `Nconst` that agrees with `N` on piece `i` and is free of rank `r` on all other pieces.
  let Yconst : ∀ l : Fin k, DifferentialStackModules ((part.piece l).toStackOver M).X := fun l =>
    if h : l = i then
      h ▸ (potPiecePullback hM part hPiece i).obj N
    else
      ⨁ fun _ : Fin r => SheafOfModules.unit (ringCatSheaf
        (structureSheafCommRing ((part.piece l).toStackOver M).X.toSchPseudofunctor))
  let Nconst : DifferentialStackModules M.X :=
    ⨁ fun l : Fin k => (potPieceDirectImage hM part hPiece l).obj (Yconst l)
  -- `Nconst` has global constant rank `r` on all of `M`.
  have hNconst_rank : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv).obj Nconst) r := by
    refine pot_rank_of_piece_pullbacks hM part hPiece Nconst r (fun l => ?_)
    let Ll := potPiecePullback hM part hPiece l
    have : Ll.Additive := (pot_piece_pullback_exactData hM part hPiece l).1
    have hgl : IsRepresentableWith (HoldsViaSome @Etale) ((part.piece l).inclusionOver M).left :=
      pot_piece_etale_of_isOpenImmersion _ (part.isOpen l)
    have hcounit : IsIso ((potPieceAdjunction hM part hPiece l).counit.app (Yconst l)) := by
      simpa only [potPieceAdjunction] using
        pot_piece_counit_isIso_general hM.1 (hPiece l).1 ((part.piece l).inclusionOver M).left hgl
          (fun U0 T0 => pot_piece_sectionPairId_cartesian hM.1 (part.piece l) (hPiece l).1 hgl U0 T0) _
    have hCross : ∀ j : Fin k, j ≠ l →
        IsZero (Ll.obj ((potPieceDirectImage hM part hPiece j).obj (Yconst j))) := by
      intro j hjl
      simpa only [Ll, potPiecePullback, potPieceDirectImage] using
        pot_piece_cross_zero hM.1 part (fun t => (hPiece t).1) j l hjl _
    let Fconst : Fin k → DifferentialStackModules M.X := fun j =>
      (potPieceDirectImage hM part hPiece j).obj (Yconst j)
    let ePick : (Ll.obj ∘ Fconst) l ≅ ⨁ (Ll.obj ∘ Fconst) :=
      { hom := biproduct.ι (Ll.obj ∘ Fconst) l
        inv := biproduct.π (Ll.obj ∘ Fconst) l
        hom_inv_id := biproduct.ι_π_self (Ll.obj ∘ Fconst) l
        inv_hom_id := by
          apply biproduct.hom_ext'
          intro j
          by_cases hjl : j = l
          · subst hjl; rw [biproduct.ι_π_self_assoc, Category.comp_id]
          · exact (hCross j hjl).eq_of_src _ _ }
    let eIso : Ll.obj Nconst ≅ Yconst l :=
      Ll.mapBiproduct Fconst ≪≫ ePick.symm ≪≫
        asIso ((potPieceAdjunction hM part hPiece l).counit.app (Yconst l))
    have hYrank : EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece l).toStackOver M).X).inv).obj (Yconst l)) r := by
      dsimp only [Yconst]
      split_ifs with hl
      · subst hl; exact hr
      · exact pot_rank_free_biprod ((part.piece l).toStackOver M).X (hPiece l).1 r
    exact etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison ((part.piece l).toStackOver M).X).inv).mapIso eIso.symm)
      hYrank
  -- Therefore the stalk of `φ^* Nconst` at `q` is free of rank `r`.
  obtain ⟨eFree⟩ := stalk_modulePullback_free_of_etaleModuleHasRank S φ q Nconst r hNconst_rank
  -- On the other hand, for every `l ≠ i`, the stalk of `φ^* (R_l Y)` at `q` is zero.
  obtain ⟨f, hInv, -, -, ⟨ePB⟩⟩ :=
    modulePullback_iso_stacksPullback (structureSheafCommRing M.X.toSchPseudofunctor) S φ
  let pM := Stacks.Sheaves.StalkPullback.targetSitePoint.{1, 1, 1, 1, 1} f q
  obtain ⟨z₀⟩ := hV₀_seen f hInv
  have hZero_other : ∀ (l : Fin k), l ≠ i →
      ∀ Y : DifferentialStackModules ((part.piece l).toStackOver M).X,
        IsZero ((Stacks.sheafModuleFiberOfCommRing q S).obj
          ((Sheaf.modulePullback _ S φ).obj ((potPieceDirectImage hM part hPiece l).obj Y))) := by
    intro l hli Y
    have hZero_pM : IsZero ((Stacks.sheafModuleFiberOfCommRing pM
        (structureSheafCommRing M.X.toSchPseudofunctor)).obj
        ((potPieceDirectImage hM part hPiece l).obj Y)) :=
      isZero_sheafModuleFiber_of_subsingleton_over _ pM _ z₀ (fun W g => hV₀_piece W g l hli Y)
    let hstalk := Stacks.Sheaves.StalkPullback.pointStalkFunctorIso.{1, 1, 1, 1, 1} f q
    let eSt := (Stacks.sheafModuleFiberOfCommRing q S).mapIso
        (ePB.app ((potPieceDirectImage hM part hPiece l).obj Y)) ≪≫
      hstalk.app ((potPieceDirectImage hM part hPiece l).obj Y)
    exact ((ModuleCat.extendScalars
      (Stacks.Sheaves.StalkPullback.pointStalkRingMap.{1, 1, 1, 1, 1} f q)).map_isZero hZero_pM).of_iso eSt
  -- Compare `stalk_q (φ^* N)` and `stalk_q (φ^* Nconst)` via the `i`-th summand `R_i (L_i N)`.
  let G := Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor) S φ ⋙
    Stacks.sheafModuleFiberOfCommRing q S
  have : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor) S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have : G.Additive := inferInstance
  let FN : Fin k → DifferentialStackModules M.X := fun l =>
    (potPieceDirectImage hM part hPiece l).obj ((potPiecePullback hM part hPiece l).obj N)
  let FC : Fin k → DifferentialStackModules M.X := fun l =>
    (potPieceDirectImage hM part hPiece l).obj (Yconst l)
  let ePickN : (G.obj ∘ FN) i ≅ ⨁ (G.obj ∘ FN) :=
    { hom := biproduct.ι (G.obj ∘ FN) i
      inv := biproduct.π (G.obj ∘ FN) i
      hom_inv_id := biproduct.ι_π_self (G.obj ∘ FN) i
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro l
        by_cases hli : l = i
        · subst hli; rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · exact (hZero_other l hli _).eq_of_src _ _ }
  let ePickC : (G.obj ∘ FC) i ≅ ⨁ (G.obj ∘ FC) :=
    { hom := biproduct.ι (G.obj ∘ FC) i
      inv := biproduct.π (G.obj ∘ FC) i
      hom_inv_id := biproduct.ι_π_self (G.obj ∘ FC) i
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro l
        by_cases hli : l = i
        · subst hli; rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · exact (hZero_other l hli _).eq_of_src _ _ }
  have hYi : Yconst i = (potPiecePullback hM part hPiece i).obj N := by simp [Yconst]
  let eCompare : G.obj N ≅ G.obj Nconst :=
    G.mapIso eN ≪≫ G.mapBiproduct FN ≪≫ ePickN.symm ≪≫
      eqToIso (congrArg (fun Z => G.obj ((potPieceDirectImage hM part hPiece i).obj Z)) hYi.symm) ≪≫
      ePickC ≪≫ (G.mapBiproduct FC).symm
  exact ⟨eCompare ≪≫ eFree⟩

/-- A point of an étale chart over a piece `l` that also maps into the étale atlas of a distinct
piece `i` contradicts disjointness of the clopen partition. -/
theorem chartPoint_false_of_piece_chart
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) {Wi : Scheme.{0}}
    (ai : StackInGroupoids.Hom (schemeStack Wi) ((part.piece i).toStackOver M).X)
    (haiE : IsRepresentableWith (HoldsViaSome @Etale) ai)
    (W : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor)
    (gW : W ⟶ { V := AlgSpace.ofScheme.obj Wi
                v := ai.vcomp ((part.piece i).inclusionOver M).left
                isEtale := compositionRepresentableEtale ai ((part.piece i).inclusionOver M).left
                  haiE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) })
    (l : Fin k) (hli : l ≠ i)
    (W' : AlgebraicSpaceEtaleObject ((part.piece l).toStackOver M).X.toSchPseudofunctor)
    (pW' : ((inducedEtaleGeometricMorphism
        ((part.piece l).inclusionOver M).left hM.1 (hPiece l).1).L.obj
        ((presheafToSheaf (etaleTopology M.X.toSchPseudofunctor) (Type 1)).obj
          (yoneda.obj W))).obj.obj (op W'))
    (pW : Points W'.V.obj) : False := by
  classical
  let j_i := ((part.piece i).inclusionOver M).left
  let gl := ((part.piece l).inclusionOver M).left
  let V₀ : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj Wi
      v := ai.vcomp j_i
      isEtale := compositionRepresentableEtale ai j_i haiE
        (pot_piece_etale_of_isOpenImmersion j_i (part.isOpen i)) }
  obtain ⟨ιl, _, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale gl hM.1 (hPiece l).1
  obtain ⟨rep, _⟩ := Points.exists_rep pW
  let Sf := rep.S
  let hSf := rep.isSpecOfField
  let u0 : (ofAlgSpace W'.V).toSchPseudofunctor.obj ⟨op Sf⟩ := ULift.up (Discrete.mk rep.x)
  let xlY := (W'.v.app ⟨op Sf⟩).toFunctor.obj u0
  let xlX := (gl.app ⟨op Sf⟩).toFunctor.obj xlY
  let sp : (sectionPairPresheaf gl W hM.1 (hPiece l).1).obj (op W') :=
    (ιl.hom.app W).hom.app (op W') pW'
  let u1 : (ofAlgSpace W.V).toSchPseudofunctor.obj ⟨op Sf⟩ :=
    ULift.up (Discrete.mk (sp.1.hom.app (op Sf) rep.x))
  let xWX := (W.v.app ⟨op Sf⟩).toFunctor.obj u1
  let esrc := ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom sp.1.hom) W.v).app ⟨op Sf⟩).toFunctor
  let etgt := ((Pseudofunctor.StrongTrans.vcomp W'.v gl).app ⟨op Sf⟩).toFunctor
  let efield : esrc.obj u0 ≅ etgt.obj u0 :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op Sf⟩)).app u0
  let u2 : (ofAlgSpace V₀.V).toSchPseudofunctor.obj ⟨op Sf⟩ :=
    ULift.up (Discrete.mk (gW.φ.hom.app (op Sf) (sp.1.hom.app (op Sf) rep.x)))
  let xiY := (ai.app ⟨op Sf⟩).toFunctor.obj u2
  let xiX := (j_i.app ⟨op Sf⟩).toFunctor.obj xiY
  let eV0 : xWX ≅ xiX :=
    gW.α (op Sf) (sp.1.hom.app (op Sf) rep.x)
  have hmem_l : (Quot.mk _ ⟨Sf, hSf, xlX⟩ : StackPoints M.X) ∈
      Set.range (Classical.choose (points_map_continuous gl)) :=
    ⟨Quot.mk _ ⟨Sf, hSf, xlY⟩, pointsMap_mk gl Sf hSf xlY⟩
  have hmem_i : (Quot.mk _ ⟨Sf, hSf, xiX⟩ : StackPoints M.X) ∈
      Set.range (Classical.choose (points_map_continuous j_i)) :=
    ⟨Quot.mk _ ⟨Sf, hSf, xiY⟩, pointsMap_mk j_i Sf hSf xiY⟩
  have hpt_eq : (Quot.mk _ ⟨Sf, hSf, xlX⟩ : StackPoints M.X) =
      (Quot.mk _ ⟨Sf, hSf, xiX⟩ : StackPoints M.X) := by
    have hsrc : esrc.obj u0 = xWX := rfl
    have hetgt : etgt.obj u0 = xlX := rfl
    let hiso : xlX ≅ xiX :=
      (eqToIso hetgt.symm).trans (efield.symm.trans ((eqToIso hsrc).trans eV0))
    refine StackPoints.mk_eq_of_pullback_iso (X := M.X) (S := Sf) (T := Sf) (L := Sf)
      (x := xlX) (y := xiX) hSf hSf hSf (𝟙 Sf) (𝟙 Sf) ?_
    have e1 := (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapId ⟨op Sf⟩)).app xlX
    have e2 := (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapId ⟨op Sf⟩)).app xiX
    exact e1.trans (hiso.trans e2.symm)
  exact Set.disjoint_left.mp (part.disjoint hli) hmem_l (hpt_eq ▸ hmem_i)

/-- Two sections of a sheaf of types over an étale chart with no points are equal. -/
theorem eq_of_subsingleton_sections_of_isEmpty_points
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (F : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type 1))
    (W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hW : IsEmpty (Points W'.V.obj)) (x y : F.obj.obj (op W')) : x = y :=
  @Subsingleton.elim _ (pot_piece_subsingleton_sheaf_sections_of_isEmpty_points hY F W' hW) x y

/-- Two evaluations of direct image sections at a point of a chart with no points are equal. -/
theorem evaluateDirectImageSection_eq_of_isEmpty_points
    {X Y : StackInGroupoids.{0}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (N : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((inducedEtaleGeometricMorphism g hX hY).L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj V))).obj.obj (op W'))
    (hW : IsEmpty (Points W'.V.obj))
    (x y : ((Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op V)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor)
            (forget AddCommGrpCat.{1})).obj N)
        (inducedEtaleGeometricMorphism g hX hY) p x =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor)
            (forget AddCommGrpCat.{1})).obj N)
        (inducedEtaleGeometricMorphism g hX hY) p y :=
  eq_of_subsingleton_sections_of_isEmpty_points hY _ W' hW _ _

/-- Sections of a module direct image are subsingleton if all their evaluations agree. -/
theorem subsingleton_moduleDirectImage_sections_of_evaluate_eq
    {X Y : StackInGroupoids.{0}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (N : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (h : ∀ (W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (p : ((inducedEtaleGeometricMorphism g hX hY).L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type 1)).obj
          (yoneda.obj V))).obj.obj (op W'))
      (x y : ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op V)),
      evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor)
              (forget AddCommGrpCat.{1})).obj N)
          (inducedEtaleGeometricMorphism g hX hY) p x =
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor)
              (forget AddCommGrpCat.{1})).obj N)
          (inducedEtaleGeometricMorphism g hX hY) p y) :
    Subsingleton (((Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op V)) := by
  constructor
  intro x y
  exact HodgeAtoms.Stack.pot_piece_directImage_section_ext g hX hY N x y
    (fun W' p => h W' p x y)

/-- Evaluations of sections of the direct image along a piece inclusion agree at every chart
over that piece, when the chart maps into the atlas of a distinct piece. -/
theorem potPieceDirectImage_evaluate_eq_of_piece_chart
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) {Wi : Scheme.{0}}
    (ai : StackInGroupoids.Hom (schemeStack Wi) ((part.piece i).toStackOver M).X)
    (haiE : IsRepresentableWith (HoldsViaSome @Etale) ai)
    (W : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor)
    (gW : W ⟶ { V := AlgSpace.ofScheme.obj Wi
                v := ai.vcomp ((part.piece i).inclusionOver M).left
                isEtale := compositionRepresentableEtale ai ((part.piece i).inclusionOver M).left
                  haiE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) })
    (l : Fin k) (hli : l ≠ i)
    (Z0 : DifferentialStackModules ((part.piece l).toStackOver M).X)
    (W' : AlgebraicSpaceEtaleObject ((part.piece l).toStackOver M).X.toSchPseudofunctor)
    (p' : ((inducedEtaleGeometricMorphism
        ((part.piece l).inclusionOver M).left hM.1 (hPiece l).1).L.obj
        ((presheafToSheaf (etaleTopology M.X.toSchPseudofunctor) (Type 1)).obj
          (yoneda.obj W))).obj.obj (op W'))
    (x y : ((Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism
        ((part.piece l).inclusionOver M).left hM.1 (hPiece l).1)).obj Z0).val.obj (op W)) :
    evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (ringCatSheaf
            (structureSheafCommRing ((part.piece l).toStackOver M).X.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology ((part.piece l).toStackOver M).X.toSchPseudofunctor)
            (forget AddCommGrpCat.{1})).obj Z0)
        (inducedEtaleGeometricMorphism
          ((part.piece l).inclusionOver M).left hM.1 (hPiece l).1) p' x =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (ringCatSheaf
            (structureSheafCommRing ((part.piece l).toStackOver M).X.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology ((part.piece l).toStackOver M).X.toSchPseudofunctor)
            (forget AddCommGrpCat.{1})).obj Z0)
        (inducedEtaleGeometricMorphism
          ((part.piece l).inclusionOver M).left hM.1 (hPiece l).1) p' y := by
  by_cases hne : Nonempty (Points W'.V.obj)
  · obtain ⟨pW⟩ := hne
    exact False.elim (chartPoint_false_of_piece_chart (S₀ := S₀) (M := M) (k := k) (Wi := Wi)
      hM part hPiece i ai haiE W gW l hli W' p' pW)
  · have hempty : IsEmpty (Points W'.V.obj) := ⟨fun x => hne ⟨x⟩⟩
    exact evaluateDirectImageSection_eq_of_isEmpty_points
      (((part.piece l).inclusionOver M).left) hM.1 (hPiece l).1 Z0 W' p' hempty x y

/-- Sections of `potPieceDirectImage l Z0` over any étale chart mapping into an étale atlas of a
distinct piece `i ≠ l` of a clopen partition are subsingleton. -/
theorem subsingleton_potPieceDirectImage_over_piece_chart
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) {Wi : Scheme.{0}}
    (ai : StackInGroupoids.Hom (schemeStack Wi) ((part.piece i).toStackOver M).X)
    (haiE : IsRepresentableWith (HoldsViaSome @Etale) ai)
    (W : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor)
    (gW : W ⟶ { V := AlgSpace.ofScheme.obj Wi
                v := ai.vcomp ((part.piece i).inclusionOver M).left
                isEtale := compositionRepresentableEtale ai ((part.piece i).inclusionOver M).left
                  haiE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) })
    (l : Fin k) (hli : l ≠ i)
    (Z0 : DifferentialStackModules ((part.piece l).toStackOver M).X) :
    Subsingleton (((potPieceDirectImage hM part hPiece l).obj Z0).val.obj (op W)) :=
  subsingleton_moduleDirectImage_sections_of_evaluate_eq
    (((part.piece l).inclusionOver M).left) hM.1 (hPiece l).1 Z0
    (fun W' p' x y => potPieceDirectImage_evaluate_eq_of_piece_chart
      hM part hPiece i ai haiE W gW l hli Z0 W' p' x y)

end HodgeAtoms
