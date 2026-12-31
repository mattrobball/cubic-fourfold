module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.local_rank_diff
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.cech_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.cech_target_point

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A geometric point of a Deligne–Mumford stack lifts to an étale chart of the stack. -/
theorem exists_etale_chart_lift_of_geometricPoint {X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) {K : Type} [Field K] [IsAlgClosed K]
    (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    ∃ (W : Scheme.{0}) (a : StackInGroupoids.Hom (schemeStack W) X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) a) (w : Spec (CommRingCat.of K) ⟶ W),
      Nonempty ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ W)) from ⟨⟨w⟩⟩) ≅ x) := by
  obtain ⟨W, a, haE, haS⟩ := hX.exists_etale_atlas
  have haSm : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨haE.1, haE.2.1, fun T t => ?_⟩
    obtain ⟨R, π, h⟩ := haE.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := h
    exact ⟨R, π, inferInstance⟩
  obtain ⟨w, hw⟩ := SmoothAtlas.lift_geometricPoint
    { U := W, map := a, isSmooth := haSm, isSurjective := haS } K x
  exact ⟨W, a, haE, w, hw⟩

/-- If a point `q` of the Čech site of a smooth atlas of `M` has an element over an object lifting
to an étale chart of the piece `i`, then every module of constant rank `r` on piece `i` has a free
stalk of rank `r` at `q` after pullback to the Čech nerve. -/
theorem stalk_modulePullback_free_of_piece_lift
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (s : SmoothAtlas M.X.toSchPseudofunctor)
    {W : Scheme.{0}} (a : StackInGroupoids.Hom (schemeStack W) ((part.piece i).toStackOver M).X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (q : (SimplicialSpaceEtaleSite.topology
      (representedSmoothCech M.X hM.1.isAlgebraicStack s)).Point.{1})
    (hlift : ∃ U : SimplicialSpaceEtaleSite (representedSmoothCech M.X hM.1.isAlgebraicStack s),
      Nonempty (q.fiber.obj U) ∧
      Nonempty (relativeCechEtaleLift hM.1.isAlgebraicStack (𝟙 M.X.toSchPseudofunctor)
        (stackIdentity_isRepresentable M.X) s U
        { V := AlgSpace.ofScheme.obj W
          v := a.vcomp ((part.piece i).inclusionOver M).left
          isEtale := compositionRepresentableEtale a ((part.piece i).inclusionOver M).left
            haE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) }))
    (N : DifferentialStackModules M.X) (r : ℕ)
    (hr : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
        ((potPiecePullback hM part hPiece i).obj N)) r) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech M.X hM.1.isAlgebraicStack s))).obj
        ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech M.X hM.1.isAlgebraicStack s)) (relativeCotangentAugmentation hM.1.isAlgebraicStack
          (𝟙 M.X.toSchPseudofunctor) (stackIdentity_isRepresentable M.X) s hM.1)).obj N) ≅
      ModuleCat.of _ (ULift.{1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
          (representedSmoothCech M.X hM.1.isAlgebraicStack s)).obj)) := by
  refine stalk_modulePullback_free_of_piece_rank hM part hPiece i
    (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech M.X hM.1.isAlgebraicStack s))
    (relativeCotangentAugmentation hM.1.isAlgebraicStack
      (𝟙 M.X.toSchPseudofunctor) (stackIdentity_isRepresentable M.X) s hM.1) q
    { V := AlgSpace.ofScheme.obj W
      v := a.vcomp ((part.piece i).inclusionOver M).left
      isEtale := compositionRepresentableEtale a ((part.piece i).inclusionOver M).left
        haE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) } ?_ ?_ N r hr
  · intro V g l hl Z
    exact subsingleton_potPieceDirectImage_over_piece_chart hM part hPiece i a haE V g l hl Z
  · intro f hf
    exact nonempty_targetSitePoint_fiber_of_lift hM.1 s q _ hlift f hf

/-- A geometric point of a piece of a clopen partition of `M` gives, at every level of the Čech
nerve of a smooth atlas of `M`, a site point over a geometric point that lifts to an étale chart of
that piece. -/
theorem exists_cechSitePoint_lift_of_piece
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k)) (i : Fin k)
    (hi : IsDeligneMumford ((part.piece i).toStackOver M).X)
    {K : Type} [Field K] [IsAlgClosed K]
    (x : ((part.piece i).toStackOver M).X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
    (s : SmoothAtlas M.X.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶
        (representedSmoothCech M.X hM.1.isAlgebraicStack s).obj n)
      (q : (SimplicialSpaceEtaleSite.topology
        (representedSmoothCech M.X hM.1.isAlgebraicStack s)).Point.{1}),
      IsTotalSitePointOver q n ξ ∧
      (∀ Z : SimplicialSpaceEtaleSite (representedSmoothCech M.X hM.1.isAlgebraicStack s),
        Nonempty (q.fiber.obj Z) → Z.obj.right.unop.len ≤ n.unop.len) ∧
      ∃ (W : Scheme.{0})
        (a : StackInGroupoids.Hom (schemeStack W) ((part.piece i).toStackOver M).X)
        (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
        (U : SimplicialSpaceEtaleSite (representedSmoothCech M.X hM.1.isAlgebraicStack s)),
        Nonempty (q.fiber.obj U) ∧
        Nonempty (relativeCechEtaleLift hM.1.isAlgebraicStack (𝟙 M.X.toSchPseudofunctor)
          (stackIdentity_isRepresentable M.X) s U
          { V := AlgSpace.ofScheme.obj W
            v := a.vcomp ((part.piece i).inclusionOver M).left
            isEtale := compositionRepresentableEtale a ((part.piece i).inclusionOver M).left
              haE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i)) }) := by
  obtain ⟨W, a, haE, w, ⟨hw⟩⟩ := exists_etale_chart_lift_of_geometricPoint hi x
  obtain ⟨ξ, ⟨hξ⟩⟩ := exists_cechPoint_over hM.1.isAlgebraicStack s n
    ((((part.piece i).inclusionOver M).left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x)
  obtain ⟨q, hq, hlev⟩ := exists_isTotalSitePointOver _ n ξ
  refine ⟨ξ, q, hq, hlev, W, a, haE, ?_⟩
  exact exists_relativeCechEtaleLift_of_point hM.1.isAlgebraicStack s n
    (a.vcomp ((part.piece i).inclusionOver M).left)
    (compositionRepresentableEtale a ((part.piece i).inclusionOver M).left
      haE (pot_piece_etale_of_isOpenImmersion _ (part.isOpen i))) ξ w
    ⟨(((part.piece i).inclusionOver M).left.app
      ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso hw ≪≫ hξ.symm⟩ q hq

/-- A geometric point of a piece of a clopen partition gives, for every smooth atlas of the whole
stack, a site point of the Čech nerve over a geometric point, at which the pullback of a module of
rank `r` on that piece has free stalk of rank `r`. -/
theorem exists_cechSitePoint_of_piece
    {S₀ : Scheme.{0}} {M : StackOver S₀} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ j : Fin k, IsSeparatedDMFiniteType ((part.piece j).toStackOver M))
    (i : Fin k) (x : GeometricPoint ((part.piece i).toStackOver M).X)
    (s : SmoothAtlas M.X.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of x.K)) ⟶
        (representedSmoothCech M.X hM.1.isAlgebraicStack s).obj n)
      (q : (SimplicialSpaceEtaleSite.topology
        (representedSmoothCech M.X hM.1.isAlgebraicStack s)).Point.{1}),
      IsTotalSitePointOver q n ξ ∧
      (∀ Z : SimplicialSpaceEtaleSite (representedSmoothCech M.X hM.1.isAlgebraicStack s),
        Nonempty (q.fiber.obj Z) → Z.obj.right.unop.len ≤ n.unop.len) ∧
      ∀ (N : DifferentialStackModules M.X) (r : ℕ),
        EtaleModuleHasRank
          ((SheafOfModules.restrictScalars.{1}
            (structureSheafComparison ((part.piece i).toStackOver M).X).inv).obj
            ((potPiecePullback hM part hPiece i).obj N)) r →
        Nonempty ((Stacks.sheafModuleFiberOfCommRing q (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech M.X hM.1.isAlgebraicStack s))).obj
            ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.structureSheaf
            (representedSmoothCech M.X hM.1.isAlgebraicStack s)) (relativeCotangentAugmentation hM.1.isAlgebraicStack
              (𝟙 M.X.toSchPseudofunctor) (stackIdentity_isRepresentable M.X) s hM.1)).obj N) ≅
          ModuleCat.of _ (ULift.{1} (Fin r) →
            (q.presheafFiber (A := CommRingCat.{1})).obj (SimplicialSpaceEtaleSite.structureSheaf
              (representedSmoothCech M.X hM.1.isAlgebraicStack s)).obj)) := by
  obtain ⟨ξ, q, hq, hlev, W, a, haE, hlift⟩ := exists_cechSitePoint_lift_of_piece hM part i
    (hPiece i).1 ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      (show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ Spec (CommRingCat.of x.K))) from
        ⟨⟨𝟙 _⟩⟩)) s n
  exact ⟨ξ, q, hq, hlev, fun N r hr =>
    stalk_modulePullback_free_of_piece_lift hM part hPiece i s a haE q hlift N r hr⟩

end HodgeAtoms
