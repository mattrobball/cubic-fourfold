module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.orthogonal_pieces
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.abstract_biproduct
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts

local notation "OS(" X ")" =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Φ(" h ", " hX ", " hY ")" =>
  inducedEtaleRingedToposMorphism h hX hY

set_option backward.isDefEq.respectTransparency false in
/-- The direct image along a piece of a finite clopen partition is exact, and the units of the
pullback-direct image adjunction make every module the direct sum of the pieces of its restriction. -/
theorem pot_piece_direct_image_decomposition
    {S : Scheme.{u}} {X : StackOver S} {ι : Type} [Finite ι]
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (hReflect : JointlyReflectIsomorphisms (fun i : ι =>
      Sheaf.modulePullback (OS(X.X)) (OS(((partition.piece i).toStackOver X).X))
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)))) :
    ∃ (L : ∀ i : ι, SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))) ⥤
          SheafOfModules.{u + 1}
            (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
      (R : ∀ i : ι, SheafOfModules.{u + 1}
          (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))) ⥤
          SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))))
      (adj : ∀ i : ι, L i ⊣ R i),
      (∀ i : ι, L i = Sheaf.modulePullback (OS(X.X))
        (OS(((partition.piece i).toStackOver X).X))
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))) ∧
      (∀ i : ι, R i = Sheaf.moduleDirectImage
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))) ∧
      (∀ i : ι, HEq (adj i)
        (Sheaf.modulePullbackDirectImageAdjunction (OS(X.X))
          (OS(((partition.piece i).toStackOver X).X))
          (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)))) ∧
      (∀ i : ι, PreservesFiniteLimits (R i) ∧ PreservesFiniteColimits (R i)) ∧
      (∀ M : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))),
        IsIso (biproduct.lift (f := fun i : ι => (R i).obj ((L i).obj M))
          (fun i : ι => (adj i).unit.app M))) := by
  classical
  let L := fun i : ι => Sheaf.modulePullback (OS(X.X))
    (OS(((partition.piece i).toStackOver X).X))
    (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))
  let R := fun i : ι => Sheaf.moduleDirectImage
    (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))
  let adj : ∀ i : ι, L i ⊣ R i := fun i =>
    Sheaf.modulePullbackDirectImageAdjunction (OS(X.X))
      (OS(((partition.piece i).toStackOver X).X))
      (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))
  have hLeq : ∀ i : ι, L i = Sheaf.modulePullback (OS(X.X))
      (OS(((partition.piece i).toStackOver X).X))
      (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)) := by
    intro i; rfl
  have hReq : ∀ i : ι, R i = Sheaf.moduleDirectImage
      (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)) := by
    intro i; rfl
  have hAdjeq : ∀ i : ι, adj i = Sheaf.modulePullbackDirectImageAdjunction (OS(X.X))
      (OS(((partition.piece i).toStackOver X).X))
      (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)) := by
    intro i; rfl
  have hAdjHEq : ∀ i : ι, HEq (adj i)
      (Sheaf.modulePullbackDirectImageAdjunction (OS(X.X))
        (OS(((partition.piece i).toStackOver X).X))
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))) := by
    intro i; rw [hAdjeq i]
  have hL : JointlyReflectIsomorphisms L := hReflect
  have hpull : ∀ i : ι, (L i).Additive ∧
      PreservesFiniteLimits (L i) ∧ PreservesFiniteColimits (L i) := by
    intro i
    rw [hLeq i]
    exact pot_piece_pullback_exactData hX partition hPiece i
  haveI : ∀ i : ι, (L i).Additive := fun i => (hpull i).1
  haveI : ∀ i : ι, (R i).Additive := fun i => (adj i).right_adjoint_additive
  haveI : ∀ i : ι, PreservesFiniteLimits (L i) := fun i => (hpull i).2.1
  haveI : ∀ i : ι, PreservesFiniteColimits (L i) := fun i => (hpull i).2.2
  have hgi : ∀ i : ι,
      IsRepresentableWith (HoldsViaSome @Etale) ((partition.piece i).inclusionOver X).left :=
    fun i => pot_piece_etale_of_isOpenImmersion _ (partition.isOpen i)
  have hcounit : ∀ i : ι, ∀ N : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsIso ((adj i).counit.app N) := by
    intro i N
    rw [hAdjeq i]
    exact pot_piece_counit_isIso_general hX.1 (hPiece i).1
      ((partition.piece i).inclusionOver X).left (hgi i)
      (fun U T => pot_piece_sectionPairId_cartesian hX.1 (partition.piece i)
        (hPiece i).1 (hgi i) U T) N
  have horth : ∀ i k : ι, i ≠ k → ∀ Y : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsZero ((L k).obj ((R i).obj Y)) := by
    intro i k hik Y
    rw [hLeq k, hReq i]
    exact pot_piece_cross_zero hX.1 partition (fun i => (hPiece i).1) i k hik Y
  have hcounitNat : ∀ i : ι, IsIso (adj i).counit := by
    intro i
    rw [CategoryTheory.NatTrans.isIso_iff_isIso_app]
    intro N
    exact hcounit i N
  have hReflectL : ∀ {M N : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X)))}
      (f : M ⟶ N), (∀ i : ι, IsIso ((L i).map f)) → IsIso f := by
    intro M N f hf
    haveI : ∀ i : ι, IsIso ((L i).map f) := hf
    exact hL.isIso f
  refine ⟨L, R, adj, hLeq, hReq, hAdjHEq, ?_, ?_⟩
  · intro i
    exact HodgeAtoms.OrthogonalPieces.preservesFiniteLimits_and_colimits
      (L := L) (R := R) (adj := adj) hcounit horth hL i
  · intro M
    letI := Fintype.ofFinite ι
    exact HodgeAtoms.Stack.biproduct_unit_isIso
      (L := L) (R := R) (adj := adj) hcounitNat horth hReflectL M

end HodgeAtoms.Stack

