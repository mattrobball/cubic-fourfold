module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped CartesianMonoidalCategory MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

/-- The degree-one ordinary Chern operation of a rank-one module whose carrier is isomorphic
to the tensor product of two rank-one modules is the sum of the two degree-one operations. -/
theorem ordinaryChern_one_add_tensor (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsSeparatedDMFiniteType Y)
    (F G H : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (G.pullback x).rank t = 1)
    (hH : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (H.pullback x).rank t = 1)
    (e : Nonempty ((stackFiniteLocallyFree_tensor F G).carrier ≅ H.carrier))
    (m : ℤ) (z : rationalChowGroup Y.X m) :
    (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY H 1 m z =
      (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY F 1 m z +
        (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY G 1 m z := by
  have hspec := Classical.choose_spec (equivariantChernOperations_compatible (K := K))
  have hCspec := hspec.1
  have hiso := hspec.2.2.2.2
  have hY' : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y := hY
  have htensorRank : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_tensor F G).pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_tensor_rank_one F G 1 hF hG x t
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale F) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY'.1 F 1 hF)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale G) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY'.1 G 1 hG)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F G)) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hY'.1 (stackFiniteLocallyFree_tensor F G) 1
        htensorRank)
  obtain ⟨eTG⟩ := stackFiniteLocallyFree_toEtale_tensor hY'.1 F G
  have hrankF : (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY F 1 m z =
      firstChernChowOperation Y hY' (stackFiniteLocallyFree_toEtale F) m z := by
    rw [hCspec Y hY F 1 m 1 hF]
    exact (chernOperationsDMStacks_rank_one Y hY F hF
      (stackFiniteLocallyFree_toEtale F) (Iso.refl _) m z).1
  have hrankG : (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY G 1 m z =
      firstChernChowOperation Y hY' (stackFiniteLocallyFree_toEtale G) m z := by
    rw [hCspec Y hY G 1 m 1 hG]
    exact (chernOperationsDMStacks_rank_one Y hY G hG
      (stackFiniteLocallyFree_toEtale G) (Iso.refl _) m z).1
  have hrankT : (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY
        (stackFiniteLocallyFree_tensor F G) 1 m z =
      firstChernChowOperation Y hY' (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor F G)) m z := by
    rw [hCspec Y hY (stackFiniteLocallyFree_tensor F G) 1 m 1 htensorRank]
    exact (chernOperationsDMStacks_rank_one Y hY (stackFiniteLocallyFree_tensor F G) htensorRank
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor F G)) (Iso.refl _) m z).1
  have hIH : (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY H 1 m z =
      (Classical.choose (equivariantChernOperations_compatible (K := K))) Y hY
        (stackFiniteLocallyFree_tensor F G) 1 m z :=
    LinearMap.congr_fun (hiso Y hY H (stackFiniteLocallyFree_tensor F G) 1 m (e.map Iso.symm)) z
  let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  have : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj (stackFiniteLocallyFree_toEtale F)) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom
      (stackFiniteLocallyFree_toEtale F) (hM := inferInstance)
  have : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj (stackFiniteLocallyFree_toEtale G)) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom
      (stackFiniteLocallyFree_toEtale G) (hM := inferInstance)
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing Y.X.toSchPseudofunctor)
        (toCommY.obj (stackFiniteLocallyFree_toEtale F))
        (toCommY.obj (stackFiniteLocallyFree_toEtale G)))) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing Y.X.toSchPseudofunctor)
        (M := toCommY.obj (stackFiniteLocallyFree_toEtale F))
        (N := toCommY.obj (stackFiniteLocallyFree_toEtale G)))
  rw [hIH, hrankT, hrankF, hrankG,
    firstChernChowOperation_iso Y hY' _ _ eTG m]
  have hadd := firstChernChowOperation_tensor_additivity Y hY'
    (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale G) m
  rw [LinearMap.congr_fun hadd z, LinearMap.add_apply]

end HodgeAtoms.Stack
