module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_between_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.geometric_fibres
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Descent of the base comparison along the second curve suffices for
compatibility of the two chosen obstruction theories. -/
theorem universal_lift_pot_of_inertia_descent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q q' : StackInGroupoids.Hom C B)
    (eq : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St C) (G := St B)) q q')
    (D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap
      ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (D' : StableMapRelativePOTData (U := twoFibreProductStack p' q') Y.structureMap
      ((n : ℤ) - 3) (stableMapDMRealization Y n β) p' q'
      (TauCeti.Stack.twoFiberProduct.fst p' q') (TauCeti.Stack.twoFiberProduct.snd p' q')
      (twoFibreProductComm p' q') (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p' q' h F))
    (desc : let π := TauCeti.Stack.twoFiberProduct.fst p' q'
      let M := (stableMapDMRealization Y n β).X
      ∀ δ : π ≫ (𝟙 (St M) ≫ p) ≅ π ≫ (p' ≫ 𝟙 (St B)),
        ∃ e : (𝟙 (St M) ≫ p : St M ⟶ St B) ≅ p' ≫ 𝟙 (St B),
          Bicategory.whiskerLeftIso π e = δ) :
    ∃ e : (𝟙 (St (stableMapDMRealization Y n β).X) ≫ p :
      St (stableMapDMRealization Y n β).X ⟶ St B) ≅ p' ≫ 𝟙 (St B),
      D.pot.IsBaseChangeCompatible D'.pot (𝟙 (St (stableMapDMRealization Y n β).X)) (𝟙 (St B)) e := by
  let M := (stableMapDMRealization Y n β).X
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β) := ⟨D.hM, D.hSep, D.hFT⟩
  obtain ⟨hu, du, hs⟩ := universal_lift_projection_geometry Y n β p' q' D'.h D'.F D'.valid.1 hM D'.hU D'.hc
  obtain ⟨θ, hθ, ⟨a⟩, ⟨b⟩, ⟨f⟩⟩ := universal_lift_equivalence_both_projections
    Y n β p' q' p q D.h D'.h D.F D'.F D'.valid.1 D.valid.1
  have hU := (StackInGroupoids.Hom.isFiberwiseEquiv_iff θ).mpr (fun T => hθ ⟨Opposite.op T⟩)
  have hr := StackInGroupoids.Hom.isFiberwiseEquiv_id M
  let eπ := a ≪≫ (Bicategory.rightUnitor (TauCeti.Stack.twoFiberProduct.fst p' q')).symm
  let eρ := b ≪≫ (Bicategory.rightUnitor (TauCeti.Stack.twoFiberProduct.snd p' q')).symm
  let eC := Bicategory.leftUnitor (a := St C) (b := St B) q ≪≫ eq ≪≫
    (Bicategory.rightUnitor (a := St C) (b := St B) q').symm
  obtain ⟨c, hpt⟩ := projection_discrepancy_app (twoFibreProductComm p q)
    (twoFibreProductComm p' q') eπ eρ eC desc
  obtain ⟨Q, ha, hk, hp, hw⟩ :=
    (isTwoCartesianWithCell_of_isFiberwiseEquiv (c := eπ) hU hr).exists_square
  let sq := TwoCartesianSquareAt.mk Q ha hk hp
  have hw' : cartesianSquareCell sq = eπ := by
    refine (cartesianSquareCell_eq_comm sq).trans ?_
    have h := sq.comm_heq
    erw [show sq.square = Q from TwoCartesianSquareAt.square_mk Q ha hk hp] at h
    exact eq_of_heq (h.trans hw)
  have hh : D.h = D'.h := by
    obtain ⟨hC, hEq⟩ := IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase Y n β p q D.h D.F D.valid.1
    obtain ⟨hC', hEq'⟩ := IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase Y n β p' q' D'.h D'.F D'.valid.1
    rw [hEq, Subsingleton.elim hC hC']
    exact hEq'.symm
  refine ⟨c, StableMapRelativePOTData.isBaseChangeCompatible_of_cartesian Y.over _ _
    _ _ (stableMapDMRealization Y n β).toBase _ _ _ _ _ _ _ _ _ _ D D' _ hr _ hU
    _ (StackInGroupoids.Hom.isFiberwiseEquiv_id B) _ (StackInGroupoids.Hom.isFiberwiseEquiv_id C)
    sq c eC eρ ?_ ?_ f hu (isSeparatedDMFiniteType_compactSpace hM) du
    (isSeparatedDMFiniteType_hasQcqsDiagonal hM) hs
    (hasPrestableGeometricFibres_of_affineNodalCharts _ D'.hc)⟩
  · rw [hw']
    exact hpt
  · exact ⟨Bicategory.leftUnitor (a := St C) (b := St (schemeStack (Spec (.of ℂ)))) D.h ≪≫ eqToIso hh⟩

end HodgeAtoms.Stack
