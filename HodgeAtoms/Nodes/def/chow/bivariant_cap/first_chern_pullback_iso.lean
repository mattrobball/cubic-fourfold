module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

/-- Pulling a Cartesian finite locally free module on the stack of a scheme back along the
stack map of a scheme morphism and evaluating at the identity point is the scheme pullback
of its evaluation at the identity point. -/
theorem schemeModule_pullback_iso {X1 X2 : Over S₀} (f : X2.left ⟶ X1.left)
    (B1 : StackFiniteLocallyFreeModule (schemeOverStack X1).X) :
    Nonempty (((stackFiniteLocallyFree_pullback (schemeStackMap f) B1).pullback
        ⟨X2.left, ⟨⟨𝟙 X2.left⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback f).obj ((B1.pullback ⟨X1.left, ⟨⟨𝟙 X1.left⟩⟩⟩).obj)) := by
  rw [stackFiniteLocallyFree_pullback_pullback (schemeStackMap f) B1 ⟨X2.left, ⟨⟨𝟙 X2.left⟩⟩⟩]
  let x' : (schemeStack X1.left).toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map (schemeStackMap f)).obj ⟨X2.left, ⟨⟨𝟙 X2.left⟩⟩⟩
  let x : (schemeStack X1.left).toSchPseudofunctor.CoGrothendieck := ⟨X1.left, ⟨⟨𝟙 X1.left⟩⟩⟩
  have hfib : pt (yoneda.obj X1.left) x'.fiber =
      pt (yoneda.obj X1.left)
        (((schemeStack X1.left).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber) := by
    change 𝟙 X2.left ≫ f = f ≫ 𝟙 X1.left
    simp
  let a : x' ⟶ x := ⟨f, homOfEq (yoneda.obj X1.left) hfib⟩
  obtain ⟨trans, -, -⟩ := stackFiniteLocallyFree_pullback_trans B1
  let e1 : (B1.pullback x').obj ≅ (Scheme.Modules.pullback f).obj (B1.pullback x).obj :=
    (Scheme.Modules.isFiniteLocallyFree X2.left).ι.mapIso (trans a).symm ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f (B1.pullback x))
  exact ⟨e1⟩


universe u

/-- The first Chern operation of a pulled-back Cartesian rank-one module agrees with the
first Chern operation of the pulled-back module sheaf. -/
theorem firstChernChowOperation_pullback_toEtale {K : Type u} [Field K]
    {Y Z : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (p : StackOver.Hom Y Z)
    (BT : StackFiniteLocallyFreeModule Z.X)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left BT))]
    (L : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L]
    (eBT : stackFiniteLocallyFree_toEtale BT ≅ L)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hY.1 hZ.1 L)]
    (m : ℤ) (w : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left BT)) m w =
      firstChernChowOperation Y hY (rationalSectionPullbackTarget p.left hY.1 hZ.1 L) m w := by
  have iso : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left BT) ≅
      rationalSectionPullbackTarget p.left hY.1 hZ.1 L :=
    (stackFiniteLocallyFree_toEtale_pullback_iso p.left hZ.1 hY.1 BT).some.symm ≪≫
      rationalSectionPullbackTarget_mapIso p.left hY.1 hZ.1 eBT
  exact LinearMap.congr_fun (firstChernChowOperation_iso Y hY
    (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left BT))
    (rationalSectionPullbackTarget p.left hY.1 hZ.1 L) iso m) w


/-- The first Chern operation of a pulled-back module sheaf depends only on the
isomorphism class of the module. -/
theorem firstChernChowOperation_pullbackTarget_congr {K : Type u} [Field K]
    {Y Z : StackOver (Spec (CommRingCat.of K))} (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (p : StackOver.Hom Y Z)
    (L1 L2 : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L1]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) L2]
    (e : L1 ≅ L2)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hY.1 hZ.1 L1)]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget p.left hY.1 hZ.1 L2)]
    (m : ℤ) (w : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY (rationalSectionPullbackTarget p.left hY.1 hZ.1 L1) m w =
      firstChernChowOperation Y hY (rationalSectionPullbackTarget p.left hY.1 hZ.1 L2) m w :=
  LinearMap.congr_fun (firstChernChowOperation_iso Y hY
    (rationalSectionPullbackTarget p.left hY.1 hZ.1 L1)
    (rationalSectionPullbackTarget p.left hY.1 hZ.1 L2)
    (rationalSectionPullbackTarget_mapIso p.left hY.1 hZ.1 e) m) w

end HodgeAtoms.Stack
