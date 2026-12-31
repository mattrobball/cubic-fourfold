module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.RingTheory.IsTensorProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorFree
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
import StacksFrontier.AlgebraicGeometry.AffineDerivedBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Basic
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
variable {X : StackInGroupoids.{0}}

set_option backward.isDefEq.respectTransparency false in
theorem affineFrameEvaluation (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (M N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) :
    Function.Bijective (fun f : M.over U ⟶ N.over U => f.val.app (op (Over.mk (𝟙 U)))) := by
  let γ := structureSheafComparison X
  let M' := (SheafOfModules.restrictScalars γ.inv).obj M
  have hM' : M'.IsQuasicoherent := by
    have h1 : ((SheafOfModules.restrictScalars γ.hom).obj M').IsQuasicoherent := by
      obtain ⟨⟨q⟩⟩ := hM
      exact (q.ofIsIso ((sheafRestrictEquiv γ).counitIso.app M).inv).isQuasicoherent
    exact (quasicoherent_restrict_of_isIso X hX (M := M')).2 h1
  let O := (structureSheaf X.toSchPseudofunctor).over U
  let E := sheafRestrictEquiv (((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{1} U).mapIso γ.symm)
  let T := op (Over.mk (𝟙 U))
  have hu := affineSlice_associatedSheaf_unit_isIso X hX U hU
  have hp := affineSlice_qcoh_presentation X hX U hU (M'.over U)
    (sliceRestriction_isQuasicoherent M' hM' U)
  have hc := associatedSheafAdjunction_counit_app_isIso_of_presentation O Over.mkIdTerminal hp
  have hb := Stacks.CategoryTheory.Adjunction.bijective_map_of_isIso_counit_app
    (associatedSheafAdjunction O Over.mkIdTerminal) (M'.over U) (E.functor.obj (N.over U))
  constructor
  · intro f g h
    apply E.functor.map_injective
    apply hb.1
    exact congrArg ((ModuleCat.restrictScalars (γ.inv.hom.app (op U)).hom).map) h
  · intro f
    obtain ⟨g, hg⟩ := hb.2 ((ModuleCat.restrictScalars (γ.inv.hom.app (op U)).hom).map f)
    refine ⟨E.functor.preimage (X := M.over U) (Y := N.over U) g, ?_⟩
    apply (ModuleCat.restrictScalars (γ.inv.hom.app (op U)).hom).map_injective
    exact (congrArg (fun t => t.val.app T) (E.functor.map_preimage (X := M.over U) (Y := N.over U) g)).trans hg

set_option backward.isDefEq.respectTransparency false in
theorem affineFrameSplitting (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M) :
    let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    ∃ (n : ℕ) (ι : Fin n → (SheafOfModules.unit (R.over U) ⟶ M.over U))
      (π : Fin n → (M.over U ⟶ SheafOfModules.unit (R.over U))),
      ∑ i, π i ≫ ι i = 𝟙 _ := by
  intro R
  let T := op (Over.mk (𝟙 U))
  let A := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U)
  let L := SheafOfModules.unit R
  have : M.IsLocallyFree := hM.1
  have hm : M.IsQuasicoherent := inferInstance
  obtain ⟨hf, hp⟩ := etaleAffineSectionsFiniteProjectiveCommRing hX M hM U hU
  obtain ⟨n, v, φ, hφ⟩ := Stacks.SheafOfModules.exists_finite_dualBasis (R := A) (P := M.val.obj (op U))
  let u := Stacks.SheafOfModules.unitHomEquivOfIsTerminal Over.mkIdTerminal (M.over U)
  let ι := fun i => u.symm (v i)
  choose π hπ using fun i => (affineFrameEvaluation hX U hU M L hm).2 (ModuleCat.ofHom (φ i))
  refine ⟨n, ι, π, (affineFrameEvaluation hX U hU M M hm).1 ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let e : (M.over U ⟶ M.over U) →+ M.val.obj (op U) :=
    AddMonoidHom.mk' (fun f => (f.val.app T).hom x) (fun _ _ => rfl)
  change e (∑ i, π i ≫ ι i) = x
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hφ x)
  have hπ' : (π i).val.app T x = (φ i) x :=
    congrArg (fun g => g x) (hπ i)
  have hi : (ι i).val.app T (1 : A) = v i := u.apply_symm_apply (v i)
  change (ι i).val.app T ((π i).val.app T x) = _
  refine (congrArg (fun a : A => (ι i).val.app T a) hπ').trans ?_
  refine Eq.trans ?_ (congrArg ((φ i x) • ·) hi)
  exact (congrArg (fun a : A => (ι i).val.app T a) (mul_one (φ i x)).symm).trans
    (((ι i).val.app T).hom.map_smul (φ i x) (1 : A))

end HodgeAtoms.Stack
