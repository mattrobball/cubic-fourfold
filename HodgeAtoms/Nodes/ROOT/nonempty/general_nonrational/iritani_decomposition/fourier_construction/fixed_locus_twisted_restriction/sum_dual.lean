module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.bundle_dual
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

/-- A finite sum of realizations of duals realizes the dual of the sum,
including the empty sum. -/
theorem bigJFixed_sum_dual {D : StackInGroupoids.{0}} {n : ℕ}
    (P : Fin n → DifferentialStackModules D) (B : Fin n → StackFiniteLocallyFreeModule D)
    (h : ∀ j, FLF[P j]) (e : ∀ j, Nonempty (EtaleOf (B j) ≅ (P j).dual)) :
    FLF[⨁ P] ∧ Nonempty (EtaleOf ((List.ofFn B).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero D)) ≅ (⨁ P).dual) := by
  induction n with
  | zero =>
    have hz := TauCeti.isZero_biproduct_of_isEmpty P
    rw [List.ofFn_zero, List.foldr_nil]
    exact ⟨isFiniteLocallyFree_of_isZero.{1,1,1} (R := ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor)) hz,
      ⟨IsZero.iso (bigJFixed_zero_etale D).2 (isZero_ihom_of_isZero hz _)⟩⟩
  | succ n ih =>
    let Q := fun j : Fin n => P j.succ
    let W := (List.ofFn fun j : Fin n => B j.succ).foldr stackFiniteLocallyFree_biprod
      (stackFiniteLocallyFree_zero D)
    obtain ⟨hq,⟨eq⟩⟩ := ih Q (fun j => B j.succ) (fun j => h j.succ) (fun j => e j.succ)
    let i := Stacks.CategoryTheory.Limits.biproductFinSuccIso n P
    rw [List.ofFn_succ, List.foldr_cons]
    constructor
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))).prop_of_iso i.symm
        (isFiniteLocallyFree_biprod (structureSheafCommRing D.toSchPseudofunctor) (h 0) hq)
    let R := SheafOfModules.restrictScalars (structureSheafComparison D).hom
    have := isIso_lift_toEtale_biprod (B 0) W
    obtain ⟨j,_⟩ := exists_dual_biprod_iso (A := P 0) (P := ⨁ Q)
      (R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst (B 0) W)))
      (R.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd (B 0) W)))
      (e 0).some eq
    exact ⟨j ≪≫
      SheafOfModules.dualIso (R := structureSheafCommRing D.toSchPseudofunctor) i.symm⟩

end HodgeAtoms
