module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.split_modules
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))


/-- Outside the image lattice a zero derived summand has the empty two-term presentation. -/
theorem bigJFixed_cap_empty {Z Y : StackInGroupoids.{0}} (a : StackInGroupoids.Hom Z Y)
    (K : CochainComplex (DifferentialStackModules Z) ℤ) (h : IsZero (DerivedCategory.Q.obj K)) :
    let B := stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_zero Y)
    ∃ K' : CochainComplex (DifferentialStackModules Z) ℤ,
      Two[K', B, B] ∧ Nonempty (DerivedCategory.Q.obj K' ≅ DerivedCategory.Q.obj K) := by
  intro B
  have hz : IsZero B.carrier := by
    apply (IsZero.iff_id_eq_zero _).mpr
    exact stackFiniteLocallyFree_id_eq_zero_of_rank_zero B
      (stackFiniteLocallyFree_pullback_rank a _ 0 (fun x =>
        (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
          (stackFiniteLocallyFree_zero_pullback_obj_isZero x)))
  have hb : IsZero (EtaleOf B) := (SheafOfModules.restrictScalars
    (structureSheafComparison Z).hom).map_isZero
      (stackFiniteLocallyFree_toEtale_isZero_of_carrier_isZero hz)
  let C := CochainComplex (DifferentialStackModules Z) ℤ
  have hv (l : ℤ) : IsZero ((0 : CochainComplex (DifferentialStackModules Z) ℤ).X l) :=
    (HomologicalComplex.eval _ _ l).map_isZero (isZero_zero _)
  have hi (l : ℤ) : Nonempty (EtaleOf B ≅ ((0 : CochainComplex (DifferentialStackModules Z) ℤ).X l).dual) :=
    ⟨hb.iso (isZero_ihom_of_isZero (hv l) (SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))))⟩
  refine ⟨0, ⟨?_,?_,isFiniteLocallyFree_of_isZero.{1,1,1} (hv (-1)),isFiniteLocallyFree_of_isZero.{1,1,1} (hv 0),
    hi _,hi _⟩,⟨(DerivedCategory.Q.map_isZero (isZero_zero C)).iso h⟩⟩
  · infer_instance
  · infer_instance

end HodgeAtoms
