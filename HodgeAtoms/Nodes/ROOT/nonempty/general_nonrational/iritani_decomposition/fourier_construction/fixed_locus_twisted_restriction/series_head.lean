module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_dual
public import Mathlib.Data.Fin.Rev
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

open TauCeti.SheafOfModules
set_option quotPrecheck false in
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)


open scoped ZeroObject


/-- The rank of an attaching line depends only on its character, even
when the base stack and the chosen geometric point vary. -/
theorem bigJFixed_series_head {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x : GeometricPoint Q) (C B : StackFiniteLocallyFreeModule Q)
    (hc : ∀ y t, (C.pullback y).rank t = 1) (hb : ∀ y t, (B.pullback y).rank t = 1)
    (κ i : Fin 1 →₀ ℤ) :
    bigJFixed_point_rank hQ x (((singleFunctor Mod[Q] 0).obj
      (if i = κ then EtaleOf C ⊗ EtaleOf B else 0))⟦(1 : ℤ)⟧) =
      if i = κ then -1 else 0 := by
  by_cases h : i = κ
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have hf := (bigJFixed_smoothing_dual hQ C B hc hb κ κ).1
    simp only at hf
    obtain ⟨e⟩ := stackFiniteLocallyFree_toEtale_tensor hQ C B
    let J := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q).inv
    let f := TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Q.toSchPseudofunctor)
      (EtaleOf C) (EtaleOf B) ≪≫ (SheafOfModules.tensorUnderlyingIso (EtaleOf C) (EtaleOf B)).symm
    have hr := stackFiniteLocallyFree_toEtale_hasRank hQ _ 1
      (stackFiniteLocallyFree_tensor_rank_one C B 1 hc hb)
    exact bigJFixed_point_rank_bundle hQ x _ 1 hf (etaleModuleHasRank_of_iso (e ≪≫ J.mapIso f) hr)
  · rw [ite_eq_right h,ite_eq_right h]
    exact bigJFixed_point_rank_zero hQ x ((shiftFunctor D[Q] (1 : ℤ)).map_isZero
      ((singleFunctor Mod[Q] 0).map_isZero (isZero_zero _)))

end HodgeAtoms.Stack
