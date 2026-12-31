module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pulled_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pullback_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.pasted_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.identity_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_pull_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_tensor
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option cleanup.letToHave false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

universe u

/-- The identity instance of universal base change determines the actual
arrow, with no change of the chosen identification of its source. -/
theorem bigJFixed_identity_baseChange
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p₀ : StackInGroupoids.Hom U C)
    (e₀ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p₀.vcomp q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (P : RelativeDmCotangentPresentation p) (P₀ : RelativeDmCotangentPresentation p₀)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) (d : A ⟶ P₀.cotangentObject hU hC)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶
      P₀.cotangentObject hU hC)
    (φ : (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) ⟶ P.cotangentObject hM hB)
    (hφ : UniversalCotangentMorphismBaseChange π hU hM p q p₀ e₀ hB hC P P₀ system hc A d c φ)
    [IsIso c] :
    let K := P.cotangentObject hM hB
    let D := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
    let t := D.trace ≫ (etaleDerivedTensorUnitIso M).inv
    ∀ [_hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) E[π,hM,hU]).1 H K)],
      φ = universalCotangentMorphismComposite π hU hM A H (P₀.cotangentObject hU hC) K d c t := by
  intro K D H t hp
  obtain ⟨sq,hcell,hcomp⟩ := bigJFixed_identity_pull_square π hU hM
  let m := Pseudofunctor.StrongTrans.id M.toSchPseudofunctor
  let u := Pseudofunctor.StrongTrans.id U.toSchPseudofunctor
  let G := dmStackDerivedPullback m hM hM
  let J := dmStackDerivedPullback u hU hU
  let R := unboundedTotalDirectImage E[π,hM,hU]
  let L := P₀.cotangentObject hU hC
  let θ := (dmDerivedPullbackCompIso m π hM hM hU).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM hU (cartesianSquareCell sq)).symm ≪≫
    dmDerivedPullbackCompIso π u hM hU hU
  let c' := θ.hom.app K ≫ J.map c
  let a := dmDerivedPullbackIdentityIso U hU
  let b := dmDerivedPullbackIdentityIso M hM
  let _ : J.Braided := pullback_symmetric_monoidal _ _ E[u,hU,hU]
  have hf := (universalCotangentMorphismBaseChange_iff π hU hM p q p₀ e₀ hB hC P P₀
    system hc A d c φ).mp hφ m u π sq hM hU
  obtain ⟨hc', hbc, hproj, _, _, heq, _⟩ := hf
  have hbc' : IsIso c' := hbc
  have hp' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) E[π,hM,hU]).1 H (G.obj K)) := hproj
  have hd : J.map d = a.hom.app A ≫ d ≫ a.inv.app L := by
    erw [← Category.assoc, ← a.hom.naturality d, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have hn := universalCotangentMorphismComposite_naturality π hU hM A (J.obj A) H H L (J.obj L)
    K (G.obj K) (a.symm.app A) (Iso.refl _) (a.symm.app L) (b.symm.app K) d (J.map d) c c'
    t t hd (hcomp c) (by erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp])
  let v := nodalCartesianDerivedComparison sq hU hM hU hM (A ⊗ H)
  have hb := nodalCartesianDerivedComparison_identity π hU hM sq hcell (A ⊗ H)
  have he : G.map φ = v ≫ R.map (Functor.OplaxMonoidal.δ J A H ≫
      J.obj A ◁ shiftedLinePullback E[u,hU,hU] D.line D.line
        (system.lineBaseChange sq hU hM hU hM hc hc).hom) ≫
      universalCotangentMorphismComposite π hU hM (J.obj A) H (J.obj L) (G.obj K) (J.map d) c' t := heq
  erw [system.lineIdentity π hU hM hc sq hcell, shiftedLinePullback_id,
    bigJFixed_identity_tensor U hU A H, R.map_comp, Category.assoc, ← Category.assoc v, hb, hn] at he
  apply (cancel_epi (b.hom.app (R.obj (A ⊗ H)))).mp
  apply (cancel_mono (b.inv.app K)).mp
  erw [Category.assoc, Category.assoc, ← he]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.inv.app K) (b.hom.naturality φ).symm).trans (by
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]))
end HodgeAtoms.Stack
