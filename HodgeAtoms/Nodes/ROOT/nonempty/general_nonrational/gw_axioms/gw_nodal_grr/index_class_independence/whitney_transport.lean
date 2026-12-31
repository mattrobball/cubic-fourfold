module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.short_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

-- One form for these instances, the one that the public statement of `twoTermIndexComplex` uses.
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option quotPrecheck false in
/-- The small étale module of a Cartesian finite locally free module, over the ring-valued
structure sheaf used by direct images and pullbacks. -/
local notation "EtaleOf[" hX "]" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

/-- A short exact sequence of étale modules on `M` whose terms are the small étale modules of
Cartesian finite locally free modules transports, along a morphism `i : M' ⟶ M` of
Deligne–Mumford stacks, to a short exact sequence between the small étale modules of the
pulled-back Cartesian modules on `M'`. The sequence pulls back by the exactness of module
pullback of finite locally free modules (`modulePullback_shortExact_of_finiteLocallyFree`), the
terms are identified with the étale realisations of the pullbacks through the étale pullback
comparison (`stackFiniteLocallyFree_toEtale_pullback_iso`), and a short exact sequence carries
along isomorphisms of its three terms (`HodgeAtoms.exists_shortExact_of_iso`). -/
theorem whitney_transport
    {M M' : StackOver ℂₛ} (i : StackOver.Hom M' M)
    (hM : IsDeligneMumford M.X)
    (hM' : IsDeligneMumford M'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack M' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M')
    (S : ShortComplex (ModEt[M.X])) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) S.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (Oet[M.X]) S.X₃)
    (E₁ : StackFiniteLocallyFreeModule M.X)
    (E₂ : StackFiniteLocallyFreeModule M.X)
    (E₃ : StackFiniteLocallyFreeModule M.X)
    (e₁ : EtaleOf[hM] E₁ ≅ S.X₁)
    (e₂ : EtaleOf[hM] E₂ ≅ S.X₂)
    (e₃ : EtaleOf[hM] E₃ ≅ S.X₃) :
    ∃ (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₁) ⟶
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₂))
      (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₂) ⟶
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₃))
      (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  have hPullPi : (Sheaf.modulePullback (RingEt[M.X]) (RingEt[M'.X])
      (inducedEtaleRingedToposMorphism i.left hM hM'.1)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[M.X]) (RingEt[M'.X])
      (inducedEtaleRingedToposMorphism i.left hM hM'.1)).choose
  haveI := hPullPi
  let pull := Sheaf.modulePullback (RingEt[M.X]) (RingEt[M'.X])
    (inducedEtaleRingedToposMorphism i.left hM hM'.1)
  have hMap : (S.map pull).ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree (RingEt[M.X]) (RingEt[M'.X])
      (inducedEtaleRingedToposMorphism i.left hM hM'.1) S hS h₁ h₂ h₃
  let rS := SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).inv
  have hU : ((S.map pull).map rS).ShortExact :=
    Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars
      (structureSheafComparison M'.X).inv hMap
  obtain ⟨q₁⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i.left hM hM'.1 E₁
  obtain ⟨q₂⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i.left hM hM'.1 E₂
  obtain ⟨q₃⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i.left hM hM'.1 E₃
  have a₁ : rationalSectionPullbackTarget i.left hM'.1 hM (stackFiniteLocallyFree_toEtale E₁) ≅
      ((S.map pull).map rS).X₁ :=
    rS.mapIso (pull.mapIso e₁)
  have a₂ : rationalSectionPullbackTarget i.left hM'.1 hM (stackFiniteLocallyFree_toEtale E₂) ≅
      ((S.map pull).map rS).X₂ :=
    rS.mapIso (pull.mapIso e₂)
  have a₃ : rationalSectionPullbackTarget i.left hM'.1 hM (stackFiniteLocallyFree_toEtale E₃) ≅
      ((S.map pull).map rS).X₃ :=
    rS.mapIso (pull.mapIso e₃)
  have i₁ : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₁) ≅
      ((S.map pull).map rS).X₁ :=
    q₁.symm.trans a₁
  have i₂ : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₂) ≅
      ((S.map pull).map rS).X₂ :=
    q₂.symm.trans a₂
  have i₃ : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i.left E₃) ≅
      ((S.map pull).map rS).X₃ :=
    q₃.symm.trans a₃
  exact HodgeAtoms.exists_shortExact_of_iso hU i₁ i₂ i₃

end HodgeAtoms.Stack
