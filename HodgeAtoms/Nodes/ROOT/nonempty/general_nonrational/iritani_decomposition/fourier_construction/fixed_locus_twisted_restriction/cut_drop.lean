module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.selected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.labelled_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.distribution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pruning
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_remark
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- One side of a separation of a complex prestable curve at a node has strictly fewer irreducible components than the original curve. -/
theorem bigJFixed_cut_drop
    {X C : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (a : X ⟶ C) [IsClosedImmersion a] [PrestableFamily (a ≫ π)]
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S)
    (U V : C.Opens) (hd : Disjoint (U : Set C) V)
    (hc : (U : Set C) ∪ V = (Set.range σ)ᶜ)
    (hu : (U : Set C).Nonempty) (hv : (V : Set C).Nonempty)
    (hr : Set.range a = (U : Set C) ∪ Set.range σ) :
    Nat.card (irreducibleComponents X) < Nat.card (irreducibleComponents C) := by
  classical
  have : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (a ≫ π)
  have : IsNoetherian C := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType π
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton (a ≫ π)
  have finX : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have finC : (irreducibleComponents C).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have sep (x : C) (hx : x ∈ (U : Set C) ∪ V) : x ∉ Set.range σ := by
    rw [hc] at hx
    exact hx
  have meet (D : Set X) (hD : D ∈ irreducibleComponents X) : (a '' D ∩ U).Nonempty := by
    by_contra hn
    have node (x : X) (hx : x ∈ D) : a x ∈ Set.range σ := by
      have h : a x ∈ Set.range a := ⟨x,rfl⟩
      rw [hr] at h
      exact h.resolve_left fun h' => hn ⟨a x,⟨x,hx,rfl⟩,h'⟩
    have sub : D.Subsingleton := by
      intro x hx y hy
      obtain ⟨p,hp⟩ := node x hx
      obtain ⟨q,hq⟩ := node y hy
      exact a.isClosedEmbedding.injective (hp.symm.trans ((congrArg σ (Subsingleton.elim p q)).trans hq))
    let W := irreducibleComponents X \ {D}
    have hw : W.Finite := finX.sdiff
    have co : IsClosed (⋃₀ W) := by
      rw [Set.sUnion_eq_biUnion]
      exact hw.isClosed_biUnion fun E hE => isClosed_of_mem_irreducibleComponents E hE.1
    have hne : (⋃₀ W)ᶜ.Nonempty := by
      by_contra h
      have hh : D ∈ W := mem_of_subset_sUnion_irreducibleComponents D hD W hw
        (fun _ hh => hh.1) (fun x _ => by by_contra hn; exact h ⟨x,hn⟩)
      exact hh.2 rfl
    have eq : (⋃₀ W)ᶜ = D := by
      have incl : (⋃₀ W)ᶜ ⊆ D := by
        intro x hx
        by_contra h
        exact hx ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
          fun e => h (by
            change irreducibleComponent x = D at e
            rw [← e]
            exact mem_irreducibleComponent)⟩,
          mem_irreducibleComponent⟩
      obtain ⟨x,hx⟩ := hne
      exact Set.Subset.antisymm incl fun y hy => (sub (incl hx) hy) ▸ hx
    have hc' : IsClopen D := ⟨isClosed_of_mem_irreducibleComponents D hD, eq ▸ co.isOpen_compl⟩
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,rfl⟩ := (show x ∈ Set.range a by rw [hr]; exact Or.inl hx)
    exact sep _ (Or.inl hx) (node y (by rw [hc'.eq_univ hD.1.1]; trivial))
  have image (D : Set X) (hD : D ∈ irreducibleComponents X) :
      a '' D ∈ irreducibleComponents C := by
    refine ⟨hD.1.image a a.continuous.continuousOn, ?_⟩
    intro E hE inc
    have hsub : E ⊆ Set.range a := by
      apply (subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 U.isOpen
        (by obtain ⟨x,hx,hu⟩ := meet D hD; exact ⟨x,inc hx,hu⟩)).trans
      apply closure_minimal _ a.isClosedEmbedding.isClosed_range
      intro y hy
      rw [hr]
      exact Or.inl hy.2
    have pre : IsIrreducible (a ⁻¹' E) := by
      refine ⟨hD.1.1.mono (Set.image_subset_iff.mp inc),?_⟩
      intro s t hs ht h1 h2
      obtain ⟨s,hs₁,rfl⟩ := a.isClosedEmbedding.isInducing.isOpen_iff.mp hs
      obtain ⟨t,ht₁,rfl⟩ := a.isClosedEmbedding.isInducing.isOpen_iff.mp ht
      obtain ⟨x,hx,hsx⟩ := h1
      obtain ⟨y,hy,hty⟩ := h2
      obtain ⟨z,hz,hst⟩ := hE.2 s t hs₁ ht₁ ⟨a x,hx,hsx⟩ ⟨a y,hy,hty⟩
      obtain ⟨w,rfl⟩ := hsub hz
      exact ⟨w,hz,hst⟩
    have e := hD.2 pre (Set.image_subset_iff.mp inc)
    intro z hz
    obtain ⟨w,rfl⟩ := hsub hz
    exact ⟨w,e hz,rfl⟩
  let f : ↥(irreducibleComponents X) → ↥(irreducibleComponents C) :=
    fun D => ⟨a '' D.val,image _ D.property⟩
  have inj : Function.Injective f := by
    intro D E he
    apply Subtype.ext
    exact Set.image_injective.mpr a.isClosedEmbedding.injective (congrArg Subtype.val he)
  obtain ⟨v,hv⟩ := hv
  let := finX.fintype
  let := finC.fintype
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f inj
    (b := ⟨irreducibleComponent v,irreducibleComponent_mem_irreducibleComponents v⟩) ?_
  rintro ⟨D,hD⟩
  have h : v ∈ (f D).val := by rw [hD]; exact mem_irreducibleComponent
  obtain ⟨x,_,rfl⟩ := (show v ∈ a '' D.val from h)
  have hx : a x ∈ Set.range a := ⟨x,rfl⟩
  rw [hr] at hx
  exact Set.disjoint_left.mp hd (hx.resolve_right (sep _ (Or.inr hv))) hv

end HodgeAtoms
