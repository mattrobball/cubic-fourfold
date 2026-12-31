module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_centre_index
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_coproduct_atlas

/-!
# Shrinking an etale atlas of a representing space to a big site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic` (Stacks Project,
Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): a representing algebraic space
`R` for a base change of the flat, locally finitely presented morphism `a0` has an etale
presentation by a scheme of any prescribed big fppf site `B` whose cutoff exceeds the triple
exponential of the sizes of the base scheme, of `U'` and of a fixed atlas scheme of `R₀`, where
`R₀` represents `a0 ×_W0 a0`. The proof shrinks an arbitrary etale atlas of `R` (affine opens
finite type over the base, indexed by points of the base, finitely generated residue-field
extensions and sections of `R` over them), bounding the number of sections of `R` over a field
by morphisms into `U'` and into the fixed atlas scheme via `R₀`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `a0 : h_U' ⟶ W0` be a morphism of stacks, `R₀` a representing algebraic space for
`a0 ×_W0 h_U'` with an etale presentation `π₀`, `R` a representing algebraic space for
`a0 ×_W0 h_V` over a scheme `V` whose projection is flat and locally of finite presentation
on some etale presentation, and `B` a big fppf site containing `V` whose cutoff exceeds
`2^(2^(2^μ))` for `μ = max V.size (max U'.size π₀.U.size)`. Then `R` has an etale presentation
by a scheme contained in `B`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0 : SpaceRep a0 a0) (π0 : EtalePresentation R0.space)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (V : Scheme.{u}) (hV : B.Contains V)
    (y : (schemeStack V).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (R : SpaceRep a0 y)
    (hR : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase)
    (hκ : (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
        max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) < B.cutoff) :
    ∃ π : EtalePresentation R.space, B.Contains π.U := by
  classical
  obtain ⟨πE, hπE⟩ := hR
  obtain ⟨_, hLFP⟩ := hπE
  haveI : LocallyOfFinitePresentation
      (yoneda.preimage (πE.a ≫ R.toBase)) := hLFP
  set eV := yoneda.preimage (πE.a ≫ R.toBase) with heV
  haveI : LocallyOfFiniteType eV := inferInstance
  obtain ⟨I, hI, hmatch⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_centreIndex
      U' W0 a0 R0 π0 V y R πE.U πE.a πE.isEtaleAtlas eV
  set κ0 : Cardinal.{u} := (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
    max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) with hκ0def
  have hle : ∀ x : Cardinal.{u}, Cardinal.aleph0 ≤ x → x ≤ (2 : Cardinal.{u}) ^ x := by
    intro x hx
    have h := Stacks.Cardinal.power_le_two_power hx le_rfl
      (Cardinal.one_le_aleph0.trans hx)
    simpa using h
  have hμge : Cardinal.aleph0 ≤ max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) :=
    (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size V).trans (le_max_left _ _)
  have hμle : max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) ≤ κ0 := by
    calc max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U))
        ≤ (2 : Cardinal.{u}) ^ max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) :=
          hle _ hμge
      _ ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
            max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) :=
          hle _ (hμge.trans (hle _ hμge))
      _ ≤ κ0 := hle _ (hμge.trans ((hle _ hμge).trans
          (hle _ (hμge.trans (hle _ hμge)))))
  have hκ0 : Cardinal.aleph0 ≤ κ0 :=
    (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size V).trans ((le_max_left _ _).trans hμle)
  have hpiece : ∀ e ∈ I, ∃ U : πE.U.affineOpens, e ∈ U.val ∧
      (Stacks.AlgebraicGeometry.Scheme.size U.val.toScheme) ≤ κ0 := by
    intro e _
    obtain ⟨U, hUaff, heU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := πE.U) (x := e)
        (U := (⊤ : πE.U.Opens)) trivial
    refine ⟨⟨U, hUaff⟩, heU, ?_⟩
    have : IsAffine (⟨U, hUaff⟩ : πE.U.affineOpens).val.toScheme := hUaff
    have : CompactSpace (⟨U, hUaff⟩ : πE.U.affineOpens).val.toScheme :=
      inferInstance
    have : LocallyOfFiniteType ((⟨U, hUaff⟩ : πE.U.affineOpens).val.ι ≫ eV) :=
      inferInstance
    exact (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType
      ((⟨U, hUaff⟩ : πE.U.affineOpens).val.ι ≫ eV)).trans
        ((le_max_left _ _).trans hμle)
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_coproductAtlas
    πE.U πE.a πE.isEtaleAtlas B κ0 hκ0 hκ I hI hpiece hmatch

end HodgeAtoms.Stack
