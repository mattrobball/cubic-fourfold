module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_small_self_atlas_field_pair_coding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.BaseChangeFunctor
import StacksFrontier.AlgebraicGeometry.Curves.PrescribedLowCohomologyBaseChangeGeneral

/-!
# Field sections of the self fibre product inject into `Ua`-chart quadruples on `B0`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): the analogue
of `stacks_algebraic_atlas_in_site_field_triple` in which the fixed atlas scheme of `R0` is
replaced by a `B0`-small scheme obtained from the fixed smooth surjective presentation
`hrep0` on `B0`, via the representing space `F0` of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_point`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Sections of the representing space of `a0 x_W0 a0` over the spectrum of a field inject
into quadruples consisting of two morphisms into `U'` over the field and two morphisms into
a fixed scheme `S` of size below the cutoff of `B0`, over a separably closed extension field
whose spectrum lies in `B0`. Here `S` is an etale chart scheme of the representing space
`F0` for `pOver` base-changed along the `a0` point on `B0`: a section is coded by its two
components and by the pair of lifts to `S` of the two points of `F0` determined by one common
lift of its isomorphism to `Ua`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas_field_injection"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_fieldInjection
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (hUa0 : B0.Contains Ua)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hrep0 : ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B0 (⊤_ Scheme.{u}) hS0
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep)
    (R0 : SpaceRep a0 a0) :
    ∃ S : Scheme.{u}, (Stacks.AlgebraicGeometry.Scheme.size S) < B0.cutoff ∧
      ∀ (K : Type u) [Field K] (Ksep : Type u) [Field Ksep] [IsSepClosed Ksep]
        (ι : K →+* Ksep), B0.Contains (Spec (.of Ksep)) →
        ∃ f : R0.space.obj (Opposite.op (Spec (.of K))) →
            ((Spec (.of K) ⟶ U') × (Spec (.of K) ⟶ U') ×
              (Spec (.of Ksep) ⟶ S) × (Spec (.of Ksep) ⟶ S)),
          Function.Injective f := by
  classical
  -- The `B0`-small chart scheme and the pair coding over separably closed fields
  -- come from the pair-coding child lemma.
  obtain ⟨S, πS, hSsize, hπSm, hπSurj, hw2all⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_fieldPairCoding
      U' Ua B0 hS0 hU' 𝒳 a0 pOver hrep0 R0
  refine ⟨S, hSsize, ?_⟩
  intro K _ Ksep _ _ ι hKsep
  obtain ⟨w2of, hw2⟩ := hw2all K Ksep ι hKsep
  set ψ : Spec (.of Ksep) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom ι) with hψdef
  -- The first chart point depends only on the first component: a point of the
  -- smooth surjective chart fibre over `Spec Ksep`.
  have hex1 : ∀ f1 : Spec (.of K) ⟶ U',
      ∃ w1 : Spec (.of Ksep) ⟶ S, w1 ≫ πS = ψ ≫ f1 := by
    intro f1
    haveI : Smooth πS := hπSm
    haveI : Surjective πS := hπSurj
    haveI : Smooth (Limits.pullback.snd πS (ψ ≫ f1)) :=
      Stacks.AlgebraicGeometry.smooth_baseChangeObj πS (ψ ≫ f1)
    have hsurj : Surjective (Limits.pullback.snd πS (ψ ≫ f1)) := inferInstance
    obtain ⟨x, -⟩ := hsurj.surj (𝟙 (Spec (.of Ksep)) default)
    haveI : Nonempty ↥(Limits.pullback πS (ψ ≫ f1)) := ⟨x⟩
    obtain ⟨σ, hσ, -⟩ := Stacks.AlgebraicGeometry.exists_section_of_isSepClosed
      (Limits.pullback.snd πS (ψ ≫ f1))
    refine ⟨σ ≫ Limits.pullback.fst πS (ψ ≫ f1), ?_⟩
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  choose w1of hw1of using hex1
  obtain ⟨Uπ, aπ, hπatlas⟩ := R0.isAlgebraicSpace.exists_etaleAtlas
  refine ⟨fun s => ((R0.objOf s).fst.down.as, (R0.objOf s).snd.down.as,
    w1of (R0.objOf s).fst.down.as, w2of s), ?_⟩
  intro s1 s2 hEq
  have hf1 : (R0.objOf s1).fst.down.as = (R0.objOf s2).fst.down.as :=
    congrArg Prod.fst hEq
  have hf2 : (R0.objOf s1).snd.down.as = (R0.objOf s2).snd.down.as :=
    congrArg (fun t => t.2.1) hEq
  have hw2eq : w2of s1 = w2of s2 := congrArg (fun t => t.2.2.2) hEq
  have hsep := hw2 w1of s1 s2 hf1 hf2 (congrArg w1of hf1) hw2eq
  exact StacksBridge.injective_map_specMap_of_isAlgebraicSpace R0.isAlgebraicSpace
    ⟨Uπ, aπ, hπatlas⟩ ι hsep
end HodgeAtoms.Stack
