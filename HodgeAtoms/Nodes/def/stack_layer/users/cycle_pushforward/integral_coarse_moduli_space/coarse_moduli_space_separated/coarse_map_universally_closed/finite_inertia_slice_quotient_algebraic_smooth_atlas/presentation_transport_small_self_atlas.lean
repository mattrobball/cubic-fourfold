module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_centre_index
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_coproduct_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_big_field_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_small_self_atlas_field_injection
import StacksFrontier.AlgebraicGeometry.Spaces.SizeBoundFieldPoints
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre
import StacksFrontier.AlgebraicGeometry.CardinalGeneratedColimit.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# A small etale presentation of the self fibre product representing space on `B0`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: the
representing space `R0` for `a0 x_W0 a0`, whose projection to `U'` is flat and locally of
finite presentation on some etale presentation, has an etale presentation by a scheme of
the fixed big fppf site `B0`. The fixed presentation hypothesis `hrep0` (that `pOver`
restricts to a representable, smooth and surjective presentation on all of `B0`) is
essential: it bounds the field points of `R0` by points of the representing space `F0`
over `U'` on `B0` supplied by
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_point`,
instead of by points of an arbitrary atlas scheme of `R0`, whose size need not lie below
the cutoff of `B0`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A `B0`-small etale presentation of the representing space of `a0 x_W0 a0`: under the
hypotheses of the presentation transport step, in particular the hypothesis `hrep0` that
`pOver` is representable by algebraic spaces, surjective and smooth on representing
algebraic spaces already on the fixed site `B0` over the whole of `B0`, every representing
space `R0` for `a0 x_W0 a0` whose projection to `U'` is flat and locally of finite
presentation on some etale presentation has an etale presentation by a scheme contained
in `B0`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (hUa0 : B0.Contains Ua)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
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
    (R0 : SpaceRep a0 a0)
    (hR0flat : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R0.toBase) :
    ∃ π0 : EtalePresentation R0.space, B0.Contains π0.U := by
  classical
  -- An arbitrary etale atlas of `R0.space`, finite type over `U'` via `hR0flat`.
  obtain ⟨πE, hπE⟩ := hR0flat
  obtain ⟨_, hLFP⟩ := hπE
  haveI : LocallyOfFinitePresentation
      (yoneda.preimage (πE.a ≫ R0.toBase)) := hLFP
  set eV := yoneda.preimage (πE.a ≫ R0.toBase) with heV
  haveI : LocallyOfFiniteType eV := inferInstance
  -- Field sections of `R0` inject into quadruples of morphisms into `U'`, `U'` and
  -- a fixed `B0`-small scheme `S` (from `hrep0` via the point lemma).
  obtain ⟨S, hSlt, hfiber0⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_fieldInjection
      U' Ua B0 hS0 hU' hUa0 𝒳 a0 pOver hrep0 R0
  set μ : Cardinal.{u} := max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size S) with hμdef
  have hμ : Cardinal.aleph0 ≤ μ := (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size U').trans (le_max_left _ _)
  have hUμ : (Stacks.AlgebraicGeometry.Scheme.size U') ≤ μ := le_max_left _ _
  have hSμ : (Stacks.AlgebraicGeometry.Scheme.size S) ≤ μ := le_max_right _ _
  have hμB : μ < B0.cutoff := max_lt hU' hSlt
  have hmul2 : ∀ a b : Cardinal.{u}, a ≤ 2 ^ μ → b ≤ 2 ^ μ → a * b ≤ 2 ^ μ :=
    fun a b ha hb => (mul_le_mul' ha hb).trans
      (Cardinal.mul_eq_self (hμ.trans (Cardinal.cantor μ).le)).le
  obtain ⟨C, hC⟩ : ∃ C : Type u, Cardinal.mk C = μ :=
    ⟨μ.out, Cardinal.mk_out μ⟩
  obtain ⟨hcardΩ, hemb⟩ := bigField_embedding hC hμ
  have hκcard : ∀ e : πE.U, Cardinal.mk (πE.U.residueField e) ≤ μ := by
    intro e
    letI : Algebra (U'.residueField (eV e)) (πE.U.residueField e) :=
      (eV.residueFieldMap e).hom.toAlgebra
    obtain ⟨s, hs⟩ :=
      (Stacks.AlgebraicGeometry.residueField_essFiniteType_of_locallyOfFiniteType eV e).cond
    haveI := hs
    haveI : Algebra.FiniteType (U'.residueField (eV e))
        (Algebra.adjoin (U'.residueField (eV e)) (s : Set (πE.U.residueField e))) :=
      Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet s)
    have h1 : Cardinal.mk (πE.U.residueField e) =
        Cardinal.mk (Algebra.adjoin (U'.residueField (eV e))
          (s : Set (πE.U.residueField e))) := by
      apply IsLocalization.cardinalMk (πE.U.residueField e)
        ((IsUnit.submonoid (πE.U.residueField e)).comap (algebraMap
          (Algebra.adjoin (U'.residueField (eV e)) (s : Set (πE.U.residueField e)))
          (πE.U.residueField e)))
      intro x hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      have hxunit : IsUnit (algebraMap
          (Algebra.adjoin (U'.residueField (eV e)) (s : Set (πE.U.residueField e)))
          (πE.U.residueField e) x) := hx
      intro hx0
      exact hxunit.ne_zero (by simp [hx0])
    rw [h1]
    refine (Stacks.Cardinal.mk_le_of_algebra_finiteType (U'.residueField (eV e))
      (Algebra.adjoin (U'.residueField (eV e)) (s : Set (πE.U.residueField e)))).trans ?_
    refine max_le hμ ?_
    exact (Stacks.AlgebraicGeometry.Scheme.residueField_size_le U' (eV e)).trans hUμ
  have hex : ∀ e : πE.U, ∃ (q : Option {p : ℕ // p.Prime})
      (f : πE.U.residueField e →+* bigField C q), Function.Injective f :=
    fun e => hemb (πE.U.residueField e) (hκcard e)
  choose q0 φ hφinj using hex
  let ψm : ∀ e : πE.U, Spec (.of (bigField C (q0 e))) ⟶ Spec (πE.U.residueField e) :=
    fun e => Spec.map (CommRingCat.ofHom (φ e))
  let sect : ∀ e : πE.U, R0.space.obj (Opposite.op (Spec (πE.U.residueField e))) :=
    fun e => πE.a.app (Opposite.op (Spec (πE.U.residueField e)))
      (πE.U.fromSpecResidueField e)
  let code : πE.U → Σ q : ULift (Option {p : ℕ // p.Prime}),
      R0.space.obj (Opposite.op (Spec (.of (bigField C q.down)))) :=
    fun e => ⟨ULift.up (q0 e), R0.space.map (Opposite.op (ψm e)) (sect e)⟩
  have hfiber : ∀ q : ULift (Option {p : ℕ // p.Prime}),
      Cardinal.mk (R0.space.obj (Opposite.op (Spec (.of (bigField C q.down))))) ≤ 2 ^ μ := by
    intro q
    obtain ⟨f, hf⟩ := hfiber0 (bigField C q.down) (bigField C q.down) (RingHom.id _)
      (Stacks.AlgebraicGeometry.BigFppfSite.contains_spec_of_mk_lt_cutoff B0
        ((hcardΩ q.down).trans_lt hμB))
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact hmul2 _ _
      (Stacks.AlgebraicGeometry.mk_hom_spec_field_le U' hμ hUμ (hcardΩ q.down))
      (hmul2 _ _
        (Stacks.AlgebraicGeometry.mk_hom_spec_field_le U' hμ hUμ (hcardΩ q.down))
        (hmul2 _ _
          (Stacks.AlgebraicGeometry.mk_hom_spec_field_le S hμ hSμ (hcardΩ q.down))
          (Stacks.AlgebraicGeometry.mk_hom_spec_field_le S hμ hSμ (hcardΩ q.down))))
  have hD : Cardinal.mk (Σ q : ULift (Option {p : ℕ // p.Prime}),
      R0.space.obj (Opposite.op (Spec (.of (bigField C q.down))))) ≤ 2 ^ μ := by
    have hι : Cardinal.mk (ULift (Option {p : ℕ // p.Prime})) ≤ 2 ^ μ := by
      rw [Cardinal.mk_uLift]
      refine ((Cardinal.lift_le.mpr ?_).trans
        (Cardinal.lift_aleph0.le.trans (hμ.trans (Cardinal.cantor μ).le)))
      rw [Cardinal.mk_option]
      refine (Cardinal.add_le_max _ _).trans ?_
      exact max_le (max_le ((Cardinal.mk_subtype_le (fun p : ℕ => p.Prime)).trans_eq
        Cardinal.mk_nat) Cardinal.one_le_aleph0) le_rfl
    exact Stacks.AlgebraicGeometry.CardinalGeneration.mk_sigma_le
      (hμ.trans (Cardinal.cantor μ).le) hι hfiber
  have hcast : ∀ {ι : Type u} {Ωf : ι → Type u} [∀ i, Field (Ωf i)]
      (K : Type u) [Field K] {i j : ι} (h : i = j) (f : K →+* Ωf i)
      (s : R0.space.obj (Opposite.op (Spec (.of K))))
      (t : R0.space.obj (Opposite.op (Spec (.of (Ωf j))))),
      HEq (R0.space.map (Opposite.op (Spec.map (CommRingCat.ofHom f))) s) t →
      R0.space.map (Opposite.op (Spec.map (CommRingCat.ofHom
        (cast (congrArg (fun t => K →+* Ωf t) h) f)))) s = t := by
    intro ι Ωf _ K _ i j h f s t ht
    cases h
    exact eq_of_heq ht
  have hrep : ∀ z : ↥(Set.range code), ∃ e, code e = z.1 := fun z => z.2
  choose rep hrep using hrep
  set κ0 : Cardinal.{u} := (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
    μ with hκ0def
  have hle : ∀ x : Cardinal.{u}, Cardinal.aleph0 ≤ x → x ≤ (2 : Cardinal.{u}) ^ x := by
    intro x hx
    have h := Stacks.Cardinal.power_le_two_power hx le_rfl
      (Cardinal.one_le_aleph0.trans hx)
    simpa using h
  have h2μ : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ μ := hμ.trans (hle _ hμ)
  have h4μ : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ μ :=
    h2μ.trans (hle _ h2μ)
  have hμle : μ ≤ κ0 := by
    calc μ ≤ (2 : Cardinal.{u}) ^ μ := hle _ hμ
      _ ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ μ := hle _ h2μ
      _ ≤ κ0 := hle _ h4μ
  have hκ0 : Cardinal.aleph0 ≤ κ0 := hμ.trans hμle
  have hκ0B : κ0 < B0.cutoff := by
    have h2 := B0.cutoff_isStrongPrelimit
    exact h2 (h2 (h2 hμB))
  obtain ⟨I, hI, hmatch⟩ : ∃ I : Set πE.U, Cardinal.mk ↥I ≤ κ0 ∧
      ∀ e0 : πE.U, ∃ e ∈ I, ∃ (Ω : Type u) (_ : Field Ω)
        (ψ : Spec (.of Ω) ⟶ Spec (πE.U.residueField e))
        (ψ0 : Spec (.of Ω) ⟶ Spec (πE.U.residueField e0)),
        R0.space.map (Opposite.op ψ)
            (πE.a.app (Opposite.op (Spec (πE.U.residueField e)))
              (πE.U.fromSpecResidueField e)) =
          R0.space.map (Opposite.op ψ0)
            (πE.a.app (Opposite.op (Spec (πE.U.residueField e0)))
              (πE.U.fromSpecResidueField e0)) := by
    refine ⟨Set.range rep, ?_, ?_⟩
    · refine (Cardinal.mk_le_of_surjective (f := fun z : ↥(Set.range code) =>
        (⟨rep z, Set.mem_range_self z⟩ : ↥(Set.range rep)))
        (fun y => by
          obtain ⟨z, hz⟩ := y.2
          exact ⟨z, Subtype.ext hz⟩)).trans ?_
      refine ((Cardinal.mk_le_of_injective Subtype.val_injective).trans hD).trans ?_
      exact (hle _ (hμ.trans (Cardinal.cantor μ).le)).trans
        (hle _ ((hμ.trans (Cardinal.cantor μ).le).trans
          (hle _ (hμ.trans (Cardinal.cantor μ).le))))
    · intro e0
      set z0 : ↥(Set.range code) := ⟨code e0, e0, rfl⟩ with hz0
      obtain ⟨hq, hheq⟩ := Sigma.ext_iff.mp (show code (rep z0) = code e0 from hrep z0)
      have hqU : ULift.up (q0 (rep z0)) = ULift.up (q0 e0) := hq
      refine ⟨rep z0, Set.mem_range_self z0, bigField C (q0 e0), inferInstance,
        Spec.map (CommRingCat.ofHom (cast (congrArg
          (fun t : ULift (Option {p : ℕ // p.Prime}) =>
            (↥(πE.U.residueField (rep z0)) →+* bigField C t.down)) hqU) (φ (rep z0)))),
        ψm e0, ?_⟩
      exact hcast (Ωf := fun q : ULift (Option {p : ℕ // p.Prime}) => bigField C q.down)
        (i := ULift.up (q0 (rep z0))) (j := ULift.up (q0 e0))
        (↥(πE.U.residueField (rep z0))) hqU (φ (rep z0)) (sect (rep z0))
        (R0.space.map (Opposite.op (ψm e0)) (sect e0)) hheq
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
        (hUμ.trans hμle)
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_coproductAtlas
    πE.U πE.a πE.isEtaleAtlas B0 κ0 hκ0 hκ0B I hI hpiece hmatch

end HodgeAtoms.Stack
