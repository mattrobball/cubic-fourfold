module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_field_triple
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_big_field_embedding
import StacksFrontier.AlgebraicGeometry.Spaces.SizeBoundFieldPoints
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre
import StacksFrontier.AlgebraicGeometry.CardinalGeneratedColimit.Basic

/-!
# A bounded set of centres in an etale atlas

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): given an etale
atlas `E` of the representing space `R` whose map to `V` is locally of finite type, there is a
set of points of `E`, of cardinal at most the triple exponential of the maximum of the sizes of
`V`, of `U'` and of the atlas scheme of `R₀`, such that the section of `R` at every point of `E`
becomes equal, after passage to a common field extension of the two residue fields, to the
section at some such point. The bound counts points of `V`, finitely generated residue field
extensions of those points and sections of `R` over those fields, the last bounded by the
triple injection for field sections.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `a0 : h_U' ⟶ W0` be a morphism of stacks, `R₀` a representing algebraic space for
`a0 ×_W0 h_U'` with an etale presentation `π₀`, `y` a morphism from `h_V` to `W0`, and `R` a
representing algebraic space for `a0 ×_W0 h_V`. Let `E` be a scheme with an etale atlas map
`aE : h_E ⟶ R` and a locally of finite type morphism `E ⟶ V`. Then there is a set `I` of points
of `E` of cardinal at most `2^(2^(2^μ))`, where
`μ = max V.size (max U'.size π₀.U.size)`, such that for every point `e0` of `E` there are a
point `e` in `I`, a field `Ω` in universe `u`, and morphisms `Spec Ω ⟶ Spec κ(e)` and
`Spec Ω ⟶ Spec κ(e0)` from the spectrum of the field to the spectra of the residue fields, over
which the sections of `R` at `e` and at `e0` become equal. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_centre_index"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_centreIndex
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0 : SpaceRep a0 a0) (π0 : EtalePresentation R0.space)
    (V : Scheme.{u})
    (y : (schemeStack V).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (R : SpaceRep a0 y)
    (E : Scheme.{u}) (aE : yoneda.obj E ⟶ R.space) (haE : EtaleAtlas aE)
    (eV : E ⟶ V) [LocallyOfFiniteType eV] :
    ∃ I : Set E,
      Cardinal.mk ↥I ≤ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^
          max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) ∧
      ∀ e0 : E, ∃ e ∈ I, ∃ (Ω : Type u) (_ : Field Ω)
        (ψ : Spec (.of Ω) ⟶ Spec (E.residueField e))
        (ψ0 : Spec (.of Ω) ⟶ Spec (E.residueField e0)),
        R.space.map (Opposite.op ψ)
            (aE.app (Opposite.op (Spec (E.residueField e))) (E.fromSpecResidueField e)) =
          R.space.map (Opposite.op ψ0)
            (aE.app (Opposite.op (Spec (E.residueField e0))) (E.fromSpecResidueField e0)) := by
  classical
  set μ : Cardinal.{u} := max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) with hμdef
  have hμ : Cardinal.aleph0 ≤ μ := (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size V).trans (le_max_left _ _)
  have hVμ : (Stacks.AlgebraicGeometry.Scheme.size V) ≤ μ := le_max_left _ _
  have hUμ : (Stacks.AlgebraicGeometry.Scheme.size U') ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hπμ : (Stacks.AlgebraicGeometry.Scheme.size π0.U) ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hmul2 : ∀ a b : Cardinal.{u}, a ≤ 2 ^ μ → b ≤ 2 ^ μ → a * b ≤ 2 ^ μ :=
    fun a b ha hb => (mul_le_mul' ha hb).trans
      (Cardinal.mul_eq_self (hμ.trans (Cardinal.cantor μ).le)).le
  -- A carrier of cardinal `μ`, and the resulting big fields.
  obtain ⟨C, hC⟩ : ∃ C : Type u, Cardinal.mk C = μ :=
    ⟨μ.out, Cardinal.mk_out μ⟩
  obtain ⟨hcardΩ, hemb⟩ := bigField_embedding hC hμ
  -- Residue fields of `E` have cardinal at most `μ`: they are essentially of finite type
  -- over the corresponding residue fields of `V`.
  have hκcard : ∀ e : E, Cardinal.mk (E.residueField e) ≤ μ := by
    intro e
    letI : Algebra (V.residueField (eV e)) (E.residueField e) :=
      (eV.residueFieldMap e).hom.toAlgebra
    obtain ⟨s, hs⟩ :=
      (Stacks.AlgebraicGeometry.residueField_essFiniteType_of_locallyOfFiniteType eV e).cond
    haveI := hs
    haveI : Algebra.FiniteType (V.residueField (eV e))
        (Algebra.adjoin (V.residueField (eV e)) (s : Set (E.residueField e))) :=
      Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet s)
    have h1 : Cardinal.mk (E.residueField e) =
        Cardinal.mk (Algebra.adjoin (V.residueField (eV e)) (s : Set (E.residueField e))) := by
      apply IsLocalization.cardinalMk (E.residueField e)
        ((IsUnit.submonoid (E.residueField e)).comap (algebraMap
          (Algebra.adjoin (V.residueField (eV e)) (s : Set (E.residueField e)))
          (E.residueField e)))
      intro x hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      have hxunit : IsUnit (algebraMap
          (Algebra.adjoin (V.residueField (eV e)) (s : Set (E.residueField e)))
          (E.residueField e) x) := hx
      intro hx0
      exact hxunit.ne_zero (by simp [hx0])
    rw [h1]
    refine (Stacks.Cardinal.mk_le_of_algebra_finiteType (V.residueField (eV e))
      (Algebra.adjoin (V.residueField (eV e)) (s : Set (E.residueField e)))).trans ?_
    refine max_le hμ ?_
    exact (Stacks.AlgebraicGeometry.Scheme.residueField_size_le V (eV e)).trans hVμ
  -- Embed each residue field into the big field of its characteristic.
  have hex : ∀ e : E, ∃ (q : Option {p : ℕ // p.Prime})
      (f : E.residueField e →+* bigField C q), Function.Injective f :=
    fun e => hemb (E.residueField e) (hκcard e)
  choose q0 φ hφinj using hex
  let ψm : ∀ e : E, Spec (.of (bigField C (q0 e))) ⟶ Spec (E.residueField e) :=
    fun e => Spec.map (CommRingCat.ofHom (φ e))
  let sect : ∀ e : E, R.space.obj (Opposite.op (Spec (E.residueField e))) :=
    fun e => aE.app (Opposite.op (Spec (E.residueField e))) (E.fromSpecResidueField e)
  let code : E → Σ q : ULift (Option {p : ℕ // p.Prime}),
      R.space.obj (Opposite.op (Spec (.of (bigField C q.down)))) :=
    fun e => ⟨ULift.up (q0 e), R.space.map (Opposite.op (ψm e)) (sect e)⟩
  -- Sections over a big field inject into triples of scheme morphisms, each of cardinal
  -- at most `2^μ`.
  have hfiber : ∀ q : ULift (Option {p : ℕ // p.Prime}),
      Cardinal.mk (R.space.obj (Opposite.op (Spec (.of (bigField C q.down))))) ≤ 2 ^ μ := by
    intro q
    obtain ⟨f, hf⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_fieldTriple
      U' W0 a0 R0 π0 V y R (bigField C q.down) (bigField C q.down) (RingHom.id _)
    refine (Cardinal.mk_le_of_injective hf).trans ?_
    rw [Cardinal.mk_prod, Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    exact hmul2 _ _
      (Stacks.AlgebraicGeometry.mk_hom_spec_field_le V hμ hVμ (hcardΩ q.down))
      (hmul2 _ _
        (Stacks.AlgebraicGeometry.mk_hom_spec_field_le U' hμ hUμ (hcardΩ q.down))
        (Stacks.AlgebraicGeometry.mk_hom_spec_field_le π0.U hμ hπμ (hcardΩ q.down)))
  -- Hence the whole code type has cardinal at most `2^μ`.
  have hD : Cardinal.mk (Σ q : ULift (Option {p : ℕ // p.Prime}),
      R.space.obj (Opposite.op (Spec (.of (bigField C q.down))))) ≤ 2 ^ μ := by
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
  -- Transport of sections along an equality of big-field indices.
  have hcast : ∀ {ι : Type u} {Ωf : ι → Type u} [∀ i, Field (Ωf i)]
      (K : Type u) [Field K] {i j : ι} (h : i = j) (f : K →+* Ωf i)
      (s : R.space.obj (Opposite.op (Spec (.of K))))
      (t : R.space.obj (Opposite.op (Spec (.of (Ωf j))))),
      HEq (R.space.map (Opposite.op (Spec.map (CommRingCat.ofHom f))) s) t →
      R.space.map (Opposite.op (Spec.map (CommRingCat.ofHom
        (cast (congrArg (fun t => K →+* Ωf t) h) f)))) s = t := by
    intro ι Ωf _ K _ i j h f s t ht
    cases h
    exact eq_of_heq ht
  -- Choose one representative point per realized code.
  have hrep : ∀ z : ↥(Set.range code), ∃ e, code e = z.1 := fun z => z.2
  choose rep hrep using hrep
  refine ⟨Set.range rep, ?_, ?_⟩
  · refine (Cardinal.mk_le_of_surjective (f := fun z : ↥(Set.range code) =>
      (⟨rep z, Set.mem_range_self z⟩ : ↥(Set.range rep)))
      (fun y => by
        obtain ⟨z, hz⟩ := y.2
        exact ⟨z, Subtype.ext hz⟩)).trans ?_
    refine ((Cardinal.mk_le_of_injective Subtype.val_injective).trans hD).trans ?_
    have hle : ∀ x : Cardinal.{u}, Cardinal.aleph0 ≤ x → x ≤ (2 : Cardinal.{u}) ^ x := by
      intro x hx
      have h := Stacks.Cardinal.power_le_two_power hx le_rfl
        (Cardinal.one_le_aleph0.trans hx)
      simpa using h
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
          (↥(E.residueField (rep z0)) →+* bigField C t.down)) hqU) (φ (rep z0)))), ψm e0, ?_⟩
    exact hcast (Ωf := fun q : ULift (Option {p : ℕ // p.Prime}) => bigField C q.down)
      (i := ULift.up (q0 (rep z0))) (j := ULift.up (q0 e0))
      (↥(E.residueField (rep z0))) hqU (φ (rep z0)) (sect (rep z0))
      (R.space.map (Opposite.op (ψm e0)) (sect e0)) hheq

end HodgeAtoms.Stack
