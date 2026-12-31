module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.fiber_unramified_iff_smooth_zero
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- Let `R = MvPolynomial I ℂ` and let `π : X ⟶ Spec R` be a proper, locally finitely
presented morphism of schemes. Then the set of complex points `x : I → ℂ` at which the
scheme fiber of `π` over the point `ker (eval x)` is smooth of relative dimension zero over `ℂ`
is Zariski-open: there is a set `S ⊆ R` such that, for all `x`, smoothness of the fiber is
equivalent to the nonvanishing of some `D ∈ S` at `x`.

Child of `incidence_kleiman_smooth_locus_open` (assessment #718, child (A)): the general
openness criterion behind openness of the smooth incidence locus. Properness enters through
the unramified locus: the locus where `π` is unramified is open, and the image of its closed
complement under the closed map `π` is closed, so its complement is a Zariski-open set that
contains `ker (eval x)` exactly when the whole fiber over `x` is smooth of dimension zero. That
last equivalence is `HodgeAtoms.fiber_unramified_iff_smooth_zero` together with stability of
unramifiedness under base change. -/
@[blueprint "open_fiber_smooth_zero_of_proper_lfp"]
theorem open_fiber_smooth_zero_of_proper_lfp
    {I : Type} {X : Scheme} {π : X ⟶ Spec (CommRingCat.of (MvPolynomial I ℂ))}
    [IsProper π] [LocallyOfFinitePresentation π] :
    ∃ S : Set (MvPolynomial I ℂ), ∀ x : I → ℂ,
      SmoothOfRelativeDimension 0
        (pullback.snd π (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)))) ↔
      ∃ D ∈ S, MvPolynomial.eval x D ≠ 0 := by
  classical
  -- The unramified locus of `π` is open; its complement is closed.
  have hUopen : IsOpen {x : X | Stacks.AlgebraicGeometry.UnramifiedAt π x} :=
    Stacks.AlgebraicGeometry.isOpen_setOf_unramifiedAt π
  have hZclosed : IsClosed {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x} := by
    have h2 : {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x}
        = {x : X | Stacks.AlgebraicGeometry.UnramifiedAt π x}ᶜ := by
      ext x; simp
    rw [h2]
    exact hUopen.isClosed_compl
  -- The image of the complement is closed, so its complement `W` is open.
  have hWopen : IsOpen (⇑π '' {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x})ᶜ :=
    ((Scheme.Hom.isClosedMap π) _ hZclosed).isOpen_compl
  refine ⟨{D : MvPolynomial I ℂ | (PrimeSpectrum.basicOpen D : Set (PrimeSpectrum (MvPolynomial I ℂ))) ⊆
      (⇑π '' {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x})ᶜ}, fun x => ?_⟩
  -- the point of `Spec ℂ` and its image in the base
  let p : ↥(Spec (CommRingCat.of ℂ)) := (⊥ : PrimeSpectrum ℂ)
  set t : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (MvPolynomial I ℂ)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) with ht
  set y : ↥(Spec (CommRingCat.of (MvPolynomial I ℂ))) := t.base p with hydef
  -- The key equivalence: smoothness of the fiber iff `y` avoids the closed image.
  have key : SmoothOfRelativeDimension 0 (pullback.snd π t) ↔
      y ∉ ⇑π '' {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x} := by
    rw [← fiber_unramified_iff_smooth_zero t]
    constructor
    · intro hΦ ⟨x', hx', hx'y⟩
      -- every point of the fiber above `x'` is unramified, yet `x'` is not
      obtain ⟨z, hz1, -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := π) (g := t) x' p (by rw [← hydef]; exact hx'y)
      exact hx' (hz1 ▸ hΦ z)
    · intro hynot z
      -- the base point of `pullback.fst z` maps to `y`
      have hπz : ⇑π (pullback.fst π t z) = y := by
        have h1 : ⇑π ((pullback.fst π t) z) = (pullback.fst π t ≫ π) z :=
          (Scheme.Hom.comp_apply _ _ z).symm
        have h2 : (pullback.snd π t ≫ t) z = ⇑t ((pullback.snd π t) z) :=
          Scheme.Hom.comp_apply _ _ _
        have hzp : (pullback.snd π t) z = p :=
          Subsingleton.elim ((pullback.snd π t z : PrimeSpectrum ℂ)) (p : PrimeSpectrum ℂ)
        rw [h1, pullback.condition, h2, hzp, ← hydef]
      have hunr : Stacks.AlgebraicGeometry.UnramifiedAt π (pullback.fst π t z) := by
        by_contra hnot
        exact hynot ⟨pullback.fst π t z, hnot, hπz⟩
      exact hunr
  rw [key]
  have hcomap : (y : PrimeSpectrum (MvPolynomial I ℂ)).asIdeal
      = Ideal.comap (MvPolynomial.eval x) (⊥ : Ideal ℂ) := by
    rw [hydef, ht, Spec.map_base]
    exact PrimeSpectrum.comap_asIdeal _ _
  constructor
  · intro hy
    -- cover `y` by a basic open contained in the complement
    have hyR : (y : PrimeSpectrum (MvPolynomial I ℂ))
        ∉ ⇑π '' {x : X | ¬ Stacks.AlgebraicGeometry.UnramifiedAt π x} := hy
    obtain ⟨v, ⟨D, rfl⟩, hyD, hDsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyR hWopen
    have hyD' : D ∉ (y : PrimeSpectrum (MvPolynomial I ℂ)).asIdeal := hyD
    refine ⟨D, hDsub, fun heval0 => hyD' ?_⟩
    rw [hcomap, Ideal.mem_comap, Ideal.mem_bot]
    exact heval0
  · rintro ⟨D, hDsub, hDx⟩ hy'
    -- `eval x D ≠ 0` puts `y` in the basic open `D`, hence in the complement
    have hyD : (y : PrimeSpectrum (MvPolynomial I ℂ))
        ∈ (PrimeSpectrum.basicOpen D : Set (PrimeSpectrum (MvPolynomial I ℂ))) := by
      have hmem : D ∉ (y : PrimeSpectrum (MvPolynomial I ℂ)).asIdeal := by
        rw [hcomap, Ideal.mem_comap, Ideal.mem_bot]
        exact hDx
      exact hmem
    exact (hDsub hyD) hy'

end HodgeAtoms
