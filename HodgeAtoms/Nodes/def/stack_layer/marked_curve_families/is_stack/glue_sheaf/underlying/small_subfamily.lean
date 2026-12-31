module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe u v

/-- **A small subfamily of an fppf covering still covers.** Any fppf covering sieve of a
scheme `T` in `Scheme.{u}` contains a subfamily indexed by a type in `Type u` whose generated
sieve is still an fppf covering sieve. This is the smallness that keeps the glueing
construction for `fppfPresheafDescentGlue` in `Type u`, following the argument of TauCeti
`GrothendieckTopology.pseudofunctorOver.GlueSection`
(`TauCeti/CategoryTheory/Sites/Descent/PseudofunctorSheafOver.lean`) and Stacks Project
Lemma 7.26.4 (Tag 04TR) on such a small subfamily. -/
@[blueprint "fppf_presheaf_descent_glue_small_subfamily"]
theorem fppfExistsSmallSubfamily {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T) (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T) :
    ∃ (K : Type u) (ε : K → ι),
      Sieve.ofArrows (fun k => U (ε k)) (fun k => f (ε k)) ∈ Scheme.fppfTopology T := by
  haveI : Scheme.fppfPrecoverage.HasIsos :=
    { mem_coverings_of_isIso := fun f => Scheme.Hom.singleton_mem_fppfPrecoverage f }
  haveI : Scheme.fppfPrecoverage.HasPullbacks :=
    { hasPullbacks_of_mem := fun _ _ => inferInstance }
  obtain ⟨R, hR, hle⟩ :=
    (Scheme.fppfPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hcover
  have hRj : R ∈ Scheme.jointlySurjectivePrecoverage T := hR.1
  have hRP : ∀ ⦃Y : Scheme.{u}⦄ ⦃g : Y ⟶ T⦄, R g →
      (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation) g := hR.2
  rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff] at hRj
  choose Y g hg hx using hRj
  have hfac : ∀ x : Scheme.forget.obj T, ∃ (i : ι) (a : Y x ⟶ U i), g x = a ≫ f i := by
    intro x
    exact (Sieve.mem_ofArrows_iff U f (g x)).mp (hle (Y x) (g x) (hg x))
  choose ε a hga using hfac
  refine ⟨Scheme.forget.obj T, ε, ?_⟩
  apply Scheme.fppfPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mpr
  refine ⟨Presieve.ofArrows Y g, ?_, ?_⟩
  · show Presieve.ofArrows Y g ∈ Scheme.precoverage _ T
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x => ⟨x, ?_⟩, fun x => hRP (hg x)⟩
    simpa [Scheme.forget_map'] using hx x
  · intro W b hb
    obtain ⟨x⟩ := hb
    rw [Sieve.mem_ofArrows_iff]
    exact ⟨x, a x, hga x⟩

end HodgeAtoms.Stack
