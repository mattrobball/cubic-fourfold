module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FlatFamilyReflection
import StacksFrontier.AlgebraicGeometry.WeilCohomology.ChernClasses.SplittingPrinciple
import StacksFrontier.Cotangent.Triangle.DifferentialSequence

public section

open CategoryTheory AlgebraicGeometry Limits

universe u
namespace HodgeAtoms.Stack

/-- Short exactness of module sheaves descends along a jointly surjective flat family. -/
@[blueprint "cotangent_smooth_exact_flat_family"]
theorem shortExact_of_flat_family {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S)
    (hsurj : ∀ s : S, ∃ i, ∃ x : X i, (f i).base x = s) [∀ i, Flat (f i)]
    {A B C : S.Modules} (φ : A ⟶ B) (ψ : B ⟶ C)
    (h : ∀ i, ∃ w : (Scheme.Modules.pullback (f i)).map φ ≫
        (Scheme.Modules.pullback (f i)).map ψ = 0,
      (ShortComplex.mk _ _ w).ShortExact) :
    ∃ w : φ ≫ ψ = 0, (ShortComplex.mk φ ψ w).ShortExact := by
  have w : φ ≫ ψ = 0 := by
    apply hom_ext_of_flat_family_addCompose f hsurj
    intro i
    obtain ⟨wi, -⟩ := h i
    rw [Functor.map_comp, wi, Functor.map_zero]
  have hlim : ∀ i, PreservesFiniteLimits (Scheme.Modules.pullback (f i)) := fun i =>
    Stacks.AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat (f i)
  have hepi : Epi ψ := Stacks.Descent.epi_of_forall_epi_pullback f hsurj ψ fun i => by
    obtain ⟨wi, hi⟩ := h i
    exact hi.epi_g
  have hmono : Mono φ := by
    apply Preadditive.mono_of_kernel_zero
    apply hom_ext_of_flat_family_addCompose f hsurj
    intro i
    obtain ⟨wi, hi⟩ := h i
    have : Mono ((Scheme.Modules.pullback (f i)).map φ) := hi.mono_f
    apply (cancel_mono ((Scheme.Modules.pullback (f i)).map φ)).mp
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero, Functor.map_zero, zero_comp]
  refine ⟨w, { exact := ?_, mono_f := hmono, epi_g := hepi }⟩
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Stacks.Descent.isZero_of_forall_isZero_pullback f hsurj _ fun i => ?_
  obtain ⟨wi, hi⟩ := h i
  have := hlim i
  exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 hi.exact)
    ((ShortComplex.mk φ ψ w).mapHomologyIso (Scheme.Modules.pullback (f i))).symm

end HodgeAtoms.Stack
