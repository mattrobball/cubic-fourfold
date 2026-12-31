module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricEvaluationSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.polynomial_chart_stalk_kernel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- At a smooth point of a closed rational fibre over a smooth curve, the
total stalk is a domain and a uniformizer of the base remains prime. -/
@[blueprint "HodgeAtoms.Stack.smoothFibreParameterPrime"]
theorem smoothFibreParameterPrime {K : Type u} [Field K] {B Z : Scheme.{u}}
    (f : B ⟶ Spec (.of K)) [Smooth f] (π : Z ⟶ B) [Flat π] [LocallyOfFinitePresentation π]
    (s : Spec (.of K) ⟶ B) [IsClosedImmersion s] (y : ↥(pullback π s))
    (hy : y ∈ (pullback.snd π s).smoothLocus) :
    let x := pullback.fst π s y
    x ∈ π.smoothLocus ∧ IsDomain (Z.presheaf.stalk x) ∧
      ∀ {V : B.Opens} (b : Γ(B, V)) {p : B} (hp : p ∈ V) (_ : π x = p)
        [IsDomain (B.presheaf.stalk p)] [IsDiscreteValuationRing (B.presheaf.stalk p)]
        (_ : Irreducible (B.presheaf.germ V p hp b)) {W : Z.Opens}
        (hw : W ≤ π ⁻¹ᵁ V) (hx : x ∈ W),
        Prime (Z.presheaf.germ W x hx (π.appLE V W hw b)) := by
  intro x
  have hs : x ∈ π.smoothLocus := by
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback π s) (.inl inferInstance)] at hy
    exact hy
  have dom {X : Scheme.{u}} (U : X.Opens) (a : X) (ha : a ∈ U)
      (g : U.toScheme ⟶ Spec (.of K)) [Smooth g] : IsDomain (X.presheaf.stalk a) := by
    have := isDomain_stalk_of_smooth g ⟨a, ha⟩
    let e := (U.stalkIso ⟨a, ha⟩).commRingCatIsoToRingEquiv
    exact Function.Injective.isDomain e.symm e.symm.injective
  refine ⟨hs, dom _ x hs ((π.smoothLocus.ι ≫ π) ≫ f), ?_⟩
  intro V b p hp he hdom hdvr hb W hw hx
  subst p
  let := (π.stalkMap x).hom.toAlgebra
  have : Module.Flat (B.presheaf.stalk (π x)) (Z.presheaf.stalk x) := Flat.stalkMap π x
  have hn := (IsSMulRegular.of_ne_zero (M := B.presheaf.stalk (π x)) hb.ne_zero).of_flat
    (S := Z.presheaf.stalk x)
  have hne : algebraMap (B.presheaf.stalk (π x)) (Z.presheaf.stalk x)
      (B.presheaf.germ V (π x) hp b) ≠ 0 := by
    intro h
    rw [h] at hn
    exact IsSMulRegular.not_zero hn
  have hd : IsDomain ((pullback π s).presheaf.stalk y) :=
    dom _ y hy ((pullback.snd π s).smoothLocus.ι ≫ pullback.snd π s)
  have hk := (polynomialChartStalkKernel π s (𝟙 _) y
    (ConcreteCategory.bijective_of_isIso _)).2
  erw [hb.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hk
  erw [← Stacks.AlgebraicGeometry.germ_stalkMap_appLE_apply π hw hx b]
  apply (Ideal.span_singleton_prime hne).mp
  exact hk ▸ RingHom.ker_isPrime _

end HodgeAtoms.Stack
