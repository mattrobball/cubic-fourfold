module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_order
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_open
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Off the iterated cone every strict branch misses the point or
has zero contribution. No genericity of the point is needed. -/
theorem regularSpecialization_axisOff {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {B C D : CommRingCat.{0}} [AlgebraicGeometry.IsIntegral (Spec B)]
    (φ : B ⟶ C) [IsClosedImmersion (Spec.map φ)] (surj : Function.Surjective φ.hom)
    (a b : B) (hb : φ b = 0)
    (ht : ∀ f : B, φ f = 0 → ∃ n : ℕ, a ^ n * f ∈ Ideal.span {b})
    (ψ : C ⟶ D) (surj' : Function.Surjective ψ.hom)
    (hk : RingHom.ker ψ.hom = Ideal.span {φ a}) :
    let Y := Spec B
    let i := Spec.map φ
    let G := (Scheme.ΓSpecIso B).inv a
    let H := (Scheme.ΓSpecIso B).inv b
    ∀ (p : X ⟶ Y) [IsDominant p]
    (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (m : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion m]
    (q : Z ⟶ T) [IsFinite q] (_ : IsPullback m q p l) (x : T)
    (g s : Y.functionFieldˣ) (S : Finset X)
    (u : ∀ y : S, (X.presheaf.stalk y.val)ˣ)
    (_ : ∀ y ∈ S, coheight y = 1)
    (_ : g.val = Y.germToFunctionField ⊤ G)
    (_ : s.val = Y.germToFunctionField ⊤ H)
    (_ : a ∈ (l x).asIdeal) (_ : l x ∉ Set.range (Spec.map ψ ≫ i)),
    let fibre := (q.finite_preimage_singleton x).toFinset
    let R := fun y : S => Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (X.residue y.val).hom.toMonoidHom) (u y)
    let div := fun (y : S) (z : Z) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
      AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (R y)) (m z)
    (∑ y : S, if X.ord (p.functionFieldMap g.val) y.val = 0 then
      X.ord (p.functionFieldMap s.val) y.val * ∑ z ∈ fibre, div y z * (q.residueDegree z : ℤ)
      else 0) = 0 := by
  intro Y i G H p dp l cl m cm q fq sq x g s S u hS hg hs ha hoff fibre R div
  have miss : l x ∉ Set.range i := by
    rintro ⟨w, hw⟩
    rw [← hw] at ha
    have hm : w ∈ Set.range (PrimeSpectrum.comap ψ.hom) := by
      rw [range_comap_of_surjective D ψ.hom surj']
      change RingHom.ker ψ.hom ≤ w.asIdeal
      rw [hk, Ideal.span_singleton_le_iff_mem]
      exact ha
    obtain ⟨d, hd⟩ := hm
    exact hoff ⟨d, (congrArg i hd).trans hw⟩
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · by_cases h' : X.ord (p.functionFieldMap s.val) y.val = 0
    · rw [h', zero_mul]
    have hu := (regularSpecialization_normalOrder p y.val (hS _ y.property) g _
      ((Y.algebraMap_germ_eq_germToFunctionField (x := p y.val) trivial G).trans hg.symm)).mp h
    have hn := mt (regularSpecialization_normalOrder p y.val (hS _ y.property) s _
      ((Y.algebraMap_germ_eq_germToFunctionField (x := p y.val) trivial H).trans hs.symm)).mpr h'
    have hm := (regularSpecialization_axisOpen φ surj a b hb ht (p y.val) hu).mpr hn
    have hcl := closure_minimal (Set.singleton_subset_iff.mpr hm) i.isClosedEmbedding.isClosed_range
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => mul_eq_zero_of_left ?_ _)
    have hx : q z = x := (Set.Finite.mem_toFinset _).mp hz
    apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
    rintro ⟨w, hw⟩
    apply miss
    apply hcl
    have hmem : m z ∈ closure {y.val} := by
      rw [← range_cycleComponentι]
      exact ⟨w, hw⟩
    rw [← hx, ← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
    exact ((specializes_iff_mem_closure.mpr hmem).map p.continuous).mem_closure
  · rfl

end HodgeAtoms.Stack
