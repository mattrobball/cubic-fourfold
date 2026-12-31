module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.extended_length
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_off
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_generic

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

/-- At every point of ambient codimension two on the common fibre
the strict contribution is zero off the iterated cone and otherwise
is the length at a generic point of that cone. -/
theorem regularSpecialization_coneLength (K : Type) [Field K] {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {B : CommRingCat.{0}} [IsNoetherianRing B]
    [AlgebraicGeometry.IsIntegral (Spec B)] [IsLocallyNoetherian (Spec B)]
    [(Spec B).Over (Spec (.of K))] [LocallyOfFiniteType (Spec B ↘ Spec (.of K))]
    {R : Type} [CommRing R] (I : Ideal R)
    (φ : B ⟶ CommRingCat.of I.extendedReesAlgebra) (surj : Function.Surjective φ.hom)
    (a b : B) (hb : φ b = 0) (hb' : b ∈ nonZeroDivisors B)
    (ha : φ a = Ideal.extendedReesAlgebra.tInv I)
    (ht : ∀ f : B, φ f = 0 → ∃ n : ℕ, a ^ n * f ∈ Ideal.span {b}) :
    let D := CommRingCat.of I.AssociatedGraded
    let ψ := CommRingCat.ofHom (Ideal.extendedReesAlgebra.toAssociatedGraded I).toRingHom
    let Y := Spec B
    let i := Spec.map φ
    let G := (Scheme.ΓSpecIso B).inv a
    let H := (Scheme.ΓSpecIso B).inv b
    ∀ (p : X ⟶ Y) [IsFinite p] [IsDominant p] (_ : Stacks.AlgebraicGeometry.IsBirational p) [IsLocallyNoetherian (Spec D)]
    (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (m : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion m]
    (q : Z ⟶ T) [IsFinite q] (_ : IsPullback m q p l) (x : T)
    (g s : Y.functionFieldˣ) (S : Finset X)
    (u : ∀ y : S, (X.presheaf.stalk y.val)ˣ)
    (_ : ∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
      algebraMap _ X.functionField (u y).val = p.functionFieldMap g.val)
    (_ : ∀ y ∈ S, coheight y = 1)
    (_ : ∀ y : X, X.ord (p.functionFieldMap s.val) y ≠ 0 → y ∈ S)
    (_ : g.val = Y.germToFunctionField ⊤ G)
    (_ : s.val = Y.germToFunctionField ⊤ H)
    (_ : a ∈ (l x).asIdeal) (_ : coheight (l x) = 2),
    let fibre := (q.finite_preimage_singleton x).toFinset
    let R := fun y : S => Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (X.residue y.val).hom.toMonoidHom) (u y)
    let div := fun (y : S) (z : Z) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
      AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (R y)) (m z)
    let val := (∑ y : S, if X.ord (p.functionFieldMap g.val) y.val = 0 then
      X.ord (p.functionFieldMap s.val) y.val * ∑ z ∈ fibre, div y z * (q.residueDegree z : ℤ)
      else 0)
    (l x ∉ Set.range (Spec.map ψ ≫ i) ∧ val = 0) ∨
    ∃ d : Spec D, d ∈ genericPoints (Spec D) ∧ i (Spec.map ψ d) = l x ∧
      val = genericComponentLengthCycle (Spec D) d := by
  intro D ψ Y i G H p fp dp bir noeth l cl m cm q fq sq x g s S u hu hS hs hg hs' hax h₂
  have := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective φ surj
  have surj' : Function.Surjective ψ.hom := Ideal.extendedReesAlgebra.toAssociatedGraded_surjective I
  have := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective ψ surj'
  have hk : RingHom.ker ψ.hom = Ideal.span {φ a} := by
    rw [ha]
    exact Ideal.extendedReesAlgebra.ker_toAssociatedGraded I
  by_cases h : l x ∈ Set.range (Spec.map ψ ≫ i)
  · obtain ⟨d, hd⟩ := h
    change i (Spec.map ψ d) = l x at hd
    have reg : φ a ∈ nonZeroDivisors I.extendedReesAlgebra := by
      rw [ha]
      refine mem_nonZeroDivisors_of_injective (f := I.extendedReesAlgebra.val)
        Subtype.val_injective ?_
      change ((Ideal.extendedReesAlgebra.tInv I : I.extendedReesAlgebra) : LaurentPolynomial R) ∈ nonZeroDivisors (LaurentPolynomial R)
      rw [Ideal.extendedReesAlgebra.coe_tInv]
      exact (LaurentPolynomial.isUnit_T (-1 : ℤ)).mem_nonZeroDivisors
    have kill : ψ (φ a) = 0 := RingHom.mem_ker.mp (by rw [hk]; exact Ideal.mem_span_singleton_self _)
    have gen := regularSpecialization_coneGeneric φ surj a b hb hb' reg ht ψ kill d
      ((congrArg coheight hd).trans h₂)
    exact Or.inr ⟨d, gen, hd, regularSpecialization_extendedLength K I φ surj a b hb hb' ha ht
      p bir l m q sq x g s S u hu hS hs hg hs' d gen hd.symm h₂⟩
  · exact Or.inl ⟨h, regularSpecialization_axisOff φ surj a b hb ht ψ surj' hk p l m q sq x
      g s S u hS hg hs' hax h⟩

end HodgeAtoms.Stack
