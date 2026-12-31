module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.quotient_length
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Birationality
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

/-- When the strict axis is an extended Rees algebra, the normalization
sum is the length on its associated graded cone. -/
theorem regularSpecialization_extendedLength (K : Type) [Field K] {X Z T : Scheme.{0}}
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
    (d : Spec D) (_ : d ∈ genericPoints (Spec D))
    (_ : l x = i (Spec.map ψ d)) (_ : coheight (l x) = 2),
    let fibre := (q.finite_preimage_singleton x).toFinset
    let R := fun y : S => Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (X.residue y.val).hom.toMonoidHom) (u y)
    let div := fun (y : S) (z : Z) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
      AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (R y)) (m z)
    (∑ y : S, if X.ord (p.functionFieldMap g.val) y.val = 0 then
      X.ord (p.functionFieldMap s.val) y.val * ∑ z ∈ fibre, div y z * (q.residueDegree z : ℤ)
      else 0) =
        genericComponentLengthCycle (Spec D) d := by
  intro D ψ Y i G H p fp dp bir noeth l cl m cm q fq sq x g s S u hu hS hs hg hs' d hd hx h₂
  have deg : p.toRationalMap.topologicalDegree = 1 := by
    have := bir.2 (genericPoint X) (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    rw [Scheme.RationalMap.topologicalDegree_eq_one_iff_isIso,
      Scheme.Hom.functionFieldMap_toRationalMap, ← Scheme.Hom.stalkCongr_hom_stalkMap_genericPoint]
    infer_instance
  have := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective φ surj
  have := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective ψ
    (Ideal.extendedReesAlgebra.toAssociatedGraded_surjective I)
  have := isNoetherianRing_of_surjective _ _ φ.hom surj
  have reg : φ a ∈ nonZeroDivisors I.extendedReesAlgebra := by
    rw [ha]
    have cancel (y : I.extendedReesAlgebra) (hy : y * Ideal.extendedReesAlgebra.tInv I = 0) :
        y = 0 := by
      apply Subtype.ext
      have h := congrArg (fun t : I.extendedReesAlgebra => (t : LaurentPolynomial R)) hy
      simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, Ideal.extendedReesAlgebra.coe_tInv] at h
      exact (LaurentPolynomial.isUnit_T (-1 : ℤ)).mem_nonZeroDivisors.2 _ h
    exact mem_nonZeroDivisors_iff.mpr ⟨fun y h => cancel y ((mul_comm _ _).trans h), cancel⟩
  have hk : RingHom.ker ψ.hom = Ideal.span {φ a} := by
    rw [ha]
    exact Ideal.extendedReesAlgebra.ker_toAssociatedGraded I
  have eq := regularSpecialization_quotientLength K φ surj a b hb hb' reg ht ψ hk p l m q sq
    x g s S u hu hS hs hg hs' d hd hx h₂
  rw [deg, Nat.cast_one, one_mul] at eq
  exact eq

end HodgeAtoms.Stack
