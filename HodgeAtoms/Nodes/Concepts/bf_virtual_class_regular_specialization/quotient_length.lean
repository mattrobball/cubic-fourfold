module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_length
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_zero
import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
import StacksFrontier.FieldTheory.InseparableDegreeTensorLength

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

/-- On a quotient presentation of the strict intersection, the
normalization sum computes the length at the corresponding cone point. -/
theorem regularSpecialization_quotientLength (K : Type) [Field K] {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {B C : CommRingCat.{0}} [IsNoetherianRing B] [IsNoetherianRing C]
    [AlgebraicGeometry.IsIntegral (Spec B)] [IsLocallyNoetherian (Spec B)]
    [(Spec B).Over (Spec (.of K))] [LocallyOfFiniteType (Spec B ↘ Spec (.of K))]
    (φ : B ⟶ C) [AlgebraicGeometry.IsClosedImmersion (Spec.map φ)] (surj : Function.Surjective φ.hom)
    (a b : B) (hb : φ b = 0) (hb' : b ∈ nonZeroDivisors B) (ha : φ a ∈ nonZeroDivisors C)
    (ht : ∀ f : B, φ f = 0 → ∃ n : ℕ, a ^ n * f ∈ Ideal.span {b})
    {D : CommRingCat.{0}} [IsLocallyNoetherian (Spec D)]
    (ψ : C ⟶ D) [AlgebraicGeometry.IsClosedImmersion (Spec.map ψ)]
    (hk : RingHom.ker ψ.hom = Ideal.span {φ a}) :
    let Y := Spec B
    let i := Spec.map φ
    let G := (Scheme.ΓSpecIso B).inv a
    let H := (Scheme.ΓSpecIso B).inv b
    ∀ (p : X ⟶ Y) [IsFinite p] [IsDominant p]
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
      else 0) = (p.toRationalMap.topologicalDegree : ℤ) *
        genericComponentLengthCycle (Spec D) d := by
  intro Y i G H p fp dp l cl m cm q fq sq x g s S u hu hS hs hg hs' d hd hx h₂
  let A := Spec C
  obtain ⟨e, he⟩ := regularSpecialization_axisZero φ ψ a hk
  let j := (Stacks.Chow.pullbackZeroScheme (𝟙 A)
    (Stacks.AlgebraicGeometry.Scheme.unitModule A) (i.appTop G)).subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ i)
  have hx' : l x = i (j (e.hom d)) :=
    hx.trans (congrArg i (congrArg (fun f : Spec D ⟶ A => f d) he.symm))
  refine (regularSpecialization_affineLength K φ surj a b hb hb' ha ht p l m q sq
    x g s S u hu hS hs hg hs' (e.hom d) hx' h₂).trans ?_
  have hd' := (Stacks.mem_genericPoints_iff_of_isOpenEmbedding e.hom.isOpenEmbedding d).mpr hd
  rw [genericComponentLengthCycle_apply _ _ hd', genericComponentLengthCycle_apply _ _ hd,
    Stacks.Module.length_self_eq_of_ringEquiv (asIso (e.hom.stalkMap d)).commRingCatIsoToRingEquiv]

end HodgeAtoms.Stack
