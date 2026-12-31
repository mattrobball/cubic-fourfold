module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_length
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_regular
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_generic
import TauCeti.Topology.Sober

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- A saturated affine quotient with regular surviving parameter computes
the strict contribution by the length of its parameter zero scheme. -/
theorem regularSpecialization_affineLength (K : Type) [Field K] {X Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    {B C : CommRingCat.{0}} [IsNoetherianRing B] [IsNoetherianRing C]
    [AlgebraicGeometry.IsIntegral (Spec B)] [IsLocallyNoetherian (Spec B)]
    [(Spec B).Over (Spec (.of K))] [LocallyOfFiniteType (Spec B ↘ Spec (.of K))]
    (φ : B ⟶ C) [AlgebraicGeometry.IsClosedImmersion (Spec.map φ)] (surj : Function.Surjective φ.hom)
    (a b : B) (hb : φ b = 0) (hb' : b ∈ nonZeroDivisors B) (ha : φ a ∈ nonZeroDivisors C)
    (ht : ∀ f : B, φ f = 0 → ∃ n : ℕ, a ^ n * f ∈ Ideal.span {b}) :
    let Y := Spec B
    let A := Spec C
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
    [IsLocallyNoetherian Zp[A, 𝟙 A, i.appTop G].subscheme]
    (ζ : Zp[A, 𝟙 A, i.appTop G].subscheme)
    (_ : l x = i (Zp[A, 𝟙 A, i.appTop G].subschemeι ζ)) (_ : coheight (l x) = 2),
    let fibre := (q.finite_preimage_singleton x).toFinset
    let R := fun y : S => Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
      (X.residue y.val).hom.toMonoidHom) (u y)
    let D := fun (y : S) (z : Z) =>
      haveI : IsLocallyNoetherian (cycleComponent X y.val) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.val)
      AlgebraicCycle.map (cycleComponentι X y.val) height height (AlgebraicCycle.div (R y)) (m z)
    (∑ y : S, if X.ord (p.functionFieldMap g.val) y.val = 0 then
      X.ord (p.functionFieldMap s.val) y.val * ∑ z ∈ fibre, D y z * (q.residueDegree z : ℤ)
      else 0) = (p.toRationalMap.topologicalDegree : ℤ) *
        genericComponentLengthCycle Zp[A, 𝟙 A, i.appTop G].subscheme ζ := by
  classical
  intro Y A i G H p fp dp l cl m cm q fq sq x g s S u hu hS hs hg hs' noeth ζ hx h₂
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have gen := regularSpecialization_axisGeneric φ surj a b hb hb' ha ht
  have proper : genericPoint Y ∉ Set.range i := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ genericPoints A := by
      apply TauCeti.mem_genericPoints_iff.mpr
      intro w hw
      apply i.isClosedEmbedding.injective
      rw [hz]
      have h := hw.map i.continuous
      rw [hz] at h
      exact (Specializes.antisymm h (genericPoint_specializes _)).eq
    have hc : coheight (i z) = 1 := (gen z hz').2
    have hm : IsMax (genericPoint Y) := fun t _ => genericPoint_specializes t
    rw [hz, coheight_eq_zero.mpr hm] at hc
    exact zero_ne_one hc
  have hreg : i.appTop G ∈ nonZeroDivisors (A.presheaf.obj (op ⊤)) := by
    have he : i.appTop G = (Scheme.ΓSpecIso C).inv (φ a) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a).symm
    rw [he, ← MulEquivClass.map_nonZeroDivisors (Scheme.ΓSpecIso C).symm.commRingCatIsoToRingEquiv]
    exact ⟨φ a, ha, rfl⟩
  obtain ⟨reg, avoid⟩ := regularSpecialization_axisRegular A (i.appTop G) hreg
  let : Fintype (irreducibleComponents A) := NoetherianSpace.finite_irreducibleComponents.fintype
  let : Fintype (genericPoints A) := Fintype.ofEquiv (irreducibleComponents A)
    genericPoints.equiv.symm
  have hdim := regularSpecialization_axisDimension (Stacks.Chow.fieldChowSituation K)
    (Y ↘ Spec (.of K)) i proper _ (hx ▸ h₂)
  refine regularSpecialization_strictLength K p i l m q sq x g s S u hu hS hs G
    (fun y => Y.presheaf.germ ⊤ y trivial H) ?_ ?_ proper (fun z hz => (gen z hz).1)
    (regularSpecialization_axisOpen φ surj a b hb ht) (fun z hz => (gen z hz).2)
    (fun z hz => regularSpecialization_axisKernel φ a b hb ht z (gen z hz).1)
    (i ≫ (Y ↘ Spec (.of K))) _ hdim reg avoid ζ rfl hx h₂
  · exact fun y => (Y.algebraMap_germ_eq_germToFunctionField (x := y) trivial G).trans hg.symm
  · exact fun y => (Y.algebraMap_germ_eq_germToFunctionField (x := y) trivial H).trans hs'.symm

end HodgeAtoms.Stack
