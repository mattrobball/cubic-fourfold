module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_axis_sum
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- The strict-axis sum on a finite dominant model is the generic
length of the other parameter on the strict axis times the model degree. -/
theorem regularSpecialization_strictLength (K : Type) [Field K] {X Y A Z T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [Y.Over (Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [IsLocallyNoetherian A] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p]
    (i : A ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i]
    (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l] (m : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion m]
    (q : Z ⟶ T) [IsFinite q] (sq : IsPullback m q p l) (x : T)
    (g s : Y.functionFieldˣ) (S : Finset X)
    (u : ∀ y : S, (X.presheaf.stalk y.val)ˣ)
    (hu : ∀ y : S, X.ord (p.functionFieldMap g.val) y.val = 0 →
      algebraMap _ X.functionField (u y).val = p.functionFieldMap g.val)
    (hS : ∀ y ∈ S, coheight y = 1)
    (hs : ∀ y : X, X.ord (p.functionFieldMap s.val) y ≠ 0 → y ∈ S)
    (G : Y.presheaf.obj (op ⊤)) (b : ∀ y : Y, Y.presheaf.stalk y)
    (ha : ∀ y, algebraMap _ Y.functionField (Y.presheaf.germ ⊤ y trivial G) = g.val)
    (hb : ∀ y, algebraMap _ Y.functionField (b y) = s.val)
    (hproper : genericPoint Y ∉ Set.range i)
    (hgen : ∀ z ∈ genericPoints A, IsUnit (Y.presheaf.germ ⊤ (i z) trivial G))
    (hopen : ∀ y, IsUnit (Y.presheaf.germ ⊤ y trivial G) → (y ∈ Set.range i ↔ ¬ IsUnit (b y)))
    (hcod : ∀ z ∈ genericPoints A, coheight (i z) = 1)
    (hker : ∀ z ∈ genericPoints A, RingHom.ker (i.stalkMap z).hom = Ideal.span {b (i z)})
    [Fintype (genericPoints A)]
    (pA : A ⟶ Spec (.of K)) [LocallyOfFiniteType pA] (k : ℤ)
    (hdim : ∀ x : A, dimAt[pA] x ≤ k + 1)
    (hreg : Stacks.AlgebraicGeometry.IsRegularSection A.sheaf.obj A.ringCatSheaf.property
      (Stacks.PresheafOfModules.sectionOfTop
        (Stacks.AlgebraicGeometry.Scheme.unitModule A).val ((𝟙 A : A ⟶ A).appTop (i.appTop G))))
    (hA : ∀ η : A, η ∈ genericPoints A → η ∉ Set.range Zs[A, i.appTop G].subschemeι.base)
    [IsLocallyNoetherian Zp[A, 𝟙 A, i.appTop G].subscheme]
    (ζ : Zp[A, 𝟙 A, i.appTop G].subscheme)
    (hζ : dimAt[pA] (Zp[A, 𝟙 A, i.appTop G].subschemeι.base ζ) = k)
    (hx : l x = i (Zp[A, 𝟙 A, i.appTop G].subschemeι ζ)) (h₂ : coheight (l x) = 2) :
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
  intro fibre R D
  let I := {z : A // z ∈ genericPoints A ∧ coheight (i z) = 1 ∧ l x ∈ closure {i z}}
  let inc : I → genericPoints A := fun z => ⟨z.val, z.property.1⟩
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun z : genericPoints A => z.val) h)
  let : Fintype I := Fintype.ofInjective inc inj
  let : ∀ h : I, Fintype {y : X // p y = i h.val} :=
    fun h => (p.finite_preimage_singleton (i h.val)).fintype
  let a := fun y => Y.presheaf.germ ⊤ y trivial G
  have ran := regularSpecialization_strictRange i a b hproper hgen hopen (l x)
  obtain ⟨⟨sel, hsel, hz⟩, ho⟩ := regularSpecialization_strictSelect p (Y ↘ Spec (.of K))
    g s a b ha hb S hS hs (l x) (fun h : I => i h.val) ran
  obtain ⟨e, he, heq, hn, c, hsum, hc⟩ := regularSpecialization_strictZero i pA (i.appTop G)
    k hdim hreg hA ζ hζ
  refine (regularSpecialization_strictAxisSum K p i l m q sq x g s S u hu
    (fun h : I => h.val) Subtype.val_injective (fun h => c (inc h)) sel hsel hz ho ?_).trans ?_
  · intro h
    have h' := h.property.1
    exact regularSpecialization_strictData p i G s g ζ _ hx h₂ h.val h' h.property.2.1
      h.property.2.2 (hA _ h') (e (inc h)) (heq _) _ (hc _).1 (hgen _ h') (ha _) _ (hb _) (hker _ h')
  · rw [hsum]
    refine congrArg (_ * ·) (Fintype.sum_of_injective inc inj _ _ ?_ (fun _ => rfl))
    intro j hj
    refine mul_eq_zero_of_right _ ((hc j).2 ?_)
    rintro ⟨z, hz'⟩
    apply hj
    refine ⟨⟨j.val, j.property, hcod _ j.property, ?_⟩, rfl⟩
    rw [hx, ← hz', ← range_cycleComponentι, ← heq j]
    exact ⟨_, rfl⟩

end HodgeAtoms.Stack
