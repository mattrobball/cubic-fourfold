module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.shared_axis
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_divisor

public section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- On the common zero scheme the sum of grouped tame divisors equals
the sum of principal cycles formed directly from the fibre norms. -/
theorem regularSpecialization_groupedCoefficient {K : Type} [Field K] {X Y T Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    [IsNormalScheme X] [IsLocallyNoetherian T] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p] (k : Y ⟶ Spec (.of K)) [LocallyOfFiniteType k]
    (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l]
    (m : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion m] (r : Z ⟶ T) (sq : IsPullback m r p l)
    (f g : Y.functionFieldˣ) (a b : ∀ y : Y, Y.presheaf.stalk y)
    (ha : ∀ y, algebraMap _ Y.functionField (a y) = f.val)
    (hb : ∀ y, algebraMap _ Y.functionField (b y) = g.val)
    (hl : ∀ y, y ∈ Set.range l ↔ ¬ IsUnit (a y) ∧ ¬ IsUnit (b y))
    (S : Finset X) (hS : ∀ x ∈ S, coheight x = 1)
    (hs : ∀ x : X, X.ord (p.functionFieldMap f.val) x ≠ 0 → x ∈ S) :
    let J := {x : S // X.ord (p.functionFieldMap f.val) x.val ≠ 0 ∧
      X.ord (p.functionFieldMap g.val) x.val ≠ 0}
    let I := {t : T // coheight (l t) = 1}
    let V := fun j : J => cycleComponent X j.val.val
    let W := fun i : I => cycleComponent Y (l i.val)
    let F := Units.map p.functionFieldMap.hom.toMonoidHom f
    let G := Units.map p.functionFieldMap.hom.toMonoidHom g
    let t := fun j : J => tameResidue X j.val.val (hS _ j.val.property) F G
    ∃ (_ : Fintype I) (_ : DecidableEq I) (d : ∀ i : I, (T.residueField i.val)ˣ),
      (∀ i : I,
        let B := {z : X // p z = l i.val}
        letI := fun z : B => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
        let s := fun z : B => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
          (tameResidue X z.val (regularSpecialization_normalDivisor p k _ i.property z) F G)
        ∀ [Fintype B], d i = Units.map (l.residueFieldMap i.val).hom.toMonoidHom
          (∏ z : B, Units.map (Algebra.norm (Y.residueField (l i.val)) :
            X.residueField z.val →* Y.residueField (l i.val)) (s z))) ∧
      ∃ (u : ∀ j, V j ⟶ Z) (_ : ∀ j, AlgebraicGeometry.IsClosedImmersion (u j)),
      (∀ j, u j ≫ m = cycleComponentι X j.val.val) ∧
      ∃ (q : J → I) (e : ∀ i, W i ⟶ T) (_ : ∀ i, AlgebraicGeometry.IsClosedImmersion (e i))
        (π : ∀ j, V j ⟶ W (q j)) (_ : ∀ j, IsFinite (π j)) (_ : ∀ j, IsDominant (π j)),
        (∀ i, e i ≫ l = cycleComponentι Y (l i.val)) ∧
        (∀ j, π j ≫ e (q j) = u j ≫ r) ∧
        let N := fun j =>
          letI := (π j).functionFieldMap.hom.toAlgebra
          Units.map (Algebra.norm (W (q j)).functionField :
            (V j).functionField →* (W (q j)).functionField) (t j)
        letI : ∀ i : I, IsLocallyNoetherian (W i) :=
          fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y (l i.val))
        letI : ∀ i : I, IsLocallyNoetherian (cycleComponent T i.val) :=
          fun i => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι T i.val)
        ∀ x : T, (∑ i : I, AlgebraicCycle.map (e i) height height
            (AlgebraicCycle.div (∏ j : {j // q j = i}, (show (W i).functionFieldˣ from j.property ▸ N j.val))) x) =
          ∑ i : I, AlgebraicCycle.map (cycleComponentι T i.val) height height
            (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv i.val).toMonoidHom (d i))) x := by
  classical
  intro J I V W F G t
  obtain ⟨fin, u, cu, hu, q, e, ce, π, hf, hd, he, comm, prod⟩ :=
    regularSpecialization_sharedAxis p k l m r sq f g a b ha hb hl S hS hs
  let fi := Fintype.ofFinite I
  let B := fun i : I => {z : X // p z = l i.val}
  let fb : ∀ i : I, Fintype (B i) := fun i => (p.finite_preimage_singleton (l i.val)).fintype
  let := fun (i : I) (z : B i) =>
    ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
  let s := fun (i : I) (z : B i) => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
    (tameResidue X z.val (regularSpecialization_normalDivisor p k _ i.property z) F G)
  let w := fun i : I => ∏ z : B i, Units.map (Algebra.norm (Y.residueField (l i.val)) :
    X.residueField z.val →* Y.residueField (l i.val)) (s i z)
  let d := fun i : I => Units.map (l.residueFieldMap i.val).hom.toMonoidHom (w i)
  refine ⟨fi, inferInstance, d, ?_, u, cu, hu, q, e, ce, π, hf, hd, he, comm, ?_⟩
  · intro i _ _ inst
    rw [Subsingleton.elim inst (fb i)]
  · intro N x
    apply Finset.sum_congr rfl
    intro i _
    have h := @regularSpecialization_residueDivisor Y T T _ _ l _ (𝟙 T) _ i.val (e i) (ce i) (he i) (w i)
    simp only [Scheme.residueFieldMap_id, Category.comp_id] at h
    rw [prod i]
    exact congrArg (fun c => c x) h

end HodgeAtoms.Stack
