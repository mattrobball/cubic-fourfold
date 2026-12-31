module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.shared_lift

public section

open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- The common part of the normalized boundary is indexed by ambient
divisors inside the common zero scheme. Its grouped rational functions
are the residue norms over the corresponding normalization fibres. -/
theorem regularSpecialization_sharedAxis {K : Type} [Field K] {X Y T Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    [IsNormalScheme X]
    (p : X ⟶ Y) [IsFinite p] [IsDominant p] (k : Y ⟶ Spec (.of K)) [LocallyOfFiniteType k]
    (l : T ⟶ Y) [IsClosedImmersion l]
    (m : Z ⟶ X) [IsClosedImmersion m] (r : Z ⟶ T) (sq : IsPullback m r p l)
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
    Finite I ∧ ∃ (u : ∀ j, V j ⟶ Z) (_ : ∀ j, IsClosedImmersion (u j)),
      (∀ j, u j ≫ m = cycleComponentι X j.val.val) ∧
      ∃ (q : J → I) (e : ∀ i, W i ⟶ T) (_ : ∀ i, IsClosedImmersion (e i))
        (π : ∀ j, V j ⟶ W (q j)) (_ : ∀ j, IsFinite (π j)) (_ : ∀ j, IsDominant (π j)),
        (∀ i, e i ≫ l = cycleComponentι Y (l i.val)) ∧
        (∀ j, π j ≫ e (q j) = u j ≫ r) ∧
        let N := fun j =>
          letI := (π j).functionFieldMap.hom.toAlgebra
          Units.map (Algebra.norm (W (q j)).functionField :
            (V j).functionField →* (W (q j)).functionField) (t j)
        ∀ [DecidableEq I] (i : I),
          let B := {z : X // p z = l i.val}
          letI := fun z : B => ((Y.residueFieldCongr z.property).inv ≫ p.residueFieldMap z.val).hom.toAlgebra
          let s := fun z : B => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
            (tameResidue X z.val (regularSpecialization_normalDivisor p k _ i.property z) F G)
          ∀ [Fintype B],
          (∏ j : {j // q j = i}, (show (W i).functionFieldˣ from j.property ▸ N j.val)) =
            Units.map (cycleComponentFunctionFieldEquiv (l i.val)).toMonoidHom
              (∏ z : B, Units.map (Algebra.norm (Y.residueField (l i.val)) :
                X.residueField z.val →* Y.residueField (l i.val)) (s z)) := by
  classical
  intro J I V W F G t
  obtain ⟨fin, q, hq, full⟩ := regularSpecialization_sharedFibre p k l f g a b ha hb hl S hS hs
  let x : J → X := fun j => j.val.val
  have inj : Function.Injective x := fun _ _ h => Subtype.ext (Subtype.ext h)
  let decI : DecidableEq I := inferInstance
  obtain ⟨π, hf, hd, hπ, prod⟩ := regularSpecialization_sharedProduct p x
    (fun i : I => l i.val) q inj hq full t
  obtain ⟨e, ce, he, u, cu, hu, comm⟩ :=
    regularSpecialization_sharedLift sq x (fun i : I => i.val) q π hπ
  refine ⟨fin, u, cu, hu, q, e, ce, π, hf, hd, he, comm, ?_⟩
  intro N dec i B s inst
  have hd' : dec = decI := Subsingleton.elim _ _
  subst dec
  exact prod i s (fun _ _ => rfl)

end HodgeAtoms.Stack
