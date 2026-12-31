module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Scheme.Normal

public section
open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

/-- Away from the common zero locus both strict lengths and the
correction vanish. The empty closed subscheme realizes those sums. -/
theorem regularSpecialization_zeroWitness (K : Type) [Field K] :
    ∃ (X Z Y : Scheme.{0})
      (_ : AlgebraicGeometry.IsIntegral X) (_ : IsLocallyNoetherian X) (_ : IsNormalScheme X)
      (_ : X.Over (Spec (.of K))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K)))
      (_ : Z.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Z ↘ Spec (.of K)))
      (_ : Y.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K)))
      (i : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion i)
      (p : Z ⟶ Y) (_ : p.IsOver (Spec (.of K))) (_ : IsFinite p)
      (f g : X.functionFieldˣ) (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
      (hsupp : ∀ y : X,
        (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
      (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
      (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
        algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
      (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
        algebraMap (X.presheaf.stalk y.1) X.functionField (v y).val = g),
      let a := fun y : S => X.ord (f : X.functionField) y.1
      let b := fun y : S => X.ord (g : X.functionField) y.1
      let shared := fun y : S => a y ≠ 0 ∧ b y ≠ 0
      let J := {y : S // shared y}
      let V := fun y : J => cycleComponent X y.val.val
      let t := fun y : J => tameResidue X y.val.val (hS _ y.val.property) f g
      ∃ (j : ∀ y : J, V y ⟶ Z) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (j y)),
        (∀ y, j y ≫ i = cycleComponentι X y.val.val) ∧
        ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (q : J → I)
          (W : I → Scheme.{0}) (_ : ∀ y, AlgebraicGeometry.IsIntegral (W y))
          (_ : ∀ y, IsLocallyNoetherian (W y))
          (e : ∀ y, W y ⟶ Y) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (e y))
          (π : ∀ y, V y ⟶ W (q y)) (_ : ∀ y, IsFinite (π y)) (_ : ∀ y, IsDominant (π y)),
        (∀ y, π y ≫ e (q y) = j y ≫ p) ∧
        let N := fun y : J =>
          letI : Algebra (W (q y)).functionField (V y).functionField :=
            (π y).functionFieldMap.hom.toAlgebra
          Units.map (Algebra.norm (W (q y)).functionField :
            (V y).functionField →* (W (q y)).functionField) (t y)
        let r := fun l (y : {y // q y = l}) =>
          (show (W l).functionFieldˣ from y.property ▸ N y.val)
        let res := fun y : S => Units.map
          ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
        let div := fun (z : Z) (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
          haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
            LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
          AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) (i z)
        ∃ x : Y, (∀ z : Z, p z = x → Order.coheight (i z) = 2) ∧
          let fibre := (p.finite_preimage_singleton x).toFinset
          (0 : ℤ) = (∑ y : S, if a y = 0 then b y *
            ∑ z ∈ fibre, div z y (res y (u y)) * (p.residueDegree z : ℤ) else 0) ∧
          (0 : ℤ) = (∑ y : S, if b y = 0 then a y *
            ∑ z ∈ fibre, div z y (res y (v y)) * (p.residueDegree z : ℤ) else 0) ∧
          (0 : ℚ) = ((
          ∑ l, (AlgebraicCycle.map (e l) height height
              (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ) := by
  let X := Spec (CommRingCat.of K)
  let Z : Scheme.{0} := ∅
  let i : Z ⟶ X := Scheme.emptyTo X
  let : X.Over X := ⟨𝟙 _⟩
  let : Z.Over X := ⟨i⟩
  have : LocallyOfFiniteType (X ↘ X) := inferInstanceAs (LocallyOfFiniteType (𝟙 X))
  have : LocallyOfFiniteType (Z ↘ X) := inferInstanceAs (LocallyOfFiniteType i)
  have : i.IsOver X := ⟨Category.comp_id i⟩
  let S : Finset X := ∅
  have hS : ∀ y ∈ S, coheight y = 1 := by simp [S]
  have hs : ∀ y : X, (X.ord 1 y ≠ 0 ∨ X.ord 1 y ≠ 0) → y ∈ S := by simp
  let u : ∀ y : S, (X.presheaf.stalk y.val)ˣ := fun _ => 1
  have hu : ∀ y : S, X.ord 1 y.val = 0 →
      algebraMap (X.presheaf.stalk y.val) X.functionField (u y).val = 1 := by simp [u]
  refine ⟨X,Z,X,inferInstance,inferInstance,inferInstance,‹X.Over X›,inferInstance,
    ‹Z.Over X›,inferInstance,‹X.Over X›,inferInstance,i,inferInstance,i,
    inferInstance,inferInstance,1,1,S,hS,hs,u,u,hu,hu,?_⟩
  have hem : IsEmpty ↥S := ⟨fun y => Finset.notMem_empty _ y.property⟩
  refine ⟨fun y => False.elim (hem.false y.val), fun y => False.elim (hem.false y.val),
    fun y => False.elim (hem.false y.val), ?_⟩
  refine ⟨Empty, inferInstance, inferInstance, fun y => False.elim (hem.false y.val),
    fun _ => X, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 𝟙 X, fun _ => inferInstance, fun y => False.elim (hem.false y.val),
    fun y => False.elim (hem.false y.val), fun y => False.elim (hem.false y.val),
    fun y => False.elim (hem.false y.val), ?_⟩
  exact ⟨Classical.arbitrary X, fun z => False.elim (isEmptyElim z), by simp⟩

end HodgeAtoms.Stack
