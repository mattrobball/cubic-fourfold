module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_field_lift
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- For a surjection of schemes, every field-valued point lifts over a field extension whose pullback on global units is injective. -/
theorem exists_torsor_field_lift_unit_test {E B : Scheme.{0}} (π : E ⟶ B)
    [Surjective π] (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ B) :
    ∃ (L : Type) (_ : Field L) (i : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
      (w : Spec (CommRingCat.of L) ⟶ E), w ≫ π = i ≫ v ∧
        Function.Injective (Units.map i.appTop.hom.toMonoidHom) := by
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  obtain ⟨x, hx⟩ := (AlgebraicGeometry.surjective_iff π).mp inferInstance (v pt)
  obtain ⟨W, hW, i, w, hw⟩ := exists_fieldPoint_lift (a := π)
    (IsSpecOfField.ofSpec _ (Field.toIsField K)) v x ⟨pt, hx⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := (IsSpecOfField.iff W).mp hW
  letI := hL.toField
  refine ⟨L, inferInstance, e.inv ≫ i, e.inv ≫ w, by rw [Category.assoc, hw, Category.assoc], ?_⟩
  let f := (e.inv ≫ i).appTop.hom
  have : Nontrivial Γ(Spec L, ⊤) := (Scheme.ΓSpecIso L).hom.hom.domain_nontrivial
  let j := Scheme.ΓSpecIso (CommRingCat.of K)
  have hinj : Function.Injective (f.comp j.inv.hom) := RingHom.injective _
  intro a b hab
  apply Units.ext
  have he : f a.val = f b.val := congrArg Units.val hab
  obtain ⟨a', ha⟩ := (ConcreteCategory.bijective_of_isIso j.inv).2 a.val
  obtain ⟨b', hb⟩ := (ConcreteCategory.bijective_of_isIso j.inv).2 b.val
  rw [← ha, ← hb] at he ⊢
  exact congrArg j.inv (hinj he)

end HodgeAtoms.Stack
