module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_saturation
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
set_option backward.isDefEq.respectTransparency false in
/-- A single field lifting property supplies saturation and smooth overlaps. -/
theorem regularSpecialization_coverAtlas {K : Type} [Field K]
    {N : StackInGroupoids.{0}} {d : ℕ} {M : Type*} (A : M → DoubleDeformationChart K N d) :
    let U := fun m => (A m).U
    let V := fun m => (A m).V
    let τ := fun m => (A m).τ
    let q := fun m => (A m).q
    let B := fun m => CommRingCat.of (doubleExtRees (A m).I (A m).J)
    let u : ∀ m, B m := fun m => doubleExtRees.u (A m).I (A m).J
    let v : ∀ m, B m := fun m => doubleExtRees.v (A m).I (A m).J
    let T := fun m => Spec (.of (B m ⧸ Ideal.span {u m, v m}))
    let l : ∀ m, T m ⟶ Spec (B m) := fun m =>
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {u m, v m})))
    let t : ∀ m, T m ⟶ V m := fun m => (A m).t
    let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
      ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ V n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ q n)) →
      ∃ (F : Type) (_ : Field F) (r : Spec (.of F) ⟶ Spec (.of L))
        (c : Spec (.of F) ⟶ T n), c ≫ t n = r ≫ b ∧
        ∀ b' : Spec (.of L) ⟶ T n, b' ≫ t n = b →
      ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
        (f : B m ⟶ P) (g : B n ⟶ P),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u m) = g (u n) ∧ f (v m) = g (v n) ∧
        ∃ c : Spec (.of F) ⟶ Spec P,
          c ≫ Spec.map f = r ≫ a ≫ l m ∧ c ≫ Spec.map g = r ≫ b' ≫ l n) →
    ∃ Z : StackPoints N → Prop,
      (∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (τ m) (q m x))) ∧
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ T n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ t n ≫ q n)) →
      ∃ (P : CommRingCat.{0}) (_ : IsDomain P) (p : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType p)
        (f : B m ⟶ P) (g : B n ⟶ P),
        Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u m) = g (u n) ∧ f (v m) = g (v n) ∧
        ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L)) (c : Spec (.of L') ⟶ Spec P),
          c ≫ Spec.map f = r ≫ a ≫ l m ∧ c ≫ Spec.map g = r ≫ b ≫ l n) := by
  intro U V τ q B u v T l t obj lift
  obtain ⟨Z,hZ⟩ := regularSpecialization_pointSaturation N V T t
    (fun m => (schemeStackMap (q m)).vcomp (τ m)) (by
      intro L _ m j a b e
      change Nonempty (obj m ((a ≫ t m) ≫ q m) ≅ obj j (b ≫ q j)) at e
      rw [Category.assoc] at e
      obtain ⟨F,hF,r,c,hc,-⟩ := lift L m j a b e
      exact ⟨F,hF,r,c,hc⟩)
  refine ⟨Z,fun m x => ?_,?_⟩
  · rw [← StackPoints.ofScheme_precomp (τ m) (q m) x]
    exact hZ m x
  · intro L _ m n a b e
    obtain ⟨F,hF,r,c,-,h⟩ := lift L m n a (b ≫ t n) (by rw [Category.assoc]; exact e)
    obtain ⟨P,hP,p,hp,f,g,hf,hg,hu,hv,x,hx,hy⟩ := h b rfl
    exact ⟨P,hP,p,hp,f,g,hf,hg,hu,hv,F,hF,r,x,hx,hy⟩
end HodgeAtoms.Stack
