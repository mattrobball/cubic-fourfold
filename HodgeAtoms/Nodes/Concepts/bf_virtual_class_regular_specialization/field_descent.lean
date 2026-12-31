module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.descend_unit
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- For étale covers of reduced schemes it suffices to compare units on
field-valued points of the overlap, even along an arbitrary base morphism. -/
theorem regularSpecialization_unitOverlap {A B U V : Scheme.{0}} [IsReduced B]
    (p : U ⟶ A) (q : V ⟶ B) [Etale p] [Etale q] (g : B ⟶ A)
    (u : Γ(U, ⊤)ˣ) (v : Γ(V, ⊤)ˣ)
    (h : ∀ (K : Type) [Field K] (i : Spec (.of K) ⟶ V) (j : Spec (.of K) ⟶ U),
      i ≫ q ≫ g = j ≫ p → i.appTop v.val = j.appTop u.val)
    (Z : Scheme.{0}) (i : Z ⟶ V) (j : Z ⟶ U) (e : i ≫ q ≫ g = j ≫ p) :
    Units.map i.appTop.hom.toMonoidHom v = Units.map j.appTop.hom.toMonoidHom u := by
  let W := pullback (q ≫ g) p
  let a : W ⟶ V := pullback.fst (q ≫ g) p
  let b : W ⟶ U := pullback.snd (q ≫ g) p
  have : IsReduced V := Stacks.AlgebraicGeometry.isReduced_of_etale q
  have : IsReduced W := Stacks.AlgebraicGeometry.isReduced_of_etale a
  have he : a.appTop v.val = b.appTop u.val := by
    apply sub_eq_zero.mp
    apply eq_zero_of_basicOpen_eq_bot
    apply le_bot_iff.mp
    intro x hx
    let l := W.fromSpecResidueField x
    have hl : l.appTop (a.appTop v.val - b.appTop u.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      have ha : a ≫ q ≫ g = b ≫ p := pullback.condition
      have hh := h (W.residueField x) (l ≫ a) (l ≫ b) (by rw [Category.assoc, ha, Category.assoc])
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using hh
    let y : Spec (W.residueField x) := Classical.arbitrary _
    have hy : y ∈ (TopologicalSpace.Opens.map l.base).obj
        (W.basicOpen (a.appTop v.val - b.appTop u.val)) := by
      change W.fromSpecResidueField x y ∈ W.basicOpen (a.appTop v.val - b.appTop u.val)
      rw [Scheme.fromSpecResidueField_apply]
      exact hx
    rw [Scheme.preimage_basicOpen] at hy
    change y ∈ (Spec (W.residueField x)).basicOpen
      (l.appTop (a.appTop v.val - b.appTop u.val)) at hy
    rw [hl, Scheme.basicOpen_zero] at hy
    exact False.elim hy
  let k : Z ⟶ W := pullback.lift i j e
  have hi : k ≫ a = i := pullback.lift_fst _ _ _
  have hj : k ≫ b = j := pullback.lift_snd _ _ _
  apply Units.ext
  change i.appTop v.val = j.appTop u.val
  rw [← hi, ← hj, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, he]

/-- Compatible field evaluations of the local branch units suffice to
construct the unique rational unit on the stack point. -/
theorem regularSpecialization_fieldDescent (X : StackInGroupoids.{0}) (ξ : StackPoints X) :
    let A := {a : (T : Scheme.{0}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}
    ∀ (U : A → Scheme.{0}) (p : ∀ a : A, U a ⟶ a.1.1),
      (∀ a, Etale (p a)) → (∀ a, Surjective (p a)) →
      ∀ (v : ∀ a, Γ(U a, ⊤)ˣ),
      (∀ (a b : A) (g : b.1.1 ⟶ a.1.1),
        Nonempty (b.1.2 ≅ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
        ∀ (K : Type) [Field K] (i : Spec (.of K) ⟶ U b) (j : Spec (.of K) ⟶ U a),
        i ≫ p b ≫ g = j ≫ p a →
          i.appTop (v b).val = j.appTop (v a).val) →
      ∃! f : (functionField X ξ)ˣ, ∀ a : A, (p a).appTop (f.val.1 a) = (v a).val := by
  classical
  intro A U p hp hs v hv
  refine regularSpecialization_descendUnit X ξ U p hp hs v ?_
  intro a b g e
  have : IsReduced b.val.1 := b.property.1
  have : Etale (p a) := hp a
  have : Etale (p b) := hp b
  exact regularSpecialization_unitOverlap (p a) (p b) g (v a) (v b) (hv a b g e)

end HodgeAtoms.Stack
