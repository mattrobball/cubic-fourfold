module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_cotangent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import Mathlib.Tactic.Abel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Evaluation of the dual frame sum uses only a splitting, including
when the generating family is redundant. -/
theorem regularSpecialization_frameSum {R L A E : Type*} [CommRing R] [CommRing L]
    [Algebra R L] [AddCommGroup A] [Module R A] [AddCommGroup E]
    {n : ℕ} (x : Fin n → A) (π : Fin n → A → R)
    (hr : ∀ y, ∑ k, π k y • x k = y)
    (s : Fin n → L → E) (e : E →+ (A →ₗ[R] L))
    (he : ∀ k r y, e (s k r) y = r * algebraMap R L (π k y))
    (f : A →ₗ[R] L) :
    e (∑ k, s k (f (x k))) = f := by
  ext y
  rw [map_sum, LinearMap.sum_apply]
  refine Eq.trans ?_ (congrArg f (hr y))
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he, map_smul, Algebra.smul_def, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- With a projective frame and the corresponding dual coordinate
identifications, the chart equation is the stabilized membership test
on the negative of the given vector. -/
theorem regularSpecialization_frameEquation
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : RelativeConeEmbeddingChart p) {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) (m : N.carrier.val.obj (op x)) :
    letI := c.isClosedImmersion
    let T := Over.mk (c.pointBase φ)
    let L := Γ(T.left, ⊤)
    let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x)
    ∀ {P A B : Type} [CommRing P] (I : Ideal P) [AddCommGroup A] [AddCommGroup B]
      [Module (P ⧸ I) A] [Module (P ⧸ I) B] [Algebra (P ⧸ I) L]
      (e : I.Cotangent → Γ(c.i.conormal.obj, ⊤))
      (_ : ∀ z : T ⟶ Over.mk c.i.normalConeToBase,
        ∃ ν : I.AssociatedGraded →ₐ[P ⧸ I] L, ∀ y,
          ν (Ideal.AssociatedGraded.ofCotangent I y) = normalConeSectionValue c.i T z (e y))
      (u : A →ₗ[P ⧸ I] I.Cotangent) (d : A →ₗ[P ⧸ I] B)
      (a : Fin n → A) (π : Fin n → A → P ⧸ I)
      (_ : ∀ y, ∑ k, π k y • a k = y) (_ : ∀ k, w k = e (u (a k)))
      (E : N.carrier.val.obj (op x) ≃+ (A →ₗ[P ⧸ I] L))
      (F : N₀.carrier.val.obj (op x) ≃+ (B →ₗ[P ⧸ I] L))
      (_ : ∀ b y, E (δ.val.app (op x) b) y = F b (d y))
      (_ : ∀ (k : Fin n) (r : L) y, E ((show O from r) •
        (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))) y =
          r * algebraMap (P ⧸ I) L (π k y)),
      ConePointEquationAt c w δ s φ m ↔
        ∃ (z : T ⟶ Over.mk c.i.normalConeToBase) (b : B →ₗ[P ⧸ I] L),
          ∀ y, b (d y) + normalConeSectionValue c.i T z (e (u y)) = (-E m) y := by
  let _ := c.isClosedImmersion
  intro T L O P A B _ I _ _ _ _ _ e hν u d a π hr hw E F hδ hs
  let t := fun k (r : L) => (show O from r) •
    (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))
  have sum (z : T ⟶ Over.mk c.i.normalConeToBase) (y : A) :
      E (∑ k, t k (normalConeSectionValue c.i T z (w k))) y =
        normalConeSectionValue c.i T z (e (u y)) := by
    obtain ⟨ν, h⟩ := hν z
    let f := ν.toLinearMap.comp ((Ideal.AssociatedGraded.ofCotangent I).comp u)
    have hf (y : A) : f y = normalConeSectionValue c.i T z (e (u y)) := h (u y)
    have eq := regularSpecialization_frameSum a π hr t E.toAddMonoidHom hs f
    change E (∑ k, t k (f (a k))) = f at eq
    simp only [hw, ← hf, eq]
  rw [conePointEquationAt_iff]
  have key (z : T ⟶ Over.mk c.i.normalConeToBase) (b : N₀.carrier.val.obj (op x)) :
      δ.val.app (op x) b = -(∑ k, t k (normalConeSectionValue c.i T z (w k))) - m ↔
      ∀ y, F b (d y) + normalConeSectionValue c.i T z (e (u y)) = (-E m) y := by
    rw [← E.injective.eq_iff, map_sub, map_neg, LinearMap.ext_iff]
    refine forall_congr' fun y => ?_
    rw [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.neg_apply, hδ, sum, ← eq_sub_iff_add_eq]
    abel
  constructor
  · rintro ⟨z, b, hb⟩
    exact ⟨z, F b, (key z b).mp hb⟩
  · rintro ⟨z, b, hb⟩
    obtain ⟨b, rfl⟩ := F.surjective b
    exact ⟨z, b, (key z b).mpr hb⟩

end HodgeAtoms.Stack
