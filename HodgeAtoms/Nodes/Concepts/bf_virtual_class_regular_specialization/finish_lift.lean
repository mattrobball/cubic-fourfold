module

public import HodgeAtoms.Nodes.Concepts.vistoli_affine_cone_boundary.DoubleReesQuot
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero

public section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The lifted tensor point determines the second zero-fibre point uniquely
after extension, so the same smooth overlap works for every descent. -/
theorem regularSpecialization_finishLift {R S : Type} [CommRing R] [CommRing S]
    (I J : Ideal R) (E G : Ideal S) {K F : Type} [Field K] [Field F]
    {V : Scheme.{0}}
    (a : Spec (.of F) ⟶ Spec (.of (doubleExtRees I J ⧸ Ideal.span {u I J, v I J})))
    (b : Spec (.of F) ⟶ V) :
    letI : CommRing E.AssociatedGraded := inferInstanceAs (CommRing E.AssociatedGraded)
    letI : Algebra S E.AssociatedGraded := inferInstanceAs (Algebra S E.AssociatedGraded)
    letI : CommRing G.AssociatedGraded := inferInstanceAs (CommRing G.AssociatedGraded)
    letI : Algebra S G.AssociatedGraded := inferInstanceAs (Algebra S G.AssociatedGraded)
    ∀ (b₀ : Spec (.of F) ⟶ Spec (.of (E.AssociatedGraded ⊗[S] G.AssociatedGraded)))
      (ι : Spec (.of (E.AssociatedGraded ⊗[S] G.AssociatedGraded)) ⟶ V) [IsClosedImmersion ι],
    b₀ ≫ ι = b →
    (∃ (P : CommRingCat.{0}) (_ : IsDomain P) (q : Spec P ⟶ Spec (.of K)) (_ : LocallyOfFiniteType q)
      (f : CommRingCat.of (doubleExtRees I J) ⟶ P) (g : CommRingCat.of (doubleExtRees E G) ⟶ P),
      Smooth (Spec.map f) ∧ Smooth (Spec.map g) ∧ f (u I J) = g (u E G) ∧ f (v I J) = g (v E G) ∧
      ∃ (F' : Type) (_ : Field F') (r : Spec (.of F') ⟶ Spec (.of F))
        (a' : (doubleExtRees I J ⧸ Ideal.span {u I J, v I J}) →+* F')
        (b' : (E.AssociatedGraded ⊗[S] G.AssociatedGraded) →+* F'),
        Spec.map (CommRingCat.ofHom a') = r ≫ a ∧ Spec.map (CommRingCat.ofHom b') = r ≫ b₀ ∧
        ∃ (w : P →+* F') (p : (doubleExtRees E G ⧸ Ideal.span {u E G, v E G}) →+* F'),
          w.comp f.hom = a'.comp (Ideal.Quotient.mk _) ∧
          p.comp (Ideal.Quotient.mk _) = w.comp g.hom ∧
          p.comp (tensorToQuot E G).toRingHom = b') →
    let t := Spec.map (CommRingCat.ofHom (tensorToQuot E G).toRingHom) ≫ ι
    ∃ (F' : Type) (_ : Field F') (r : Spec (.of F') ⟶ Spec (.of F))
      (c : Spec (.of F') ⟶ Spec (.of (doubleExtRees E G ⧸ Ideal.span {u E G, v E G}))),
      c ≫ t = r ≫ b ∧ ∀ d : Spec (.of F) ⟶ _, d ≫ t = b →
      ∃ (Q : CommRingCat.{0}) (_ : IsDomain Q) (s : Spec Q ⟶ Spec (.of K)) (_ : LocallyOfFiniteType s)
        (i : CommRingCat.of (doubleExtRees I J) ⟶ Q) (j : CommRingCat.of (doubleExtRees E G) ⟶ Q),
        Smooth (Spec.map i) ∧ Smooth (Spec.map j) ∧ i (u I J) = j (u E G) ∧ i (v I J) = j (v E G) ∧
        ∃ z : Spec (.of F') ⟶ Spec Q,
          z ≫ Spec.map i = r ≫ a ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ∧
          z ≫ Spec.map j = r ≫ d ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) := by
  let : CommRing E.AssociatedGraded := inferInstanceAs (CommRing E.AssociatedGraded)
  let : Algebra S E.AssociatedGraded := inferInstanceAs (Algebra S E.AssociatedGraded)
  let : CommRing G.AssociatedGraded := inferInstanceAs (CommRing G.AssociatedGraded)
  let : Algebra S G.AssociatedGraded := inferInstanceAs (Algebra S G.AssociatedGraded)
  intro b₀ ι hi hι h t
  obtain ⟨P, hP, q, hq, f, g, hf, hg, hu, hv, F', hF, r, a', b', ha, hb, w, p, hw, hp, ht⟩ := h
  have hcl := (regularSpecialization_commonZero E G).2.1
  have hc : Spec.map (CommRingCat.ofHom p) ≫ t = r ≫ b := by
    unfold t
    rw [← Category.assoc, ← hι, ← Category.assoc, ← hb, ← Spec.map_comp]
    congr 1
    exact congrArg (fun x => Spec.map (CommRingCat.ofHom x)) ht
  refine ⟨F', hF, r, _, hc, fun d hd => ?_⟩
  have he : Spec.map (CommRingCat.ofHom p) = r ≫ d := by
    rw [← cancel_mono t, hc, Category.assoc, hd]
  refine ⟨P, inferInstance, q, inferInstance, f, g, hf, hg, hu, hv,
    Spec.map (CommRingCat.ofHom w), ?_, ?_⟩
  · rw [← Category.assoc, ← ha, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun x => Spec.map (CommRingCat.ofHom x)) hw
  · rw [← Category.assoc, ← he, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun x => Spec.map (CommRingCat.ofHom x)) hp.symm

end HodgeAtoms.Stack
