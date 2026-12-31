module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action

public noncomputable section

open CategoryTheory
open HodgeAtoms.Cones

namespace HodgeAtoms.IntrinsicConeDescent

set_option backward.isDefEq.respectTransparency false in
/-- The associativity pentagon over abstract ambient scalar functors on one
test fibre: given abstract ambient scalar functors `M` on the fibre of `Z`
at `T` with multiplication comparisons satisfying the pentagon, abstract
lifted scalar functors `mG` on the fibre of `Y` at `T`, an inclusion
comparison `c` with `M`, and fixed multiplication comparisons for `mG` whose
images under the inclusion are exactly the product image equation with the
ambient comparisons, the pentagon holds for `mG` at `T`. No coherence for
`mG` is assumed. -/
theorem restrictedAction_pentagon_generic {R : Type*} [Semigroup R] {C D : Type*}
    [Category C] [Category D] (I : C ⥤ D) (hI : I.FullyFaithful)
    (M : R → D ⥤ D)
    (assocA : ∀ s t : R, M (s * t) ≅ M t ⋙ M s)
    (mG : R → C ⥤ C)
    (c : ∀ s : R, mG s ⋙ I ≅
      I ⋙ M s)
    (assocIsoG : ∀ s t : R, mG (s * t) ≅ mG t ⋙ mG s)
    (hmulEq : ∀ (s t : R) (z : C),
      (c (s * t)).hom.app z ≫
          (assocA s t).hom.app (I.obj z) =
        I.map ((assocIsoG s t).hom.app z) ≫
          (c s).hom.app ((mG t).obj z) ≫ (M s).map ((c t).hom.app z))
    (hPentA : actionFunctorPentagon M assocA) :
    actionFunctorPentagon mG assocIsoG := by
  apply actionFunctorPentagon_intro
  intro r s t z
  have htransport : ∀ {s t : R} (h : s = t) (z : C),
      I.map
          (eqToHom (congrArg (fun q => (mG q).obj z) h)) ≫ (c t).hom.app z =
        (c s).hom.app z ≫
          eqToHom (congrArg (fun q => (M q).obj
            (I.obj z)) h) := by
    intro s t h z
    cases h
    simp
  have hnatc : ∀ (q : R) {x y : C} (f : x ⟶ y),
      I.map ((mG q).map f) ≫ (c q).hom.app y =
        (c q).hom.app x ≫
          (M q).map (I.map f) := by
    intro q x y f
    simpa using (c q).hom.naturality f
  apply hI.map_injective
  show I.map
      ((assocIsoG r (s * t)).hom.app z ≫
        (mG r).map ((assocIsoG s t).hom.app z)) =
    I.map
      (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm) ≫
        (assocIsoG (r * s) t).hom.app z ≫
          (assocIsoG r s).hom.app ((mG t).obj z))
  have hseg2 : I.map
        ((assocIsoG r s).hom.app ((mG t).obj z)) ≫
        (c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
        (M r).map ((c s).hom.app ((mG t).obj z) ≫
          (M s).map ((c t).hom.app z)) =
      (c (r * s)).hom.app ((mG t).obj z) ≫
        (assocA r s).hom.app
          (I.obj ((mG t).obj z)) ≫
        (M r).map ((M s).map ((c t).hom.app z)) := by
    calc I.map
            ((assocIsoG r s).hom.app ((mG t).obj z)) ≫
            (c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
            (M r).map ((c s).hom.app ((mG t).obj z) ≫
              (M s).map ((c t).hom.app z))
        = I.map
              ((assocIsoG r s).hom.app ((mG t).obj z)) ≫
            (c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
            (M r).map ((c s).hom.app ((mG t).obj z)) ≫
            (M r).map ((M s).map ((c t).hom.app z)) := by
          rw [CategoryTheory.Functor.map_comp]
      _ = (I.map
              ((assocIsoG r s).hom.app ((mG t).obj z)) ≫
            (c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
            (M r).map ((c s).hom.app ((mG t).obj z))) ≫
            (M r).map ((M s).map ((c t).hom.app z)) := by
          simp only [CategoryTheory.Category.assoc]
      _ = ((c (r * s)).hom.app ((mG t).obj z) ≫
            (assocA r s).hom.app
              (I.obj ((mG t).obj z))) ≫
            (M r).map ((M s).map ((c t).hom.app z)) := by
          rw [← hmulEq r s ((mG t).obj z)]
      _ = (c (r * s)).hom.app ((mG t).obj z) ≫
            (assocA r s).hom.app
              (I.obj ((mG t).obj z)) ≫
            (M r).map ((M s).map ((c t).hom.app z)) := by
          simp only [CategoryTheory.Category.assoc]
  have hseg1 : I.map
        ((assocIsoG (r * s) t).hom.app z) ≫
        (c (r * s)).hom.app ((mG t).obj z) ≫
        (assocA r s).hom.app
          (I.obj ((mG t).obj z)) ≫
        (M r).map ((M s).map ((c t).hom.app z)) =
      (c ((r * s) * t)).hom.app z ≫
        (assocA (r * s) t).hom.app
          (I.obj z) ≫
        (assocA r s).hom.app
          ((M t).obj (I.obj z)) := by
    have hnatAssoc : (M (r * s)).map ((c t).hom.app z) ≫
          (assocA r s).hom.app
            ((M t).obj (I.obj z)) =
        (assocA r s).hom.app
            (I.obj ((mG t).obj z)) ≫
          (M r).map ((M s).map ((c t).hom.app z)) :=
      (assocA r s).hom.naturality ((c t).hom.app z)
    calc I.map
            ((assocIsoG (r * s) t).hom.app z) ≫
            (c (r * s)).hom.app ((mG t).obj z) ≫
            (assocA r s).hom.app
              (I.obj ((mG t).obj z)) ≫
            (M r).map ((M s).map ((c t).hom.app z))
        = I.map
              ((assocIsoG (r * s) t).hom.app z) ≫
            (c (r * s)).hom.app ((mG t).obj z) ≫
            ((M (r * s)).map ((c t).hom.app z) ≫
              (assocA r s).hom.app
                ((M t).obj (I.obj z))) := by
          rw [← hnatAssoc]
      _ = (I.map
              ((assocIsoG (r * s) t).hom.app z) ≫
            (c (r * s)).hom.app ((mG t).obj z) ≫
            (M (r * s)).map ((c t).hom.app z)) ≫
            (assocA r s).hom.app
              ((M t).obj (I.obj z)) := by
          simp only [CategoryTheory.Category.assoc]
      _ = ((c ((r * s) * t)).hom.app z ≫
            (assocA (r * s) t).hom.app
              (I.obj z)) ≫
            (assocA r s).hom.app
              ((M t).obj (I.obj z)) := by
          rw [← hmulEq (r * s) t z]
      _ = (c ((r * s) * t)).hom.app z ≫
            (assocA (r * s) t).hom.app
              (I.obj z) ≫
            (assocA r s).hom.app
              ((M t).obj (I.obj z)) := by
          simp only [CategoryTheory.Category.assoc]
  have hnatcr : I.map
        ((mG r).map ((assocIsoG s t).hom.app z)) ≫
        (c r).hom.app ((mG s).obj ((mG t).obj z)) =
      (c r).hom.app ((mG (s * t)).obj z) ≫
        (M r).map (I.map
          ((assocIsoG s t).hom.app z)) :=
    hnatc r ((assocIsoG s t).hom.app z)
  have hLhs : I.map
        ((assocIsoG r (s * t)).hom.app z ≫
          (mG r).map ((assocIsoG s t).hom.app z)) ≫
        ((c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
          (M r).map ((c s).hom.app ((mG t).obj z) ≫
            (M s).map ((c t).hom.app z))) =
      (c (r * (s * t))).hom.app z ≫
        (assocA r (s * t)).hom.app
          (I.obj z) ≫
        (M r).map ((assocA s t).hom.app
          (I.obj z)) := by
    calc I.map
            ((assocIsoG r (s * t)).hom.app z ≫
              (mG r).map ((assocIsoG s t).hom.app z)) ≫
            ((c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
              (M r).map ((c s).hom.app ((mG t).obj z) ≫
                (M s).map ((c t).hom.app z)))
        = (I.map
              ((assocIsoG r (s * t)).hom.app z) ≫
            (I.map
                ((mG r).map ((assocIsoG s t).hom.app z)) ≫
              (c r).hom.app ((mG s).obj ((mG t).obj z)))) ≫
            (M r).map ((c s).hom.app ((mG t).obj z) ≫
              (M s).map ((c t).hom.app z)) := by
          simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
      _ = (I.map
              ((assocIsoG r (s * t)).hom.app z) ≫
            ((c r).hom.app ((mG (s * t)).obj z) ≫
              (M r).map (I.map
                ((assocIsoG s t).hom.app z)))) ≫
            (M r).map ((c s).hom.app ((mG t).obj z) ≫
              (M s).map ((c t).hom.app z)) := by
          rw [hnatcr]
      _ = (I.map
              ((assocIsoG r (s * t)).hom.app z) ≫
            (c r).hom.app ((mG (s * t)).obj z)) ≫
            (M r).map
              (I.map
                  ((assocIsoG s t).hom.app z) ≫
                ((c s).hom.app ((mG t).obj z) ≫
                  (M s).map ((c t).hom.app z))) := by
          simp only [CategoryTheory.Category.assoc,
            ← CategoryTheory.Functor.map_comp]
      _ = (I.map
              ((assocIsoG r (s * t)).hom.app z) ≫
            (c r).hom.app ((mG (s * t)).obj z)) ≫
            (M r).map ((c (s * t)).hom.app z ≫
              (assocA s t).hom.app
                (I.obj z)) := by
          erw [← hmulEq s t z]
      _ = (I.map
              ((assocIsoG r (s * t)).hom.app z) ≫
            (c r).hom.app ((mG (s * t)).obj z) ≫
            (M r).map ((c (s * t)).hom.app z)) ≫
            (M r).map ((assocA s t).hom.app
              (I.obj z)) := by
          simp only [CategoryTheory.Category.assoc,
            CategoryTheory.Functor.map_comp]
      _ = ((c (r * (s * t))).hom.app z ≫
            (assocA r (s * t)).hom.app
              (I.obj z)) ≫
            (M r).map ((assocA s t).hom.app
              (I.obj z)) := by
          erw [← hmulEq r (s * t) z]
      _ = (c (r * (s * t))).hom.app z ≫
            (assocA r (s * t)).hom.app
              (I.obj z) ≫
            (M r).map ((assocA s t).hom.app
              (I.obj z)) := by
          simp only [CategoryTheory.Category.assoc]
  have hRhs : I.map
        (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm) ≫
          (assocIsoG (r * s) t).hom.app z ≫
            (assocIsoG r s).hom.app ((mG t).obj z)) ≫
        ((c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
          (M r).map ((c s).hom.app ((mG t).obj z) ≫
            (M s).map ((c t).hom.app z))) =
      (c (r * (s * t))).hom.app z ≫
        (assocA r (s * t)).hom.app
          (I.obj z) ≫
        (M r).map ((assocA s t).hom.app
          (I.obj z)) := by
    calc I.map
            (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm) ≫
              (assocIsoG (r * s) t).hom.app z ≫
                (assocIsoG r s).hom.app ((mG t).obj z)) ≫
            ((c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
              (M r).map ((c s).hom.app ((mG t).obj z) ≫
                (M s).map ((c t).hom.app z)))
        = I.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm)) ≫
            (I.map
                ((assocIsoG (r * s) t).hom.app z) ≫
              (I.map
                    ((assocIsoG r s).hom.app ((mG t).obj z)) ≫
                  (c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
                  (M r).map ((c s).hom.app ((mG t).obj z) ≫
                    (M s).map ((c t).hom.app z)))) := by
          simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
      _ = I.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm)) ≫
            (I.map
                ((assocIsoG (r * s) t).hom.app z) ≫
              ((c (r * s)).hom.app ((mG t).obj z) ≫
                (assocA r s).hom.app
                  (I.obj ((mG t).obj z)) ≫
                (M r).map ((M s).map ((c t).hom.app z)))) := by
          rw [hseg2]
      _ = I.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm)) ≫
            ((c ((r * s) * t)).hom.app z ≫
              (assocA (r * s) t).hom.app
                (I.obj z) ≫
              (assocA r s).hom.app
                ((M t).obj (I.obj z))) := by
          rw [hseg1]
      _ = (I.map
              (eqToHom (congrArg (fun q => (mG q).obj z) (mul_assoc r s t).symm)) ≫
            (c ((r * s) * t)).hom.app z) ≫
            ((assocA (r * s) t).hom.app
                (I.obj z) ≫
              (assocA r s).hom.app
                ((M t).obj (I.obj z))) := by
          simp only [CategoryTheory.Category.assoc]
      _ = ((c (r * (s * t))).hom.app z ≫
            eqToHom (congrArg (fun q => (M q).obj
              (I.obj z))
              (mul_assoc r s t).symm)) ≫
            ((assocA (r * s) t).hom.app
                (I.obj z) ≫
              (assocA r s).hom.app
                ((M t).obj (I.obj z))) := by
          rw [htransport (mul_assoc r s t).symm z]
      _ = (c (r * (s * t))).hom.app z ≫
            (eqToHom (congrArg (fun q => (M q).obj
                (I.obj z))
                (mul_assoc r s t).symm) ≫
              (assocA (r * s) t).hom.app
                (I.obj z) ≫
              (assocA r s).hom.app
                ((M t).obj (I.obj z))) := by
          simp only [CategoryTheory.Category.assoc]
      _ = (c (r * (s * t))).hom.app z ≫
            (assocA r (s * t)).hom.app
              (I.obj z) ≫
            (M r).map ((assocA s t).hom.app
              (I.obj z)) := by
          rw [← actionFunctorPentagon_at hPentA r s t (I.obj z)]
  refine (CategoryTheory.cancel_mono
    ((c r).hom.app ((mG s).obj ((mG t).obj z)) ≫
      (M r).map ((c s).hom.app ((mG t).obj z) ≫
        (M s).map ((c t).hom.app z)))).mp ?_
  rw [hLhs, hRhs]


end HodgeAtoms.IntrinsicConeDescent
