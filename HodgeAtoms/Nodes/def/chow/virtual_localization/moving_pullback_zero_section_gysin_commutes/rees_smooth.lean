module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_injective
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_surjective
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

public section

open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra
namespace HodgeAtoms

@[blueprint "HodgeAtoms.reesTowerSmooth"]
theorem reesTowerSmooth {R : Type} [CommRing R] (I : Ideal R) (r : ℕ) :
    let P := MvPolynomial (Fin r) R
    let J := reesTowerIdeal I (Fin r)
    let A := ↥J.extendedReesAlgebra
    letI : Algebra R A := Algebra.compHom A (algebraMap R P)
    ∃ f : I.extendedReesAlgebra →ₐ[R] A, f (tInv I) = tInv J ∧
      SmoothOfRelativeDimension r (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
  intro P J A
  let q : MvPolynomial (Fin r) I.extendedReesAlgebra →+* A :=
    (reesTowerGlobal I (Fin r)).codRestrict J.extendedReesAlgebra
      (fun _ => reesTowerGlobal_mem I (Fin r))
  have hq : Function.Bijective q := by
    constructor
    · intro x y h
      exact reesTowerGlobal_injective I (Fin r) (congrArg Subtype.val h)
    · intro x
      obtain ⟨y,hy⟩ := reesTowerGlobal_surjective I (Fin r) x.1 x.2
      exact ⟨y, Subtype.ext hy⟩
  let e := @RingEquiv.toCommRingCatIso (MvPolynomial (Fin r) I.extendedReesAlgebra) A _ _
    (RingEquiv.ofBijective q hq)
  let : Algebra R A := Algebra.compHom A (algebraMap R P)
  let f : I.extendedReesAlgebra →ₐ[R] A :=
    { q.comp MvPolynomial.C with
      commutes' := by
        intro a
        apply Subtype.ext
        change reesTowerGlobal I (Fin r) (MvPolynomial.C (algebraMap R I.extendedReesAlgebra a)) =
          LaurentPolynomial.C (MvPolynomial.C a)
        rw [reesTowerGlobal_C, Subalgebra.coe_algebraMap, LaurentPolynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, reesTowerLaurentHom_C] }
  refine ⟨f, Subtype.ext ((reesTowerGlobal_tInv I (Fin r)).trans (coe_tInv J).symm), ?_⟩
  let c := @CommRingCat.ofHom I.extendedReesAlgebra (MvPolynomial (Fin r) I.extendedReesAlgebra) _ _ (MvPolynomial.C (σ := Fin r) (R := I.extendedReesAlgebra))
  change SmoothOfRelativeDimension r (Spec.map (c ≫ e.hom))
  rw [Spec.map_comp]
  have : SmoothOfRelativeDimension r (Spec.map c) :=
    Stacks.AlgebraicGeometry.smoothOfRelativeDimension_specMap_C _ r
  have h := smoothOfRelativeDimension_comp 0 r (Spec.map e.hom) (Spec.map c)
  rwa [zero_add] at h

end HodgeAtoms
