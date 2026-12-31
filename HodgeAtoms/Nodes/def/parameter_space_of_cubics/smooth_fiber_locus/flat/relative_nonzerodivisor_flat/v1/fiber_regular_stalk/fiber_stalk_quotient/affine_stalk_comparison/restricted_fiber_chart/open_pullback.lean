module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Restricting a scheme-theoretic fibre to an open chart

The forward map is the lift of the two restricted projections. The inverse is
obtained by first lifting into the actual fibre and then using the pullback
square for the inverse-image open subscheme.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The canonical comparison of the restriction of the actual fibre with the
fibre product of the restricted morphism, together with its projection formulas. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient.affine_stalk_comparison.restricted_fiber_chart.open_pullback"]
theorem restrictedFiberOpenPullback {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (V : S.Opens) (hs : s ∈ V) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ V) :
    let ks := S.fromSpecResidueField s
    let v := IsOpenImmersion.lift V.ι ks (by
      simpa only [ks, Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι,
        Set.singleton_subset_iff, SetLike.mem_coe] using hs)
    let g := f.resLE V U hU
    let j := pullback.fst f ks
    let k := pullback.snd f ks
    let W := j ⁻¹ᵁ U
    ∃ A : W.toScheme ≅ pullback g v,
      A.hom ≫ pullback.fst g v = j ∣_ U ∧
      A.hom ≫ pullback.snd g v = W.ι ≫ k := by
  intro ks v g j k W
  have hv : v ≫ V.ι = ks := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ V.ι = U.ι ≫ f := f.resLE_comp_ι hU
  have hj : (j ∣_ U) ≫ U.ι = W.ι ≫ j := morphismRestrict_ι j U
  have hjk : j ≫ f = k ≫ ks := pullback.condition
  have comm : (j ∣_ U) ≫ g = (W.ι ≫ k) ≫ v := by
    apply (cancel_mono V.ι).1
    simp only [Category.assoc, hg, hv]
    rw [← Category.assoc, hj, Category.assoc, hjk]
  let a : W.toScheme ⟶ pullback g v := pullback.lift (j ∣_ U) (W.ι ≫ k) comm
  have af : a ≫ pullback.fst g v = j ∣_ U := pullback.lift_fst _ _ _
  have ak : a ≫ pullback.snd g v = W.ι ≫ k := pullback.lift_snd _ _ _
  have back_comm : (pullback.fst g v ≫ U.ι) ≫ f = pullback.snd g v ≫ ks := by
    rw [Category.assoc, ← hg, ← Category.assoc, pullback.condition,
      Category.assoc, hv]
  let t : pullback g v ⟶ pullback f ks :=
    pullback.lift (pullback.fst g v ≫ U.ι) (pullback.snd g v) back_comm
  have tj : t ≫ j = pullback.fst g v ≫ U.ι := pullback.lift_fst _ _ _
  have tk : t ≫ k = pullback.snd g v := pullback.lift_snd _ _ _
  let q : pullback g v ⟶ W.toScheme :=
    (isPullback_morphismRestrict j U).lift (pullback.fst g v) t tj.symm
  have qj : q ≫ (j ∣_ U) = pullback.fst g v :=
    (isPullback_morphismRestrict j U).lift_fst _ _ _
  have qb : q ≫ W.ι = t := (isPullback_morphismRestrict j U).lift_snd _ _ _
  refine ⟨{ hom := a, inv := q, hom_inv_id := ?_, inv_hom_id := ?_ }, af, ak⟩
  · apply (cancel_mono W.ι).1
    simp only [Category.assoc, qb, Category.id_comp]
    apply pullback.hom_ext
    · change (a ≫ t) ≫ j = W.ι ≫ j
      rw [Category.assoc, tj, ← Category.assoc, af, hj]
    · change (a ≫ t) ≫ k = W.ι ≫ k
      rw [Category.assoc, tk, ak]
  · apply pullback.hom_ext
    · rw [Category.assoc, af, qj, Category.id_comp]
    · rw [Category.assoc, ak, ← Category.assoc, qb, tk, Category.id_comp]

end HodgeAtoms
