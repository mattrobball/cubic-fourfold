module

public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.TowerChow
import StacksFrontier.AlgebraicGeometry.Chow.ChernCapDivisorInduction
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensor
import StacksFrontier.AlgebraicGeometry.Curves.Models.SpecialFiberPrincipal

public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

/-- **Vanishing above the fibre dimension along a projective tower**: for a projective tower
`π : P ⟶ U` of fibre dimension `n` with twist `L`, every exponent `j > n`, degrees
`k + n = m + j` and every class `β` on `U`, the bundle projection
`π_*(c₁(L)^j ∩ π^*β)` in degree `m` is zero. By induction along the tower: at the bottom
`c₁(L) = 0` since `L` is trivial; in fibre dimension `n + 1`, one cap is replaced by
pushforward from the zero scheme `D` of a section of `L` (Stacks 02TR), the remaining
`j - 1 > n` caps commute with that pushforward (Stacks 02SU), and the induction hypothesis
applies to `D ⟶ U`. -/
theorem projectionHyperplaneAbove (C : ChowSituation.{u}) {n : ℕ}
    {P U : Scheme.{u}} {π : P ⟶ U} {L : P.Modules} (h : IsProjectiveTower n π L) :
    ∀ (sU : U ⟶ C.S) [LocallyOfFiniteType sU] (sP : P ⟶ C.S) [LocallyOfFiniteType sP]
      (hsP : π ≫ sU = sP)
      [AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L]
      [LocallyOfFiniteType π] [Flat π] [IsProper π]
      (hπ : AlgebraicGeometry.RelativeDimension π n) (j : ℕ) (_ : n < j) (k m : ℤ)
      (e : k + n = m + j) (β : chowGroup C sU k),
      bundleProjection C sU sP π hsP n hπ (invCap C sP L) j k m e β = 0 := by
  induction h with
  | zero π L hiso hL =>
    intro sU _ sP _ hsP _ _ _ _ hπ j hj k m e β
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨eL⟩ := hL
    have hcap0 : ∀ (a : ℤ) (y : chowGroup C sP (a + 1)),
        (invCap C sP L).capOnChow C sP a y = 0 := by
      intro a y
      rw [invCap_capOnChow_congr C sP L _ eL a y]
      obtain ⟨α, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact (invCap_capOnChow_mk C sP _ a α).trans
        (firstChernClassCapOfInvertible_unit C sP a α)
    simp only [bundleProjection, AddMonoidHom.coe_comp, Function.comp_apply]
    rw [capPow_succ_apply, hcap0, map_zero, map_zero]
  | succ n π L hπ' s hD hq htower haff ih =>
    intro sU _ sP _ hsP _ _ _ _ hπ j hj k m e β
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := hD.2
    set i := (Stacks.Divisors.zeroScheme _ L s).subschemeι with hi
    let : AlgebraicGeometry.SheafOfModules.IsInvertible _ _
        ((Scheme.Modules.pullback i).obj L) := isInvertible_presheaf_modulePullback L i
    have hstep := capOnChow_bundlePullback_eq C sU sP π hsP n hπ L s hD hq k β
    have hIH := ih sU (i ≫ sP) (by rw [Category.assoc, hsP]) hq j' (by omega) k m (by omega) β
    have hcast : ∀ (t : ℕ) {a a' m' b : ℤ} (ha : a = a') (hh : a = m' + (t : ℤ))
        (hh' : a' = m' + (t : ℤ)) (e1 : b = a + 1) (e2 : b = a' + 1) (x : chowGroup C sP b),
        capPow C sP (invCap C sP L) t a m' hh
            ((invCap C sP L).capOnChow C sP a (chowGroupCast C sP e1 x)) =
          capPow C sP (invCap C sP L) t a' m' hh'
            ((invCap C sP L).capOnChow C sP a' (chowGroupCast C sP e2 x)) := by
      intro t a a' m' b ha hh hh' e1 e2 x
      subst ha
      rfl
    have hpushcap : ∀ (t : ℕ) (a m' : ℤ) (hh : a = m' + (t : ℤ)) (x : chowGroup C (i ≫ sP) a),
        properChowPushforward C (i ≫ sP) sP i rfl m'
            (properPushforwardFactorsThroughRationalEquivalence_of_isProper C _ sP i rfl m')
            (capPow C (i ≫ sP) (invCap C (i ≫ sP) ((Scheme.Modules.pullback i).obj L)) t a m' hh x) =
          capPow C sP (invCap C sP L) t a m' hh
            (properChowPushforward C (i ≫ sP) sP i rfl a
              (properPushforwardFactorsThroughRationalEquivalence_of_isProper C _ sP i rfl a) x) :=
      fun t a m' hh x => capPow_comm C sP (invCap C sP L) (i ≫ sP)
        (invCap C (i ≫ sP) ((Scheme.Modules.pullback i).obj L))
        (fun d => properChowPushforward C (i ≫ sP) sP i rfl d
          (properPushforwardFactorsThroughRationalEquivalence_of_isProper C _ sP i rfl d))
        (fun d x => properChowPushforward_invCap C (i ≫ sP) sP i rfl L d x) t a m' hh x
    simp only [bundleProjection, AddMonoidHom.coe_comp, Function.comp_apply] at hIH ⊢
    rw [capPow_succ_apply]
    rw [hcast j' (a' := k + n) (by push_cast; ring) _ _ _ (by push_cast; ring),
      hstep, ← hpushcap, ← AddMonoidHom.comp_apply (properChowPushforward C sP sU π hsP m _),
      properChowPushforward_comp]
    exact hIH

end HodgeAtoms.SchemeGRR
