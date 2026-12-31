module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Degree transport for the self-intersection formula for a closed embedding
of even real codimension `c`.

Let `D` and `B` be compact Hausdorff topological manifolds of dimensions `nD`
and `nB = nD + c` for an even natural number `c`, with Tau Ceti homological
orientations `oD`, `oB`, and let `j : D → B` be a closed embedding. Write
`H^a(-; ℚ) = 0` for `a < 0`, `j_*` for the oriented Gysin map
`complexOrientedGysinPushforward` (degree `+c`), `j^*` for restriction, and
`e = j^*(j_*(1)) ∈ H^c(D; ℚ)`, where `1 ∈ H⁰(D; ℚ)` is the constant class.

Assume the natural-degree formula: for every natural `a` and every
`x ∈ H^a(D; ℚ)`,
`j^*(j_*(x)) = x ∪ e` in `H^(a+c)(D; ℚ)`, where the inner `j_*` is
`complexOrientedGysinPushforwardNat` and `∪` is `rationalCohomologyCupOnHC`.
Then for every integer `m` and every `x ∈ H^m(D; ℚ)`,
`j^*(j_*(x)) = x ∪ e` in `H^(m+c)(D; ℚ)`, with the integer-indexed Gysin map
and `H^a(-; ℚ) = 0` for `a < 0`. -/
@[blueprint "codim_two_self_intersection_degree_transport"]
theorem codim_two_self_intersection_degree_transport
    (nD nB c : ℕ) (hc : Even c) (hn : nD + c = nB)
    (D B : Type) [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin nB → ℝ) B] [CompactSpace B]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oB : TauCeti.HomologicalOrientation B (Fin nB → ℝ) nB)
    (j : TopCat.of D ⟶ TopCat.of B) (hj : Topology.IsClosedEmbedding j) :
    let TD : TopCat.{0} := TopCat.of D
    let Hq (T : TopCat.{0}) (m : ℤ) : ModuleCat ℚ :=
      if _h : 0 ≤ m then Cohomology ℚ T m.toNat else ModuleCat.of ℚ PUnit
    let pullMap {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (m : ℤ) :
        (Hq T₂ m : Type) →ₗ[ℚ] (Hq T₁ m : Type) :=
      if hm : 0 ≤ m then
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom.comp
          ((cohomologyMap ℚ m.toNat f).comp
            (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom)
      else 0
    let one : Cohomology ℚ TD 0 := AlgebraicTopology.Singular.cohomologyUnitZero ℚ TD
    let e : Cohomology ℚ TD c :=
      cohomologyMap ℚ c j
        (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j 0 c (by omega) one)
    let mulRight (e' : Cohomology ℚ TD c) (a b : ℤ) (hab : a + c = b) (x : (Hq TD a : Type)) :
        (Hq TD b : Type) :=
      if ha : 0 ≤ a then
        let xa : Cohomology ℚ TD a.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ha)).hom x
        let hb : 0 ≤ b := by omega
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hb).symm).hom
          (Eq.mp (congrArg (fun i => (Cohomology ℚ TD i : Type)) (by omega))
            (rationalCohomologyCupOnHC TD a.toNat c xa e'))
      else 0
    (∀ (a : ℕ) (x : Cohomology ℚ TD a),
        cohomologyMap ℚ (a + c) j
            (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a (a + c) (by omega) x) =
          rationalCohomologyCupOnHC TD a c x e) →
    ∀ (m t : ℤ) (ht : m - ((nD : ℤ) - (nB : ℤ)) = t) (x : (Hq TD m : Type)),
      pullMap j t ((@eqToHom (ModuleCat ℚ) _ _ _ (congrArg (Hq (TopCat.of B)) ht)).hom
          (complexOrientedGysinPushforward ℚ nD nB D B oD oB j m x)) =
        mulRight e m t (by omega) x := by
  intro TD Hq pullMap one e mulRight hnat m t ht
  subst ht
  by_cases hm : 0 ≤ m
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hm⟩
    intro x
    have hma : 0 ≤ (a : ℤ) := Int.natCast_nonneg a
    have ht_eq : (a : ℤ) - ((nD : ℤ) - (nB : ℤ)) = ((a + c : ℕ) : ℤ) := by
      push_cast
      omega
    have hta : 0 ≤ (a : ℤ) - ((nD : ℤ) - (nB : ℤ)) := by
      rw [ht_eq]
      exact_mod_cast Nat.zero_le (a + c)
    have htdeg : ((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat = a + c := by
      rw [ht_eq, Int.toNat_natCast]
    set xa : Cohomology ℚ TD a :=
      (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hma)).hom x with hxa
    have hG := complexOrientedGysinPushforward_nonneg ℚ nD nB D B oD oB j a hma hta
    have key : ∀ (b : ℕ) (hb : b = a + c) (hbshift : a + nB = b + nD),
        cast (congrArg (fun i => (Cohomology ℚ TD i : Type)) hb)
            (cohomologyMap ℚ b j
              (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a b hbshift xa)) =
          rationalCohomologyCupOnHC TD a c xa e := by
      intro b hb hbshift
      subst hb
      exact hnat a xa
    have key_t := key (((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat) htdeg (by omega)
    have cast_symm_apply : ∀ {X Y : Type} (h : X = Y) (z : X),
        cast h.symm (cast h z) = z := by
      intro X Y h z
      subst h
      rfl
    have hinner :
        cohomologyMap ℚ (((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat) j
            (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a
              (((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat) (by omega) xa) =
          Eq.mp (congrArg (fun i => (Cohomology ℚ TD i : Type)) htdeg.symm)
            (rationalCohomologyCupOnHC TD a c xa e) := by
      rw [← key_t]
      exact (cast_symm_apply _ _).symm
    have eqToHom_cancel : ∀ {X Y : ModuleCat ℚ} (h : X = Y) (z : (Y : Type)),
        (@eqToHom (ModuleCat ℚ) _ _ _ h).hom
          ((@eqToHom (ModuleCat ℚ) _ _ _ h.symm).hom z) = z := by
      intro X Y h z
      subst h
      simp
    simp only [pullMap, mulRight, Hq, dite_eq_left hma, dite_eq_left hta,
      LinearMap.comp_apply, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    rw [hG]
    simp only [LinearMap.comp_apply, ← hxa]
    rw [eqToHom_cancel]
    exact congrArg _ hinner
  · intro x
    have hsub : Subsingleton (Hq TD m : Type) := by
      rw [show Hq TD m = ModuleCat.of ℚ PUnit from dite_eq_right hm]
      exact inferInstanceAs (Subsingleton PUnit)
    have hx0 : x = 0 := @Subsingleton.elim _ hsub x 0
    rw [hx0]
    simp [pullMap, mulRight, Hq, dite_eq_right hm]

end HodgeAtoms
