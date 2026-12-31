module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_self_intersection
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.Concepts.complex_oriented_gysin_transport

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Natural-degree form, in codimension two, of the rational Gysin
self-intersection formula `codim_two_gysin_self_intersection`: for a closed
embedding of compact oriented manifolds of dimensions `nD` and `nD + 2`, in
every natural degree `a`, restriction of the oriented Gysin pushforward is
cup product with the normal class `e = j^*(j_*(1))`. -/
@[blueprint "codim_two_gysin_self_intersection_nat_rational"]
theorem codim_two_gysin_self_intersection_nat_rational
    (nD nB : ℕ) (hn : nD + 2 = nB)
    (D B : Type) [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin nD → ℝ) D]
    [CompactSpace D]
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin nB → ℝ) B] [CompactSpace B]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oB : TauCeti.HomologicalOrientation B (Fin nB → ℝ) nB)
    (j : TopCat.of D ⟶ TopCat.of B) (hj : Topology.IsClosedEmbedding j)
    (a : ℕ) (x : Cohomology ℚ (TopCat.of D) a) :
    cohomologyMap ℚ (a + 2) j
        (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j a (a + 2) (by omega) x) =
      rationalCohomologyCupOnHC (TopCat.of D) a 2 x
        (cohomologyMap ℚ 2 j
          (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j 0 2 (by omega)
            (AlgebraicTopology.Singular.cohomologyUnitZero ℚ (TopCat.of D)))) := by
  have hm : 0 ≤ (a : ℤ) := Int.natCast_nonneg a
  have ht_eq : ((a : ℤ) - ((nD : ℤ) - (nB : ℤ))) = ((a + 2 : ℕ) : ℤ) := by
    push_cast
    omega
  have ht0 : 0 ≤ (a : ℤ) - ((nD : ℤ) - (nB : ℤ)) := by
    rw [ht_eq]
    exact Int.natCast_nonneg _
  have htdeg : (((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat) = a + 2 := by
    rw [ht_eq, Int.toNat_natCast]
  have hmdeg : ((a : ℤ)).toNat = a := Int.toNat_natCast a
  have eqToHom_cancel : ∀ {X Y : ModuleCat ℚ} (h : X = Y) (z : (Y : Type)),
      (@eqToHom (ModuleCat ℚ) _ _ _ h).hom
          ((@eqToHom (ModuleCat ℚ) _ _ _ h.symm).hom z) = z := by
    intro X Y h z
    subst h
    simp
  have eqToHom_comp_apply : ∀ {X Y Z : ModuleCat ℚ} (h : X = Y) (h' : Y = Z) (z : (X : Type)),
      (@eqToHom (ModuleCat ℚ) _ _ _ h').hom ((@eqToHom (ModuleCat ℚ) _ _ _ h).hom z) =
        (@eqToHom (ModuleCat ℚ) _ _ _ (h.trans h')).hom z := by
    intro X Y Z h h' z
    subst h
    subst h'
    rfl
  have heqmp : ∀ {M N : ModuleCat ℚ} (h : (M : Type) = (N : Type)) (h' : M = N) (x : M),
      Eq.mp h x = (@eqToHom (ModuleCat ℚ) _ _ _ h').hom x := by
    intro M N h h' x
    subst h'
    cases h
    rfl
  have cast_cohomologyMap : ∀ {p q : ℕ} (h : p = q)
      (z : Cohomology ℚ (TopCat.of B) p),
      (@eqToHom (ModuleCat ℚ) _ _ _
          (congrArg (fun i => Cohomology ℚ (TopCat.of D) i) h)).hom
        (cohomologyMap ℚ p j z) =
      cohomologyMap ℚ q j
        ((@eqToHom (ModuleCat ℚ) _ _ _
          (congrArg (fun i => Cohomology ℚ (TopCat.of B) i) h)).hom z) := by
    intro p q h z
    subst h
    simp
  have hnat_eq : ∀ (t' : ℕ) (ht' : t' = a + 2)
      (hsh' : ((a : ℤ)).toNat + nB = t' + nD),
      (@eqToHom (ModuleCat ℚ) _ _ _
          (congrArg (fun i => Cohomology ℚ (TopCat.of B) i) ht')).hom
        (complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j ((a : ℤ)).toNat t' hsh' x) =
      complexOrientedGysinPushforwardNat ℚ nD nB D B oD oB j ((a : ℤ)).toNat (a + 2)
        (by omega) x := by
    intro t' ht' hsh'
    subst ht'
    simp
  -- Cast `x` into the `Hq` carrier at `(a : ℤ)` used by the rational theorem.
  set x' : ↥(if _hm : 0 ≤ (a : ℤ) then Cohomology ℚ (TopCat.of D) ((a : ℤ).toNat)
      else ModuleCat.of ℚ PUnit) :=
    (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm).symm).hom x with hx'
  have hxa : (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom x' = x := by
    rw [hx']
    exact eqToHom_cancel _ _
  have h := codim_two_gysin_self_intersection nD nB 2 ⟨1, rfl⟩ hn D B oD oB j hj
  have hspec := h (a : ℤ) ((a : ℤ) - ((nD : ℤ) - (nB : ℤ))) rfl x'
  dsimp only [] at hspec
  simp only [dite_eq_left hm, dite_eq_left ht0, eqToHom_refl, ModuleCat.id_apply,
    LinearMap.comp_apply] at hspec
  have h2 := congrArg ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left ht0)).hom) hspec
  rw [eqToHom_cancel, eqToHom_cancel] at h2
  rw [complexOrientedGysinPushforward_nonneg ℚ nD nB D B oD oB j a hm ht0] at h2
  simp only [LinearMap.comp_apply] at h2
  rw [eqToHom_cancel, hxa] at h2
  have h3 := congrArg ((@eqToHom (ModuleCat ℚ) _ _ _
    (congrArg (fun i => Cohomology ℚ (TopCat.of D) i) htdeg)).hom) h2
  rw [cast_cohomologyMap htdeg] at h3
  have hnat_app := hnat_eq _ htdeg (by omega)
  rw [hnat_app] at h3
  rw [heqmp _ (congrArg (fun i => Cohomology ℚ (TopCat.of D) i)
    (show ((a : ℤ)).toNat + 2 = ((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat by omega))] at h3
  rw [eqToHom_comp_apply (congrArg (fun i => Cohomology ℚ (TopCat.of D) i)
      (show ((a : ℤ)).toNat + 2 = ((a : ℤ) - ((nD : ℤ) - (nB : ℤ))).toNat by omega))
    (congrArg (fun i => Cohomology ℚ (TopCat.of D) i) htdeg)] at h3
  exact h3

end HodgeAtoms
