module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
import HodgeAtoms.Nodes.Concepts.complex_oriented_gysin_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.coefficient_naturality.gysin_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The Gysin pushforward alone, for an arbitrary rational class `γ` of degree `t - 2` on
the divisor `D`: applying `cochainModelComparison ℚ` and then
`rationalToComplexCohomology` on the blowup, in degree `t`, to the exact `Eq.mp`-wrapped
integer Gysin pushforward of `γ` from `underlying_q_bijection.v1` gives the complex Betti
oriented Gysin pushforward from degree `t - 2` to degree `t` of the compared class. The
real dimensions and the ambient charted space with its orientation are abstract, subject
only to the dimension drop `nR = dR + 2`. -/
@[blueprint "exceptional_term_gysin_pushforward"]
theorem exceptionalTermGysinPushforward
    {D B : Type} [TopologicalSpace D] [T2Space D]
    [TopologicalSpace B] [T2Space B]
    {dR nR : ℕ} [ChartedSpace (Fin dR → ℝ) D] [ChartedSpace (Fin nR → ℝ) B]
    [CompactSpace D] [CompactSpace B]
    (oD : TauCeti.HomologicalOrientation D (Fin dR → ℝ) dR)
    (oB : TauCeti.HomologicalOrientation B (Fin nR → ℝ) nR)
    (hdim : nR = dR + 2)
    (j : TopCat.of D ⟶ TopCat.of B)
    (t : ℕ) (ht : 2 ≤ t) (γ : Cohomology ℚ (TopCat.of D) (t - 2)) :
    let gysin : Cohomology ℚ (TopCat.of B) t :=
      Eq.mp (by
        have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
        have htarget : (0 : ℤ) ≤ (t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ)) := by omega
        have hout : (((t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ))).toNat) = t := by omega
        simp only [dite_eq_left htarget, hout])
        (complexOrientedGysinPushforward ℚ dR nR D B oD oB j (t - 2 : ℤ)
          (Eq.mp (by
            have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
            have hin : ((t - 2 : ℤ).toNat) = t - 2 := by omega
            simp only [dite_eq_left hm, hin]) γ))
    rationalToComplexCohomology (TopCat.of B) t
        ((cochainModelComparison ℚ (TopCat.of B) t).hom gysin)
      = bettiOrientedGysinPushforward ℂ dR nR D B oD oB j (t - 2) t (by omega)
          (rationalToComplexCohomology (TopCat.of D) (t - 2)
            ((cochainModelComparison ℚ (TopCat.of D) (t - 2)).hom γ)) := by
  intro gysin
  set aQ := (cochainModelComparison ℚ (TopCat.of D) (t - 2)).hom γ with haQdef
  have heqmp : ∀ {M N : ModuleCat ℚ} (h : (M : Type) = (N : Type)) (h' : M = N) (x : M),
      Eq.mp h x = (@eqToHom (ModuleCat ℚ) _ M N h').hom x := by
    intro M N h h' x
    subst h'
    cases h
    rfl
  have hshift : (t - 2) + nR = t + dR := by omega
  have hmI : (0 : ℤ) ≤ (t : ℤ) - 2 := by omega
  have htI : (0 : ℤ) ≤ ((t : ℤ) - 2) - ((dR : ℤ) - (nR : ℤ)) := by omega
  have hmNat : ((t : ℤ) - 2).toNat = t - 2 := by omega
  have htNat : (((t : ℤ) - 2) - ((dR : ℤ) - (nR : ℤ))).toNat = t := by omega
  have h'_in : Cohomology ℚ (TopCat.of D) (t - 2) =
      (if _hm : (0 : ℤ) ≤ (t : ℤ) - 2 then
        Cohomology ℚ (TopCat.of D) ((t : ℤ) - 2).toNat
      else ModuleCat.of ℚ PUnit) := by
    simp only [dite_eq_left hmI, hmNat]
  have h'_out : (if _ht : (0 : ℤ) ≤ ((t : ℤ) - 2) - ((dR : ℤ) - (nR : ℤ)) then
        Cohomology ℚ (TopCat.of B) (((t : ℤ) - 2) - ((dR : ℤ) - (nR : ℤ))).toNat
      else ModuleCat.of ℚ PUnit) =
      Cohomology ℚ (TopCat.of B) t := by
    simp only [dite_eq_left htI, htNat]
  have htransport := complexOrientedGysinTransport ℚ dR nR D B oD oB j ((t : ℤ) - 2) hmI htI
  dsimp only at htransport
  have hnat : ∀ (m' t' : ℕ) (hm' : m' = t - 2) (ht' : t' = t) (hsh' : m' + nR = t' + dR)
      (hin : Cohomology ℚ (TopCat.of D) m' = Cohomology ℚ (TopCat.of D) (t - 2))
      (hout : Cohomology ℚ (TopCat.of B) t' = Cohomology ℚ (TopCat.of B) t)
      (x : Cohomology ℚ (TopCat.of D) (t - 2)),
      (@eqToHom (ModuleCat ℚ) _ _ _ hout).hom
        (complexOrientedGysinPushforwardNat ℚ dR nR D B oD oB j m' t' hsh'
          ((@eqToHom (ModuleCat ℚ) _ _ _ hin.symm).hom x))
      = complexOrientedGysinPushforwardNat ℚ dR nR D B oD oB j (t - 2) t hshift x := by
    intro m' t' hm' ht' hsh' hin hout x
    subst hm'
    subst ht'
    rfl
  have hgysin : gysin =
      complexOrientedGysinPushforwardNat ℚ dR nR D B oD oB j (t - 2) t hshift γ := by
    change Eq.mp (by
        have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
        have htarget : (0 : ℤ) ≤ (t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ)) := by omega
        have hout : (((t - 2 : ℤ) - ((dR : ℤ) - (nR : ℤ))).toNat) = t := by omega
        simp only [dite_eq_left htarget, hout])
        (complexOrientedGysinPushforward ℚ dR nR D B oD oB j (t - 2 : ℤ)
          (Eq.mp (by
            have hm : (0 : ℤ) ≤ (t - 2 : ℤ) := by omega
            have hin : ((t - 2 : ℤ).toNat) = t - 2 := by omega
            simp only [dite_eq_left hm, hin]) γ)) = _
    rw [heqmp _ h'_out, heqmp _ h'_in, htransport]
    simp only [LinearMap.comp_apply]
    simp only [← ModuleCat.comp_apply, eqToHom_trans]
    exact hnat _ _ hmNat htNat _
      ((h'_in.trans (dite_eq_left hmI)).symm) ((dite_eq_left htI).symm.trans h'_out) γ
  have he_cochain : ∀ (T : TopCat.{0}) (n : ℕ) (x : Cohomology ℚ T n),
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv
        ((cochainModelComparison ℚ T n).hom x) = x := by
    intro T n x
    simp [cochainModelComparison_eq_homologyMapIso, HomologicalComplex.homologyMapIso]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
    rfl
  have heX : ∀ (K : Type) [CommRing K]
      (α : (TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (t - 2)),
      let eD := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
        (t - 2)).mapIso (bettiHcCochainIso K (TopCat.of D))).toLinearEquiv
      let eX := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
        t).mapIso (bettiHcCochainIso K (TopCat.of B))).toLinearEquiv
      eX (bettiOrientedGysinPushforward K dR nR D B oD oB j (t - 2) t hshift α) =
        complexOrientedGysinPushforwardNat K dR nR D B oD oB j (t - 2) t hshift (eD α) := by
    intro K _ α eD eX
    dsimp only [bettiOrientedGysinPushforward]
    change eX (eX.symm _) = _
    rw [eX.apply_symm_apply]
    have hm0 : (0 : ℤ) ≤ ((t - 2 : ℕ) : ℤ) := by omega
    have ht0 : (0 : ℤ) ≤ ((t - 2 : ℕ) : ℤ) - ((dR : ℤ) - (nR : ℤ)) := by omega
    have hcog : complexOrientedGysinPushforward K dR nR D B oD oB j ((t - 2 : ℕ) : ℤ) =
        (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left ht0).symm).hom.comp
          ((complexOrientedGysinPushforwardNat K dR nR D B oD oB j (((t - 2 : ℕ) : ℤ)).toNat
            ((((t - 2 : ℕ) : ℤ)) - ((dR : ℤ) - (nR : ℤ))).toNat (by omega)).comp
            (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left hm0)).hom) := by
      simp only [complexOrientedGysinPushforward, dite_eq_left hm0, dite_eq_left ht0]
    rw [hcog]
    simp only [LinearMap.comp_apply]
    have hsrc : ∀ (x0 : Cohomology K (TopCat.of D) (t - 2)),
        (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left hm0)).hom
          ((@eqToHom (ModuleCat K) _ _ _
            (by simp [hm0] : (if _hm : (0 : ℤ) ≤ ((t - 2 : ℕ) : ℤ) then
              Cohomology K (TopCat.of D) (((t - 2 : ℕ) : ℤ)).toNat else ModuleCat.of K PUnit) =
              Cohomology K (TopCat.of D) (t - 2)).symm).hom x0) = x0 := by
      intro x0
      rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    have hteq :
        (if ht : (0 : ℤ) ≤ ((t - 2 : ℕ) : ℤ) - ((dR : ℤ) - (nR : ℤ)) then
          Cohomology K (TopCat.of B) ((((t - 2 : ℕ) : ℤ)) - ((dR : ℤ) - (nR : ℤ))).toNat
        else ModuleCat.of K PUnit) =
          Cohomology K (TopCat.of B) ((((t - 2 : ℕ) : ℤ)) - ((dR : ℤ) - (nR : ℤ))).toNat :=
      dite_eq_left ht0
    have htgt : ∀ (y : Cohomology K (TopCat.of B)
        ((((t - 2 : ℕ) : ℤ)) - ((dR : ℤ) - (nR : ℤ))).toNat),
        (@eqToHom (ModuleCat K) _ _ _ hteq).hom
          ((@eqToHom (ModuleCat K) _ _ _ hteq.symm).hom y) = y := by
      intro y
      rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    rw [hsrc, htgt]
    have hnat_eq : ∀ (t' : ℕ) (ht' : t' = t) (hsh' : (t - 2) + nR = t' + dR),
        (@eqToHom (ModuleCat K) _ _ _
          (congrArg (fun n => Cohomology K (TopCat.of B) n) ht')).hom
          (complexOrientedGysinPushforwardNat K dR nR D B oD oB j (t - 2) t' hsh' (eD α)) =
          complexOrientedGysinPushforwardNat K dR nR D B oD oB j (t - 2) t hshift (eD α) := by
      intro t' ht' hsh'
      subst ht'
      simp
    exact hnat_eq ((((t - 2 : ℕ) : ℤ)) - ((dR : ℤ) - (nR : ℤ))).toNat (by omega) (by omega)
  have hbettiQ : bettiOrientedGysinPushforward ℚ dR nR D B oD oB j (t - 2) t hshift aQ =
      (cochainModelComparison ℚ (TopCat.of B) t).hom gysin := by
    have h := heX ℚ aQ
    dsimp only at h
    rw [haQdef, he_cochain] at h
    rw [← hgysin] at h
    apply ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) t).mapIso
      (bettiHcCochainIso ℚ (TopCat.of B))).toLinearEquiv.injective
    rw [h]
    exact (he_cochain (TopCat.of B) t gysin).symm
  have hcoeff : ∀ (T : TopCat.{0}) (n : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℂ T).1).hom
        (((rationalToComplexBettiCoefficients T).1.2.1 n)
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ T).1).inv x)))
      = rationalToComplexCohomology T n x := by
    intro T n x
    rw [rationalToComplexCohomology_apply, (rationalToComplexBettiCoefficients T).2.2.1 n]
    simp [Functor.mapIso_inv, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    rfl
  have hCN := coefficientNaturality_gysin dR nR D B oD oB j (t - 2) t hshift aQ
  dsimp only at hCN
  rw [hcoeff, hcoeff] at hCN
  rw [← hbettiQ]
  exact hCN

end HodgeAtoms
