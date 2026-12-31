module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Hironaka.Algebra.Proj.BaseChange

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- The base change of a closed subscheme of `ℙ^N_R` to a field `K` factors through
`ℙ^N_K` as a closed immersion, and the pulled-back twisting sheaf compares with
`𝒪_{ℙ^N_K}(1)`. -/
@[blueprint "proj_base_change_closed_immersion_factor"]
theorem closedImmersion_proj_baseChange_factor
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (t : Spec (.of K) ⟶ Spec (.of R))
    (ht : t = Spec.map (CommRingCat.ofHom (algebraMap R K))) (N : ℕ)
    {Y T : Scheme.{u}} [Y.Over (Spec (.of R))] [T.Over (Spec (.of K))]
    (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    [IsClosedImmersion i]
    (hi : i ≫ Proj.projToSpec (Fin (N + 1)) R = Y ↘ Spec (.of R))
    (p : T ⟶ Y)
    (hp : IsPullback p (T ↘ Spec (.of K)) (Y ↘ Spec (.of R)) t)
    (L : InvertibleSheaf T)
    (hL : Nonempty (L.obj ≅ (Scheme.Modules.pullback (p ≫ i)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) 1))) :
    ∃ j0 : T ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K),
      IsClosedImmersion j0 ∧
      j0 ≫ Proj.projToSpec (Fin (N + 1)) K = T ↘ Spec (.of K) ∧
      j0 ≫ Proj.projMap (Fin (N + 1)) R K = p ≫ i ∧
      Nonempty (L.obj ≅ (Scheme.Modules.pullback j0).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1)) := by
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L.obj := L.property
  -- The base-changed closed immersion j0 : T ⟶ ℙ^N_K.
  have hcomm : (p ≫ i) ≫ Proj.projToSpec (Fin (N + 1)) R = (T ↘ Spec (.of K)) ≫ t := by
    rw [Category.assoc, hi]
    exact hp.w
  have hB := Proj.isPullback_projMap (Fin (N + 1)) R K
  rw [← ht] at hB
  obtain ⟨j0, hj0fst, hj0snd⟩ : ∃ j0 : T ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K),
      j0 ≫ Proj.projToSpec (Fin (N + 1)) K = T ↘ Spec (.of K) ∧
        j0 ≫ Proj.projMap (Fin (N + 1)) R K = p ≫ i :=
    ⟨hB.lift (T ↘ Spec (.of K)) (p ≫ i) hcomm.symm,
      hB.lift_fst (T ↘ Spec (.of K)) (p ≫ i) hcomm.symm,
      hB.lift_snd (T ↘ Spec (.of K)) (p ≫ i) hcomm.symm⟩
  have hD : IsPullback p j0 i (Proj.projMap (Fin (N + 1)) R K) :=
    (hB.flip.paste_vert_iff hj0snd.symm).mp (by rw [hj0fst, hi]; exact hp)
  haveI : IsClosedImmersion j0 := by
    rw [← hD.isoPullback_hom_snd]
    infer_instance
  -- Compare twisting sheaves: L.obj ≅ j0^* 𝒪_K(1).
  obtain ⟨e0⟩ := hL
  have hfR : ∀ r : R,
      Proj.gradedMap (σ := Fin (N + 1)) R K ((algebraMap R (MvPolynomial (Fin (N + 1)) R)) r) =
        (algebraMap R (MvPolynomial (Fin (N + 1)) K)) r := fun r => by
    simp [Proj.gradedMap_apply]
  haveI htwist : IsIso (Proj.pullbackTwistingSheafMap (Proj.gradedMap (σ := Fin (N + 1)) R K)
      (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) R K) 1) := by
    refine Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange
      (Proj.gradedMap (σ := Fin (N + 1)) R K)
      (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) R K) hfR ?_ 1
    convert (show IsBaseChange K
        (MvPolynomial.mapAlgHom (σ := Fin (N + 1)) (Algebra.ofId R K)).toLinearMap from by
        apply IsBaseChange.of_equiv
          (MvPolynomial.algebraTensorAlgEquiv (σ := Fin (N + 1)) R K).toLinearEquiv
        intro p'
        simp) using 1
    apply LinearMap.ext
    intro p'
    simp [Proj.gradedMap_apply]
  have e3 : (Scheme.Modules.pullback (Proj.projMap (Fin (N + 1)) R K)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1 :=
    @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap (Proj.gradedMap (σ := Fin (N + 1)) R K) (Proj.irrelevant_le_map_gradedMap (Fin (N + 1)) R K) 1) htwist
  have e0' : L.obj ≅ (Scheme.Modules.pullback (j0 ≫ Proj.projMap (Fin (N + 1)) R K)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) 1) := by
    rw [hj0snd]
    exact e0
  have eL : L.obj ≅ (Scheme.Modules.pullback j0).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) :=
    e0' ≪≫ ((Scheme.Modules.pullbackComp j0 (Proj.projMap (Fin (N + 1)) R K)).app _).symm ≪≫
      (Scheme.Modules.pullback j0).mapIso e3
  -- Coordinate sections pulled back to T.
  refine ⟨j0, ?_, hj0fst, hj0snd, ⟨eL⟩⟩
  rw [← hD.isoPullback_hom_snd]
  infer_instance

end HodgeAtoms
