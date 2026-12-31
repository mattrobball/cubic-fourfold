module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- On the summand with index `j`, the finite Künneth isomorphism of a trivial action is, in the
stabilized Borel cohomology ring, the ordinary class times the `j`-th power of the
equivariant parameter. -/
theorem kunnethMapBijective_choose_of
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (k : ℕ) (j : {j : ℕ // j ≤ k ∧ 2 * j ≤ k})
    (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
      (k - 2 * j.1)) :
    DirectSum.of (fun d : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)) k
        ((kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k
          (DirectSum.of (fun i : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
              (k - 2 * i.1) : Type)) j a)) =
      ordinaryToBorelCohomology F htriv
          (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) d : Type)) (k - 2 * j.1) a) *
        borelLambda F ℂ ^ j.1 := by
  classical
  let G : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} → Type := fun i =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * i.1) : Type)
  obtain ⟨lamM, hrep, hgen, -⟩ :=
    (kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose_spec
  let K := (kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose
  let B := borelApproximation F k
  let L : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection F k)) 2).hom
      (weightOneChernClass k)
  have hLam : lamM k = L := by
    let P : TopCat := TopCat.of (TauCeti.ComplexProjectiveSpace k)
    let q : B ⟶ P := TopCat.ofHom (finiteModelProjectiveProjection F k)
    let CP := P.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
    let CB := B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
    obtain ⟨φ, hφ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective CP 2
      (weightOneChernClass k)
    obtain ⟨ψ, hψ, hvalues⟩ := hrep k φ hφ
    let c := TopCat.singularCochainComplexMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) q
    have hcochain : CB.iCycles 2 (HomologicalComplex.cyclesMap c 2 φ) =
        (c.f 2) (CP.iCycles 2 φ) := by
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]
      rfl
    have hcycles : ψ = HomologicalComplex.cyclesMap c 2 φ := by
      apply HomologicalComplex.moduleCat_iCycles_injective CB 2
      apply (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.toSSet.obj B) 2).injective
      funext σ
      rw [hcochain, TopCat.singularCochainComplexMap_f_apply,
        TauCeti.cochainValuesEquiv_chainComplexMap]
      have hv := hvalues σ
      dsimp only at hv ⊢
      have ht : ((TopCat.of (TauCeti.ComplexProjectiveSpace k)).toSSetObjEquiv
          (.op (SimplexCategory.mk 2))).symm
            ((finiteModelProjectiveProjection F k).comp
              ((B.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ)) =
          (TopCat.toSSet.map q).app (.op (SimplexCategory.mk 2)) σ := by
        apply ((TopCat.of (TauCeti.ComplexProjectiveSpace k)).toSSetObjEquiv
          (.op (SimplexCategory.mk 2))).injective
        rw [Equiv.apply_symm_apply, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        rfl
      change TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj B) 2 (CB.iCycles 2 ψ) σ =
        TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
          (TopCat.toSSet.obj P) 2 (CP.iCycles 2 φ)
          (((P.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm)
            ((finiteModelProjectiveProjection F k).comp
              ((B.toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ))) at hv
      rw [ht] at hv
      exact hv
    have hclass : CB.homologyπ 2 (HomologicalComplex.cyclesMap c 2 φ) = L := by
      dsimp only [L]
      rw [← hφ, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality]
      rfl
    exact hψ.symm.trans (hcycles ▸ hclass)
  have hpow (r : ℕ) :
      Nat.rec (((B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ 0) (B.constSingularCocycle ℂ (𝟙 _)))
        (fun s previous => B.singularCup ℂ (λ_ _).inv (λ_ _).hom
          (2 * s) 2 (2 * (s + 1)) (by omega) previous (lamM k)) r =
      (singularCohomologyCupPower B L).val r := by
    induction r with
    | zero => exact (singularCohomologyCupPower B L).property.1.symm
    | succ r ih =>
      rw [(singularCohomologyCupPower B L).property.2.1 r]
      dsimp only [Nat.rec]
      rw [ih, hLam]
  have hcup : (K k k) (DirectSum.of G j a) =
      B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * j.1) (k - 2 * j.1) k
        (by have := j.2.2; omega) ((singularCohomologyCupPower B L).val j.1)
        ((TopCat.singularCohomologyMap (finiteModelProjection F htriv k)
          (k - 2 * j.1)).hom a) := by
    rw [hgen k k j a, hpow]
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit
      (C := ModuleCat.{0} ℂ) B ℂ (μ := (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom)
      (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
        Category.comp_id])
      (p := k - 2 * j.1) (q := 2 * j.1) (n := k)
      (by have := j.2.2; omega)
      ((TopCat.singularCohomologyMap (finiteModelProjection F htriv k)
        (k - 2 * j.1)).hom a) ((singularCohomologyCupPower B L).val j.1)
    have heven : Even ((k - 2 * j.1) * (2 * j.1)) := ⟨(k - 2 * j.1) * j.1, by ring⟩
    rw [heven.neg_one_pow, one_zsmul] at hcomm
    exact hcomm.symm
  refine (congrArg (DirectSum.of (fun d : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) F d : Type)) k) hcup).trans ?_
  exact (borelLambda_pow_mul_ordinary F htriv (k - 2 * j.1) j.1 k
    (by have := j.2.2; omega) a).symm

end HodgeAtoms
