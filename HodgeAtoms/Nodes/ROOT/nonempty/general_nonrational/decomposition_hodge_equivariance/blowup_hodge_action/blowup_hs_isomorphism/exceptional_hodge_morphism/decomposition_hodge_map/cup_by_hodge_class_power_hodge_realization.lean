module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import TauCeti.Algebra.DirectSum.Internal

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- In each nonnegative degree, the coefficient comparison identifies the pieces of a
rational Hodge structure on rational singular cohomology with the de Rham Hodge pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.hodge_realization"]
theorem cupByHodgeClassPowerHodgeRealization
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] :
    let X := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => X.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => X.singularCohomology BC ℂ BC n
    let hodge := (deRhamClass (E := Fin d → ℂ) (ComplexPoint Y)).2
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ X).1).hom
    ∀ (k : ℕ) (φ : (ℂ ⊗[ℚ] HQ k) →ₗ[ℂ] HC k),
      Function.Bijective φ →
      (∀ (z : ℂ) (x : HQ k), φ (z ⊗ₜ[ℚ] x) = z • ((j k).hom x : HC k)) →
      ∃ (hfin : FiniteDimensional ℚ (HQ k))
        (D : @RationalHodgeStructure (HQ k) _ _ hfin),
        (∀ (a b : ℕ) (hab : a + b = k),
          D.piece ((a : ℤ), (b : ℤ)) =
            Submodule.comap φ (hab ▸ hodge a b)) ∧
        (∀ pq : ℤ × ℤ,
          pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ (k : ℤ) → D.piece pq = ⊥) := by
  intro X BQ BC HQ HC hodge RQ j k φ hφbij hφ
  have hfin : FiniteDimensional ℚ (HQ k) := by
    haveI : FiniteDimensional ℚ
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
            (Opposite.op (TopCat.of (ComplexPoint Y)))) : Type) :=
      finiteDimensional_smoothProjectiveRationalBetti Y inferInstance k
    exact Module.Finite.equiv
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  have hintC : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal k) =>
        (Finset.mem_antidiagonal.mp i.property) ▸ hodge i.val.1 i.val.2) :=
    (hodgeDecomposition (ComplexPoint Y) k (complexPoint_projective_embedding Y d)).1
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y)
  have hfinite : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
    finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y
  let coeffCAt : ∀ n : ℕ,
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
        (Opposite.op T)) ≅
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
    fun n => (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (singularCochainULiftIso ℂ T).1.symm
  let cULAt : ∀ n : ℕ,
      ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) →ₛₗ[starRingEnd ℂ]
      ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
    fun n => (complexConjugation (ComplexPoint Y) hfinite n).1
  let c'At : ∀ n : ℕ, ↑(HC n) →ₛₗ[starRingEnd ℂ] ↑(HC n) := fun n =>
    { toFun := fun y => (coeffCAt n).inv.hom (cULAt n ((coeffCAt n).hom.hom y))
      map_add' := fun y₁ y₂ =>
        (congrArg (coeffCAt n).inv.hom
          ((congrArg (cULAt n) (map_add (coeffCAt n).hom.hom y₁ y₂)).trans
            (map_add (cULAt n) _ _))).trans (map_add (coeffCAt n).inv.hom _ _)
      map_smul' := fun z y =>
        (congrArg (coeffCAt n).inv.hom
          ((congrArg (cULAt n) (map_smulₛₗ (coeffCAt n).hom.hom z y)).trans
            (map_smulₛₗ (cULAt n) z _))).trans
          (map_smulₛₗ (coeffCAt n).inv.hom (starRingEnd ℂ z) _) }
  have hcancel : ∀ {R : Type} [CommRing R] {A B : ModuleCat R} (e : A ≅ B) (y : A),
      e.inv.hom (e.hom.hom y) = y := by
    intro R _ A B e y
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  have hcancel' : ∀ {R : Type} [CommRing R] {A B : ModuleCat R} (e : A ≅ B) (z : B),
      e.hom.hom (e.inv.hom z) = z := by
    intro R _ A B e z
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  let isoC := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) k).mapIso
    (singularCochainULiftIso ℂ T).1
  let isoQinv := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
    (singularCochainULiftIso ℚ T).1).inv
  let coeffChangeK := ((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 k).hom
  let jUL := ((rationalToComplexBettiCoefficients T).1.2.1 k).hom
  have hjC : ∀ x : HQ k, ((j k).hom x : HC k) =
      isoC.hom.hom (coeffChangeK (isoQinv.hom x)) := fun x => rfl
  have hcoeffCAt_hom : (coeffCAt k).hom = isoC.inv := by
    show ((HomologicalComplex.homologyFunctor _ _ k).mapIso
        (singularCochainULiftIso ℂ T).1.symm).hom =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) k).mapIso
        (singularCochainULiftIso ℂ T).1).inv
    simp
  have hjUL : ∀ y, jUL y = coeffChangeK y := fun y =>
    LinearMap.congr_fun
      (congrArg (fun f => f.hom) ((rationalToComplexBettiCoefficients T).property.2.1 k)) y
  have hK : ∀ x : HQ k, (coeffCAt k).hom.hom (((j k).hom x : HC k)) =
      jUL (isoQinv.hom x) := by
    intro x
    rw [hjC x, hcoeffCAt_hom]
    exact (hcancel (R := ℂ) isoC _).trans (hjUL (isoQinv.hom x)).symm
  have hfixUL : ∀ y, cULAt k (jUL y) = jUL y :=
    (complexConjugation (ComplexPoint Y) hfinite k).property.2.1
  have hfixC : ∀ x : HQ k, c'At k (((j k).hom x : HC k)) = ((j k).hom x : HC k) := by
    intro x
    have e1 : (coeffCAt k).inv.hom (cULAt k (jUL (isoQinv.hom x))) =
        (coeffCAt k).inv.hom (jUL (isoQinv.hom x)) :=
      congrArg (coeffCAt k).inv.hom (hfixUL (isoQinv.hom x))
    have e2 : (coeffCAt k).hom.hom (((j k).hom x : HC k)) = jUL (isoQinv.hom x) := hK x
    show (coeffCAt k).inv.hom
        (cULAt k ((coeffCAt k).hom.hom (((j k).hom x : HC k)))) = _
    rw [e2]
    exact e1.trans (by rw [← e2]; exact hcancel (R := ℂ) (coeffCAt k) _)
  let ωlin := (TauCeti.Hodge.latticeConjugation
    (TauCeti.isBaseChange_ratTensorMap ℂ (HQ k))).toEquiv.toLinearMap
  have hintertwine : ∀ t : ℂ ⊗[ℚ] HQ k, φ (ωlin t) = c'At k (φ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul z x =>
        have hω : ωlin (z ⊗ₜ[ℚ] x) = (starRingEnd ℂ z) ⊗ₜ[ℚ] x := by
          have h1 : ωlin = TauCeti.Hodge.latticeConj
              (TauCeti.isBaseChange_ratTensorMap ℂ (HQ k)) :=
            TauCeti.Hodge.latticeConjugation_toLinearMap _
          rw [h1]
          exact TauCeti.Hodge.latticeConj_ratTensorMap_tmul (HQ k) z x
        rw [hω, hφ, hφ]
        exact (congrArg (fun w : HC k => (starRingEnd ℂ z) • w) (hfixC x)).symm.trans
          (map_smulₛₗ (c'At k) z ((j k).hom x : HC k)).symm
    | add s t hs ht =>
        exact ((congrArg φ (map_add ωlin s t)).trans (map_add φ _ _)).trans
          ((congrArg₂ (· + ·) hs ht).trans ((map_add (c'At k) _ _).symm.trans
            (congrArg (fun w => c'At k w) (map_add φ s t).symm)))
  have htrCoeff : ∀ {m n : ℕ} (h : m = n)
      (W : Submodule ℂ ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m).obj (Opposite.op T))),
      (h ▸ W).map (coeffCAt n).hom.hom = h ▸ (W.map (coeffCAt m).hom.hom) := by
    intro m n h W
    cases h
    rfl
  have htrC : ∀ {m n : ℕ} (h : m = n)
      (W : Submodule ℂ ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) m).obj (Opposite.op T))),
      (h ▸ W).map (cULAt n) = h ▸ (W.map (cULAt m)) := by
    intro m n h W
    cases h
    rfl
  have htrans : ∀ {m n p : ℕ} (h1 : m = n) (h2 : n = p)
      (W : Submodule ℂ ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) m).obj (Opposite.op T))),
      h2 ▸ (h1 ▸ W) = (h1.trans h2) ▸ W := by
    intro m n p h1 h2 W
    cases h1
    cases h2
    rfl
  have hconj3 := (hodgeDecomposition (ComplexPoint Y) k
    (complexPoint_projective_embedding Y d)).2.2
  have h3 : ∀ a b : ℕ,
      ((hodge a b).map (coeffCAt (a + b)).hom.hom).map (cULAt (a + b)) =
        Submodule.map (σ₁₂ := RingHom.id ℂ) (coeffCAt (a + b)).hom.hom
          ((show b + a = a + b from Nat.add_comm b a) ▸ hodge b a) :=
    fun a b => hconj3 a b
  have hmapC' : ∀ W : Submodule ℂ (HC k),
      (W.map (c'At k)).map (coeffCAt k).hom.hom =
        (W.map (coeffCAt k).hom.hom).map (cULAt k) := by
    intro W
    have e1 : (W.map (c'At k)).map (coeffCAt k).hom.hom =
        W.map ((coeffCAt k).hom.hom.comp (c'At k)) :=
      (Submodule.map_comp (c'At k) (coeffCAt k).hom.hom W).symm
    have e2 : (W.map (coeffCAt k).hom.hom).map (cULAt k) =
        W.map ((cULAt k).comp (coeffCAt k).hom.hom) :=
      (Submodule.map_comp (coeffCAt k).hom.hom (cULAt k) W).symm
    rw [e1, e2]
    congr 1
    ext y
    show (coeffCAt k).hom.hom (c'At k y) = cULAt k ((coeffCAt k).hom.hom y)
    show (coeffCAt k).hom.hom
        ((coeffCAt k).inv.hom (cULAt k ((coeffCAt k).hom.hom y))) = _
    exact hcancel' (R := ℂ) (coeffCAt k) _
  have hswapG : ∀ (a b : ℕ) (hab : a + b = k),
      ((hab ▸ hodge a b).map (c'At k)) =
        (((Nat.add_comm b a).trans hab) ▸ hodge b a) := by
    intro a b hab
    have hinjC : Function.Injective (coeffCAt k).hom.hom :=
      (coeffCAt k).toLinearEquiv.injective
    apply Submodule.map_injective_of_injective hinjC
    have step : ((hab ▸ hodge a b).map (coeffCAt k).hom.hom).map (cULAt k) =
        (((Nat.add_comm b a).trans hab) ▸ hodge b a).map (coeffCAt k).hom.hom := by
      rw [htrCoeff hab, htrC hab, h3 a b,
        ← htrCoeff hab ((Nat.add_comm b a) ▸ hodge b a),
        htrans (Nat.add_comm b a) hab (hodge b a)]
    exact (hmapC' _).trans step
  let Gfull : ℤ × ℤ → Submodule ℂ (HC k) := fun pq =>
    if h : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k then
      h.2.2 ▸ hodge pq.1.toNat pq.2.toNat
    else ⊥
  let Ppiece : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] HQ k) := fun pq => (Gfull pq).comap φ
  have hcomapBot : (⊥ : Submodule ℂ (HC k)).comap φ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    simp only [Submodule.mem_comap, Submodule.mem_bot] at hx
    have hx0 : x = 0 := hφbij.injective (show φ x = φ 0 by rw [hx, map_zero])
    rw [hx0]
    exact Submodule.zero_mem _
  have hGfull_nat : ∀ (a b : ℕ) (hab : a + b = k),
      Gfull ((a : ℤ), (b : ℤ)) = hab ▸ hodge a b := by
    intro a b hab
    have hcond : (0 : ℤ) ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧
        ((a : ℤ).toNat + (b : ℤ).toNat = k) :=
      ⟨Int.natCast_nonneg a, Int.natCast_nonneg b, by simpa using hab⟩
    show (if h : 0 ≤ ((a : ℤ), (b : ℤ)).1 ∧ 0 ≤ ((a : ℤ), (b : ℤ)).2 ∧
        ((a : ℤ), (b : ℤ)).1.toNat + ((a : ℤ), (b : ℤ)).2.toNat = k then
        h.2.2 ▸ hodge ((a : ℤ), (b : ℤ)).1.toNat ((a : ℤ), (b : ℤ)).2.toNat else ⊥) = _
    rw [dite_eq_left hcond]
    exact rfl
  have hGfull_bot : ∀ pq : ℤ × ℤ,
      ¬(0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k) → Gfull pq = ⊥ := by
    intro pq h
    show (if h' : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k then
        h'.2.2 ▸ hodge pq.1.toNat pq.2.toNat else ⊥) = ⊥
    rw [dite_eq_right h]
  have hGfull_toNat : ∀ (pq : ℤ × ℤ)
      (h : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k),
      Gfull pq = h.2.2 ▸ hodge pq.1.toNat pq.2.toNat := by
    intro pq h
    exact dite_eq_left h
  have hintGant : DirectSum.IsInternal
      (fun i : ↥(Finset.antidiagonal k) => Gfull ((i.val.1 : ℤ), (i.val.2 : ℤ))) := by
    have heq : (fun i : ↥(Finset.antidiagonal k) => Gfull ((i.val.1 : ℤ), (i.val.2 : ℤ))) =
        (fun i : ↥(Finset.antidiagonal k) =>
          (Finset.mem_antidiagonal.mp i.property) ▸ hodge i.val.1 i.val.2) :=
      funext fun i => hGfull_nat i.val.1 i.val.2 (Finset.mem_antidiagonal.mp i.property)
    rw [heq]
    exact hintC
  have hintGfull : DirectSum.IsInternal Gfull := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hintGant ⊢
    obtain ⟨hindepG, hsupG⟩ := hintGant
    constructor
    · intro pq
      by_cases hcond : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k
      · have hGpq : Gfull pq =
            Gfull (((pq.1.toNat : ℕ) : ℤ), ((pq.2.toNat : ℕ) : ℤ)) := by
          rw [hGfull_toNat pq hcond, hGfull_nat pq.1.toNat pq.2.toNat hcond.2.2]
        have hleSup : (⨆ (j : ℤ × ℤ) (_ : j ≠ pq), Gfull j) ≤
            ⨆ (i : ↥(Finset.antidiagonal k))
              (_ : i ≠ ⟨(pq.1.toNat, pq.2.toNat),
                Finset.mem_antidiagonal.mpr hcond.2.2⟩),
              Gfull ((i.val.1 : ℤ), (i.val.2 : ℤ)) := by
          apply iSup₂_le
          intro j hjne
          by_cases hjcond : 0 ≤ j.1 ∧ 0 ≤ j.2 ∧ j.1.toNat + j.2.toNat = k
          · have hjG : Gfull j =
                Gfull (((j.1.toNat : ℕ) : ℤ), ((j.2.toNat : ℕ) : ℤ)) := by
              rw [hGfull_toNat j hjcond, hGfull_nat j.1.toNat j.2.toNat hjcond.2.2]
            rw [hjG]
            refine le_iSup_of_le
              (⟨(j.1.toNat, j.2.toNat), Finset.mem_antidiagonal.mpr hjcond.2.2⟩ :
                ↥(Finset.antidiagonal k)) ?_
            refine le_iSup_of_le ?_ le_rfl
            intro hcontra
            apply hjne
            have h1 : j.1.toNat = pq.1.toNat := congrArg (fun i : ↥(Finset.antidiagonal k) => i.val.1) hcontra
            have h2 : j.2.toNat = pq.2.toNat := congrArg (fun i : ↥(Finset.antidiagonal k) => i.val.2) hcontra
            exact Prod.ext (by omega) (by omega)
          · rw [hGfull_bot j hjcond]
            exact bot_le
        exact Disjoint.mono (le_of_eq hGpq) hleSup
          (hindepG ⟨(pq.1.toNat, pq.2.toNat), Finset.mem_antidiagonal.mpr hcond.2.2⟩)
      · rw [hGfull_bot pq hcond]
        exact disjoint_bot_left
    · rw [eq_top_iff, ← hsupG]
      apply iSup_le
      intro i
      exact le_iSup_of_le ((i.val.1 : ℤ), (i.val.2 : ℤ)) le_rfl
  have hintP : DirectSum.IsInternal Ppiece := by
    have he : Ppiece =
        fun pq => (Gfull pq).map (LinearEquiv.ofBijective φ hφbij).symm.toLinearMap := by
      funext pq
      show (Gfull pq).comap φ = (Gfull pq).map _
      rw [Submodule.map_equiv_eq_comap_symm]
      exact rfl
    rw [he]
    exact DirectSum.IsInternal.map_linearEquiv hintGfull _
  have hfinSupp : {pq | Ppiece pq ≠ ⊥}.Finite := by
    refine (Finset.finite_toSet
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).image
        (fun ab : ℕ × ℕ => ((ab.1 : ℤ), (ab.2 : ℤ))))).subset ?_
    intro pq hpq
    have hcond : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k := by
      by_contra hc
      apply hpq
      show (Gfull pq).comap φ = ⊥
      rw [hGfull_bot pq hc, hcomapBot]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(pq.1.toNat, pq.2.toNat), ⟨by omega, by omega⟩, ?_⟩
    exact Prod.ext (Int.toNat_of_nonneg hcond.1) (Int.toNat_of_nonneg hcond.2.1)
  have hconjP : ∀ pq : ℤ × ℤ, (Ppiece pq).map ωlin = Ppiece (pq.2, pq.1) := by
    intro pq
    by_cases hcond : 0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k
    · have hcond' : 0 ≤ pq.2 ∧ 0 ≤ pq.1 ∧ pq.2.toNat + pq.1.toNat = k :=
        ⟨hcond.2.1, hcond.1, by rw [Nat.add_comm]; exact hcond.2.2⟩
      have hcompφ : (φ.comp ωlin) = ((c'At k).comp φ) := LinearMap.ext hintertwine
      show ((Gfull pq).comap φ).map ωlin = (Gfull (pq.2, pq.1)).comap φ
      apply Submodule.map_injective_of_injective hφbij.injective
      have e1 : (((Gfull pq).comap φ).map ωlin).map φ =
          ((Gfull pq).comap φ).map (φ.comp ωlin) :=
        (Submodule.map_comp ωlin φ _).symm
      have e2 : ((Gfull pq).comap φ).map ((c'At k).comp φ) =
          (((Gfull pq).comap φ).map φ).map (c'At k) :=
        Submodule.map_comp φ (c'At k) _
      rw [e1, hcompφ, e2,
        Submodule.map_comap_eq_of_surjective hφbij.surjective,
        Submodule.map_comap_eq_of_surjective hφbij.surjective,
        hGfull_toNat pq hcond, hGfull_toNat (pq.2, pq.1) hcond']
      exact hswapG pq.1.toNat pq.2.toNat hcond.2.2
    · have hcond' : ¬(0 ≤ (pq.2, pq.1).1 ∧ 0 ≤ (pq.2, pq.1).2 ∧
          (pq.2, pq.1).1.toNat + (pq.2, pq.1).2.toNat = k) := by
        intro hc
        exact hcond ⟨hc.2.1, hc.1, by rw [Nat.add_comm]; exact hc.2.2⟩
      show ((Gfull pq).comap φ).map ωlin = (Gfull (pq.2, pq.1)).comap φ
      rw [hGfull_bot pq hcond, hGfull_bot (pq.2, pq.1) hcond', hcomapBot,
        Submodule.map_bot]
  refine ⟨hfin, ⟨Ppiece, hintP, hfinSupp, hconjP⟩, ?_, ?_⟩
  · intro a b hab
    show Ppiece ((a : ℤ), (b : ℤ)) = Submodule.comap φ (hab ▸ hodge a b)
    show (Gfull ((a : ℤ), (b : ℤ))).comap φ = Submodule.comap φ (hab ▸ hodge a b)
    rw [hGfull_nat a b hab]
  · intro pq hpq
    have hcond : ¬(0 ≤ pq.1 ∧ 0 ≤ pq.2 ∧ pq.1.toNat + pq.2.toNat = k) := by
      rintro ⟨h1, h2, h3⟩
      rcases hpq with h | h | h <;> omega
    show Ppiece pq = ⊥
    show (Gfull pq).comap φ = ⊥
    rw [hGfull_bot pq hcond, hcomapBot]

end HodgeAtoms
