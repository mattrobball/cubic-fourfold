module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power_cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.tate_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.coefficient_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power_hodge_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.zero_structure

import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct DirectSum

namespace HodgeAtoms

/- Transport the coefficient comparison along the cochain isomorphisms in both coefficients. -/
private theorem transportComplexCoefficients (X : TopCat.{0})
    (hfinite : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj X).homology n)) :
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => X.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => X.singularCohomology BC ℂ BC n
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ X).1).hom
    ∃ φ : ∀ n : ℕ, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n,
      (∀ n, Function.Bijective (φ n)) ∧
      (∀ n (z : ℂ) (x : HQ n), φ n (z ⊗ₜ[ℚ] x) = z • ((j n).hom x : HC n)) := by
  intro BQ BC HQ HC RQ j
  classical
  let coeff := fun n : ℕ => complexCoefficients X n
  let comparison := fun n : ℕ => ((coeff n).2.2.2.1 hfinite).1.choose
  let fromUnliftedQ := fun n : ℕ =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℚ X).1).symm.toLinearEquiv
  let toUnliftedC := fun n : ℕ =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ X).1).toLinearEquiv
  let transport : ∀ n, (ℂ ⊗[ℚ] HQ n) ≃ₗ[ℂ] HC n := fun n =>
    ((fromUnliftedQ n).baseChange ℚ ℂ _ _).trans
      ((comparison n).trans (toUnliftedC n))
  refine ⟨fun n => (transport n).toLinearMap, fun n => (transport n).bijective, ?_⟩
  intro n z x
  have hmap : (comparison n).toLinearMap = (coeff n).1.2 :=
    ((coeff n).2.2.2.1 hfinite).1.choose_spec
  have hβ : comparison n (z ⊗ₜ[ℚ] fromUnliftedQ n x) =
      z • (coeff n).1.1 (fromUnliftedQ n x) := by
    change (comparison n).toLinearMap _ = _
    rw [hmap]
    rfl
  have hj : (coeff n).1.1 = ((singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n).hom :=
    (congrArg Prod.fst (coeff n).2.1).trans
      (congrArg ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients X).2.2.1 n))
  change toUnliftedC n (comparison n (z ⊗ₜ[ℚ] fromUnliftedQ n x)) = _
  rw [hβ]
  calc
    _ = z • toUnliftedC n ((coeff n).1.1 (fromUnliftedQ n x)) :=
      (toUnliftedC n).map_smul z _
    _ = _ := by
      rw [hj]
      rfl

/-- Cup product with the `l`-th power of a rational class of Hodge type `(1,1)` is a
`ℚ`-linear map on rational singular cohomology, and on complex cohomology it sends the
Hodge component of type `(a,b)` into the component of type `(a+l,b+l)`. With the Tate
twist convention that the bidegree `(p,q)` piece of `D(m)` is the bidegree `(p+m,q+m)`
piece of `D`, this map is a morphism of rational Hodge structures from the twist by `-l`
of `H^n` to `H^{n+2l}`. In negative degree the groups are the zero vector space and the
map is zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power"]
theorem cupByHodgeClassPower
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : «def.projective_variety» Y.left Y.hom)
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
    hY = ⟨‹AlgebraicGeometry.IsIntegral Y.left›, ‹IsProjective Y.hom›⟩ ∧
    ∀ (c : HQ 2),
      ((j 2).hom c : HC 2) ∈ hodge 1 1 →
      ∃ φ : ∀ n : ℕ, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n,
        (∀ n, Function.Bijective (φ n)) ∧
        (∀ n (z : ℂ) (x : HQ n),
          φ n (z ⊗ₜ[ℚ] x) = z • ((j n).hom x : HC n)) ∧
        ∀ (l : ℕ) (n : ℤ),
          (0 ≤ n →
            let k := n.toNat
            let power := (singularCohomologyCupPower X (K := ℚ) c).1 l
            let cup : HQ k →ₗ[ℚ] HQ (2 * l + k) :=
              X.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ) (P := BQ)
                (λ_ _).inv (λ_ _).hom (2 * l) k (2 * l + k) rfl power
            let cupC : HC k →ₗ[ℂ] HC (2 * l + k) :=
              X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
                (λ_ _).inv (λ_ _).hom (2 * l) k (2 * l + k) rfl
                ((j (2 * l)).hom power : HC (2 * l))
            let H : ℕ → Type := fun m => HQ m
            (DirectSum.of H (2 * l) power = DirectSum.of H 2 c ^ l) ∧
            (∀ x : HQ k,
              ((j (2 * l + k)).hom (cup x) : HC (2 * l + k)) =
                cupC ((j k).hom x : HC k)) ∧
            (∀ (a b : ℕ) (hab : a + b = k),
              Submodule.map cupC (hab ▸ hodge a b) ≤
                ((by omega : (a + l) + (b + l) = 2 * l + k) ▸ hodge (a + l) (b + l))) ∧
            (∃ (hfin : FiniteDimensional ℚ (HQ k))
                (hfin' : FiniteDimensional ℚ (HQ (2 * l + k)))
                (Dn : @RationalHodgeStructure (HQ k) _ _ hfin)
                (Dt : @RationalHodgeStructure (HQ (2 * l + k)) _ _ hfin'),
              (∀ (a b : ℕ) (hab : a + b = k),
                Dn.piece ((a : ℤ), (b : ℤ)) =
                  Submodule.comap (φ k) (hab ▸ hodge a b)) ∧
              (∀ pq : ℤ × ℤ,
                pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ (k : ℤ) → Dn.piece pq = ⊥) ∧
              (∀ (p q : ℕ) (hpq : p + q = 2 * l + k),
                Dt.piece ((p : ℤ), (q : ℤ)) =
                  Submodule.comap (φ (2 * l + k)) (hpq ▸ hodge p q)) ∧
              (∀ pq : ℤ × ℤ,
                pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ ((2 * l + k : ℕ) : ℤ) →
                  Dt.piece pq = ⊥) ∧
              ∀ pq : ℤ × ℤ,
                ((TwistInvariance.tateTwist Dn (-(l : ℤ))).piece pq).map (cup.baseChange ℂ) ≤
                  Dt.piece pq)) ∧
          (n < 0 →
            let src := Fin 0 → ℚ
            let tgtDeg := n + 2 * (l : ℤ)
            (tgtDeg < 0 →
              ∃ D : RationalHodgeStructure src,
                (∀ pq : ℤ × ℤ, D.piece pq = ⊥) ∧
                ∀ pq : ℤ × ℤ,
                  ((TwistInvariance.tateTwist D (-(l : ℤ))).piece pq).map
                    ((0 : src →ₗ[ℚ] src).baseChange ℂ) ≤ D.piece pq) ∧
            (0 ≤ tgtDeg →
              ∃ (hfin : FiniteDimensional ℚ (HQ tgtDeg.toNat))
                (Ds : RationalHodgeStructure src)
                (Dt : @RationalHodgeStructure (HQ tgtDeg.toNat) _ _ hfin),
                (∀ pq : ℤ × ℤ, Ds.piece pq = ⊥) ∧
                (∀ (a b : ℕ) (hab : a + b = tgtDeg.toNat),
                  Dt.piece ((a : ℤ), (b : ℤ)) =
                    Submodule.comap (φ tgtDeg.toNat) (hab ▸ hodge a b)) ∧
                (∀ pq : ℤ × ℤ,
                  pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ tgtDeg → Dt.piece pq = ⊥) ∧
                ∀ pq : ℤ × ℤ,
                  ((TwistInvariance.tateTwist Ds (-(l : ℤ))).piece pq).map
                    ((0 : src →ₗ[ℚ] HQ tgtDeg.toNat).baseChange ℂ) ≤ Dt.piece pq)) := by
  intro X BQ BC HQ HC hodge RQ j
  refine ⟨rfl, ?_⟩
  obtain ⟨φ, hφbij, hφform⟩ :=
    transportComplexCoefficients X (finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y)
  intro c hc
  refine ⟨φ, hφbij, hφform, ?_⟩
  intro l n
  have hPowerType := cupByHodgeClassPowerCupCompatibility Y hY d c hc l
  have hReal (k : ℕ) :
      ∃ (hfin : FiniteDimensional ℚ (HQ k)) (D : @RationalHodgeStructure (HQ k) _ _ hfin),
        (∀ (a b : ℕ) (hab : a + b = k),
          D.piece ((a : ℤ), (b : ℤ)) = Submodule.comap (φ k) (hab ▸ hodge a b)) ∧
        (∀ pq : ℤ × ℤ,
          pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ (k : ℤ) → D.piece pq = ⊥) := by
    exact cupByHodgeClassPowerHodgeRealization Y d k (φ k) (hφbij k) (hφform k)
  constructor
  · intro hn k power cup cupC H
    have mem_transport {i j : ℕ} (e : i = j) (v : HC i) (P : Submodule ℂ (HC j)) :
        (e ▸ v) ∈ P ↔ v ∈ (e.symm ▸ P : Submodule ℂ (HC i)) := by
      cases e
      rfl
    have hShift (a b m k' p q : ℕ) (hm : l + l = m) (hk : a + b = k')
        (hp : l + a = p) (hq : l + b = q)
        (z : HC m) (hz : z ∈ (hm ▸ hodge l l : Submodule ℂ (HC m)))
        (v : HC k') (hv : v ∈ (hk ▸ hodge a b : Submodule ℂ (HC k'))) :
        X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
            (λ_ _).inv (λ_ _).hom m k' (m + k') rfl z v ∈
          ((by omega : p + q = m + k') ▸ hodge p q) := by
      subst m
      subst k'
      subst p
      subst q
      exact (mem_transport (Nat.add_add_add_comm l l a b) _ (hodge (l + a) (l + b))).mp
        ((cup_type_additive (E := Fin d → ℂ) (ComplexPoint Y)).1 l l a b ⟨z, hz⟩ ⟨v, hv⟩)
    have hType : ∀ (a b : ℕ) (hab : a + b = k),
        Submodule.map cupC (hab ▸ hodge a b) ≤
          ((by omega : (a + l) + (b + l) = 2 * l + k) ▸ hodge (a + l) (b + l)) := by
      intro a b hab w hw
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
      exact hShift a b (2 * l) k (a + l) (b + l) (by omega) hab
        (Nat.add_comm l a) (Nat.add_comm l b) _ ((mem_transport _ _ _).mp hPowerType) v hv
    have hComm : ∀ x : HQ k,
        ((j (2 * l + k)).hom (cup x) : HC (2 * l + k)) = cupC ((j k).hom x : HC k) :=
      cupByHodgeClassPowerCoefficientCommutation Y hY d c l k
    refine ⟨(singularCohomologyCupPower X (K := ℚ) c).2.2.2.1 l,
      hComm, hType, ?_⟩
    obtain ⟨hfin, Dn, hDn, hDn_zero⟩ := hReal k
    obtain ⟨hfin', Dt, hDt, hDt_zero⟩ := hReal (2 * l + k)
    refine ⟨hfin, hfin', Dn, Dt, ?_⟩
    refine ⟨hDn, hDn_zero, hDt, hDt_zero, ?_⟩
    exact cupByHodgeClassPowerTateAssembly Y hY d φ hφform l k cup cupC
      hComm hType hfin hfin' Dn Dt hDn hDn_zero hDt hDt_zero
  · intro hn src tgtDeg
    obtain ⟨D₀, hD₀⟩ := cupByHodgeClassPowerZeroStructure
    constructor
    · intro _
      refine ⟨D₀, hD₀, fun pq => ?_⟩
      simp [LinearMap.baseChange_zero]
    · intro htgt
      obtain ⟨hfin, Dt, hDt, hDt_zero⟩ := hReal tgtDeg.toNat
      refine ⟨hfin, D₀, Dt, hD₀, hDt, ?_, fun pq => ?_⟩
      · intro pq hpq
        apply hDt_zero pq
        rwa [Int.toNat_of_nonneg htgt]
      · simp [LinearMap.baseChange_zero]

end HodgeAtoms
