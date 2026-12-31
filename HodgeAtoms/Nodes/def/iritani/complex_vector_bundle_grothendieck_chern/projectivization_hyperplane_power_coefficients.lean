module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.coefficient_change_cup
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Cohomology
import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.CategoryTheory.Linear.Int

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

open AlgebraicTopology MonoidalCategory
open scoped DirectSum

/-- Transfer a unit pairing to the new coefficients, using the pair with empty subspace. -/
private theorem chernPairing {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k)
    (X : TopCat.{0}) (n : ℕ) :
    let U := ModuleCat.of R (ULift.{0} R)
    let B := ModuleCat.of k k
    let e := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k X).1
    ∀ (a : X.singularCohomology U R U n)
      (z : ((singularHomologyFunctor (ModuleCat.{0} R) n).obj U).obj X),
      ((X.singularKronecker (R := U) (M := U) R n a).hom z).down = 1 →
      ∃ L : X.singularCohomology B k B n →ₗ[k] k,
        L (e.hom (((singularCoefficientChange φ X).1.2 n).hom a)) = 1 := by
  intro U B e a z hz
  let P := TopPair.ofSubset (X := X) ∅
  have : IsEmpty P.snd := Set.isEmpty_coe_sort.mpr rfl
  let u := asIso (P.singularCohomologyπ U R U n)
  let v := asIso (P.singularCohomologyπ B k B n)
  let b := u.inv a
  have hb : P.singularCohomologyπ U R U n b = a := u.inv_hom_id_apply a
  let y := P.singularHomologyπ U n z
  have hy : ((P.singularKronecker (R := U) (M := U) R n b).hom y).down = 1 := by
    have h := P.singularKronecker_singularCohomologyπ_apply R n b z
    rw [hb] at h
    exact (congrArg ULift.down h.symm).trans hz
  let w : ↥(P.singularHomology B n) :=
    (HomologicalComplex.homologyMap
        (SSetPair.restrictScalarsChainMap φ (ModuleCat.uliftUnitToRestrictScalars φ)
          (TopPair.toSSetPair.obj P)) n ≫
      (((P.singularChainComplex B).sc n).mapHomologyIso (ModuleCat.restrictScalars φ)).hom) y
  let c : P.singularCohomology B k B n := ((singularRelativeCoefficientChange φ P).1.2 n).hom b
  have hc : v.hom c = e.hom (((singularCoefficientChange φ X).1.2 n).hom a) := by
    have h := ConcreteCategory.congr_hom
      (singularRelativeCoefficientChange_singularCohomologyπ φ P n) b
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    rw [← hb]
    exact h.symm
  let K := P.singularKronecker (R := B) (M := B) k n
  have hw : (K c).hom w = 1 := by
    refine (singularKronecker_singularRelativeCoefficientChange φ P n b y).trans ?_
    rw [hy, map_one]
  refine ⟨(LinearMap.applyₗ w).comp ((ModuleCat.homLinearEquiv (S := k)).toLinearMap.comp
    (K.comp v.inv.hom)), ?_⟩
  rw [← hc]
  change (K (v.inv (v.hom c))).hom w = 1
  exact (congrArg (fun t : P.singularCohomology B k B n => (K t).hom w)
    (v.hom_inv_id_apply c)).trans hw

/-- An element of a cyclic module detected by a linear functional of value one is a basis. -/
private theorem chernCyclic {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (x v : M) (hv : ∀ y : M, ∃ b : k, b • v = y)
    (L : M →ₗ[k] k) (hx : L x = 1) :
    Function.Bijective (LinearMap.toSpanSingleton k M x) := by
  constructor
  · intro a b h
    have e := congrArg L h
    rwa [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul,
      map_smul, hx, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e
  · obtain ⟨a, ha⟩ := hv x
    have h : a * L v = 1 := by rw [← smul_eq_mul, ← map_smul, ha, hx]
    have he : L v • x = v := by rw [← ha, smul_smul, mul_comm, h, one_smul]
    intro y
    obtain ⟨b, hb⟩ := hv y
    exact ⟨b * L v, by rw [LinearMap.toSpanSingleton_apply, ← smul_smul, he, hb]⟩

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- The powers of the hyperplane class after coefficient change generate the even groups
of a complex projective space freely, up to its top degree. -/
@[blueprint "projectivization_hyperplane_power_coefficients"]
theorem projectivization_hyperplanePower_bijective
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (k : Type) [CommRing k] (i : Fin (Module.finrank ℂ F)) :
    let X := TopCat.of (Projectivization ℂ F)
    let h := (X.uliftIntegralCohomologyIso 2).inv (Projectivization.hyperplaneClass F)
    let u := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k X).1
    let hK := u.hom.hom (((singularCoefficientChange (Int.castRingHom k) X).1.2 2).hom h)
    let x : OrdinaryCohomologyRing (Projectivization ℂ F) k :=
      DirectSum.of (fun n : ℕ => (X.singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) n : Type)) 2 hK
    Function.Bijective (LinearMap.toSpanSingleton k _ ((x ^ i.val) (2 * i.val))) := by
  intro X h u hK x
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank ℂ F = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt i.isLt)).symm⟩
  let A := TopCat.of (TauCeti.ComplexProjectiveSpace m)
  let φ : A ≅ X := TopCat.isoOfHomeo (Projectivization.complexProjectiveSpaceHomeomorph hm)
  let B := ModuleCat.of k k
  let H (n : ℕ) : Type := X.singularCohomology B k B n
  let f (n : ℕ) (a : X.integralCohomology n) : H n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k X).1).hom
        (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom
          ((X.uliftIntegralCohomologyIso n).inv a))
  let D := X.evenIntegralCohomologyOf 1 (Projectivization.hyperplaneClass F)
  have basis (j : ℕ) (hj : j ≤ m) :
      Function.Bijective (LinearMap.toSpanSingleton k (H (2 * j)) (f (2 * j) ((D ^ j) j))) := by
    let d := 2 * j
    let U := ModuleCat.of ℤ (ULift.{0} ℤ)
    let a := (X.uliftIntegralCohomologyIso d).inv ((D ^ j) j)
    have hz : ∃ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj U).obj X,
        ((X.singularKronecker (R := U) (M := U) ℤ d a).hom z).down = 1 := by
      let t := (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj U).mapIso φ).symm ≪≫
        TauCeti.ComplexProjectiveSpace.singularHomologyIso U hj
      have := Projectivization.projective_singularHomology (V := F) U hm
      obtain ⟨w, hw⟩ := (X.singularKronecker_bijective_of_projective_homology U U d).2 t.hom
      obtain ⟨l, hl⟩ := (Projectivization.bijective_zsmul_hyperplaneClass_pow hm hj).2
        ((X.uliftIntegralCohomologyIso d).hom w)
      have ha : l • a = w := by
        change l • (X.uliftIntegralCohomologyIso d).inv.hom ((D ^ j) j) = w
        rw [← map_zsmul]
        exact (congrArg (X.uliftIntegralCohomologyIso d).inv hl).trans
          ((X.uliftIntegralCohomologyIso d).hom_inv_id_apply w)
      let z := t.inv (ULift.up 1)
      refine ⟨l • z, ?_⟩
      let K := X.singularKronecker (R := U) (M := U) ℤ d
      have hs : l • K a = t.hom :=
        (map_zsmul K l a).symm.trans ((congrArg K ha).trans hw)
      apply congrArg ULift.down
      calc
        (K a).hom (l • z) = l • (K a).hom z := map_zsmul _ _ _
        _ = (l • K a).hom z := by rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
        _ = t.hom z := congrArg (fun g => ModuleCat.Hom.hom g z) hs
        _ = ULift.up 1 := t.inv_hom_id_apply _
    obtain ⟨z, hz⟩ := hz
    obtain ⟨L, hL⟩ := chernPairing (Int.castRingHom k) X d a z hz
    let t := (((singularHomologyFunctor (ModuleCat.{0} k) d).obj B).mapIso φ).symm ≪≫
      TauCeti.ComplexProjectiveSpace.singularHomologyIso B hj
    have := Projectivization.projective_singularHomology (V := F) B hm
    let K := X.singularKronecker (R := B) (M := B) k d
    have hK' : Function.Bijective K := X.singularKronecker_bijective_of_projective_homology B B d
    obtain ⟨v, hv⟩ := hK'.2 t.hom
    refine chernCyclic _ v ?_ L hL
    intro y
    let b : k := (K y).hom (t.inv (1 : k))
    refine ⟨b, hK'.1 ?_⟩
    rw [map_smul, hv]
    ext z
    change b * t.hom z = (K y).hom z
    rw [mul_comm]
    change (t.hom z : k) • (K y).hom (t.inv.hom (1 : k)) = _
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    exact congrArg (K y).hom (t.hom_inv_id_apply z)
  have unit : f 0 X.integralCohomologyOne = X.singularCohomologyZeroOne (k := k) := by
    let e := f 0 X.integralCohomologyOne
    have hzero : (D ^ 0) 0 = X.integralCohomologyOne := by
      rw [pow_zero, ← X.evenIntegralCohomologyOf_one]
      exact DirectSum.of_eq_same _ _
    obtain ⟨r, hr⟩ := (basis 0 (Nat.zero_le m)).2 (X.singularCohomologyZeroOne (k := k))
    rw [LinearMap.toSpanSingleton_apply, hzero] at hr
    change r • e = X.singularCohomologyZeroOne (k := k) at hr
    have he : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl e e = e := by
      exact (coefficientChangeCup X k 0 0 0 rfl _ _).symm.trans
        (congrArg (f 0) (X.integralCup_integralCohomologyOne_right 0 X.integralCohomologyOne))
    change e = _
    calc
      e = X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl e
          (X.singularCohomologyZeroOne (k := k)) :=
        (X.singularCup_singularCohomologyZeroOne_right rfl e).symm
      _ = _ := by
        rw [← hr, map_smul]
        exact congrArg (fun y : H 0 => r • y) he
  have power (j : ℕ) : x ^ j = DirectSum.of H (2 * j) (f (2 * j) ((D ^ j) j)) := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, ← X.evenIntegralCohomologyOf_one]
      change (1 : ⨁ n, H n) = DirectSum.of H 0 (f 0
        (DirectSum.of (fun n => (X.integralCohomology (2 * n) : Type)) 0 X.integralCohomologyOne 0))
      rw [DirectSum.of_eq_same, unit, DirectSum.one_def, singularCohomology_gOne_eq]
    | succ j ih =>
      have cup {p q n : ℕ} (he : p + q = n) (a : X.integralCohomology p)
          (b : X.integralCohomology q) :
          DirectSum.of H p (f p a) * DirectSum.of H q (f q b) =
            DirectSum.of H n (f n (X.integralCup p q n he a b)) := by
        subst n
        rw [DirectSum.of_mul_of, singularCohomology_gMul_eq]
        exact congrArg (DirectSum.of H _) (coefficientChangeCup X k _ _ _ rfl a b).symm
      rw [pow_succ, ih]
      change _ = DirectSum.of H (2 * (j + 1)) (f _ ((X.evenIntegralCohomologyOf 1
        (Projectivization.hyperplaneClass F) ^ (j + 1)) (j + 1)))
      rw [X.evenIntegralCohomologyOf_pow_succ_apply]
      exact cup (by omega) _ _
  rw [power, DirectSum.of_eq_same]
  exact basis i.val (by omega)

end HodgeAtoms
