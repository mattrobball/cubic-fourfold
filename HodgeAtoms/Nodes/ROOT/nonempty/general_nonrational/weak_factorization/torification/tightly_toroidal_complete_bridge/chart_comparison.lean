module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Data.Complex.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.etale_prime
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.boundary_dvd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.two_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.flat_facets
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Flat.Localization
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormulaGeneral

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {n : ℕ}
  {J1 J2 : Type*} [Fintype J1] [DecidableEq J1] [Fintype J2] [DecidableEq J2]
  {l1 : J1 → (Fin n → ℤ) →+ ℤ} {l2 : J2 → (Fin n → ℤ) →+ ℤ}
  {S1 S2 : AddSubmonoid (Fin n → ℤ)} {sf1 xx1 : J1 → Fin n → ℤ} {sf2 xx2 : J2 → Fin n → ℤ}

/-- Two charts on one integral scheme: if `V` is integral and locally of finite
type over `Spec ℂ`, `q` is a point whose local ring is integrally closed, and
`e₁ e₂ : V ⟶ Spec ℂ[Sᵢ]` are étale morphisms for two facet monoids `S₁ S₂` with
the same centre at `q` (a monomial is a unit in the local ring at `q` exactly
when its negative lies in the monoid) and the same boundary (at every point,
either all monomials of the first chart are units in the local ring or all of
the second are), then on some open neighbourhood `V'` of `q` the two charts
differ by an additive equivalence of `ℤ ^ n` preserving the monoids and a unit
homomorphism. -/
theorem exists_open_addEquiv_and_unitHom_of_two_charts
    {V : Scheme} [IsIntegral V]
    (fC : V ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType fC]
    (q : V) (hqIC : IsIntegrallyClosed (V.presheaf.stalk q))
    (e1 : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S1))) [Etale e1]
    (e2 : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S2))) [Etale e2]
    (hS1 : ∀ x, x ∈ S1 ↔ ∀ j, 0 ≤ l1 j x)
    (hsfS1 : ∀ j, sf1 j ∈ S1) (hsf01 : ∀ j, l1 j (sf1 j) = 0)
    (hsfpos1 : ∀ j k, k ≠ j → 0 < l1 k (sf1 j)) (hxx1 : ∀ j, l1 j (xx1 j) = 1)
    (hS2 : ∀ x, x ∈ S2 ↔ ∀ j, 0 ≤ l2 j x)
    (hsfS2 : ∀ j, sf2 j ∈ S2) (hsf02 : ∀ j, l2 j (sf2 j) = 0)
    (hsfpos2 : ∀ j k, k ≠ j → 0 < l2 k (sf2 j)) (hxx2 : ∀ j, l2 j (xx2 j) = 1)
    (hcentre1 : ∀ x (hx : x ∈ S1),
      (¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S1))).inv ≫
          e1.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S1)
    (hcentre2 : ∀ x (hx : x ∈ S2),
      (¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S2))).inv ≫
          e2.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ S2)
    (hsame : ∀ v : V,
      ((∀ x (hx : x ∈ S1), IsUnit ((V.presheaf.germ ⊤ v trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S1))).inv ≫
          e1.appTop).hom (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔
       (∀ y (hy : y ∈ S2), IsUnit ((V.presheaf.germ ⊤ v trivial).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S2))).inv ≫
          e2.appTop).hom (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ))))))) :
    ∃ (V' : V.Opens) (hqV' : q ∈ V') (th : (Fin n → ℤ) ≃+ (Fin n → ℤ))
      (hthiff : ∀ y, y ∈ S2 ↔ th y ∈ S1)
      (u : Multiplicative (Fin n → ℤ) →* (Γ(V, V'))ˣ),
        ∀ y (hy : y ∈ S2),
          (V.presheaf.map (homOfLE le_top).op).hom
              (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S2))).inv ≫
                e2.appTop).hom (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ))) =
            (u (Multiplicative.ofAdd y)).val *
              (V.presheaf.map (homOfLE le_top).op).hom
                (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ S1))).inv ≫
                  e1.appTop).hom
                  (AddMonoidAlgebra.single ⟨th y, (hthiff y).mp hy⟩ (1 : ℂ))) := by
  classical
  obtain ⟨U, hUaff, hqU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : V.Opens)) (show q ∈ (⊤ : V.Opens) from trivial)
  set 𝔮 : Ideal Γ(V, U) := (hUaff.primeIdealOf ⟨q, hqU⟩).asIdeal with h𝔮def
  haveI : 𝔮.IsPrime := inferInstance
  letI : Algebra Γ(V, U) (V.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨q, hqU⟩
  haveI : IsLocalization.AtPrime (V.presheaf.stalk q) 𝔮 :=
    hUaff.isLocalization_stalk ⟨q, hqU⟩
  haveI : IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian fC
  haveI : IsIntegrallyClosed (V.presheaf.stalk q) := hqIC
  let φtop1 : AddMonoidAlgebra ℂ S1 →+* Γ(V, ⊤) :=
    (((Scheme.ΓSpecIso _).inv ≫ e1.appTop).hom)
  let φtop2 : AddMonoidAlgebra ℂ S2 →+* Γ(V, ⊤) :=
    (((Scheme.ΓSpecIso _).inv ≫ e2.appTop).hom)
  let φ1 : AddMonoidAlgebra ℂ S1 →+* Γ(V, U) :=
    ((V.presheaf.map (homOfLE le_top).op).hom).comp φtop1
  let φ2 : AddMonoidAlgebra ℂ S2 →+* Γ(V, U) :=
    ((V.presheaf.map (homOfLE le_top).op).hom).comp φtop2
  have hφ1germ : ∀ r : AddMonoidAlgebra ℂ S1,
      (V.presheaf.germ U q hqU).hom (φ1 r) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop1 r) :=
    fun r => TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) q hqU (φtop1 r)
  have hφ2germ : ∀ r : AddMonoidAlgebra ℂ S2,
      (V.presheaf.germ U q hqU).hom (φ2 r) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop2 r) :=
    fun r => TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) q hqU (φtop2 r)
  have htop : ∀ t : Γ(V, ⊤), U.topIso.hom (U.ι.appTop t) =
      (V.presheaf.map (homOfLE le_top).op).hom t := by
    intro t
    calc U.topIso.hom (U.ι.appTop t) =
          ((U.ι.appTop ≫ U.topIso.hom).hom) t := rfl
      _ = (V.presheaf.map (homOfLE le_top).op).hom t := by
          rw [Scheme.Opens.ι_appTop_topIso_hom]
  letI : Algebra (AddMonoidAlgebra ℂ S1) Γ(V, U) := φ1.toAlgebra
  letI : Algebra (AddMonoidAlgebra ℂ S2) Γ(V, U) := φ2.toAlgebra
  haveI hEt1 : Algebra.Etale (AddMonoidAlgebra ℂ S1) Γ(V, U) := by
    letI : Algebra (AddMonoidAlgebra ℂ S1) Γ(Spec Γ(V, U), ⊤) :=
      ((((Scheme.ΓSpecIso _).inv ≫ (hUaff.fromSpec ≫ e1).appTop).hom)).toAlgebra
    haveI htopEt : Algebra.Etale (AddMonoidAlgebra ℂ S1) Γ(Spec Γ(V, U), ⊤) :=
      (Scheme.Hom.etale_iff_algebraEtale (hUaff.fromSpec ≫ e1) rfl).mp inferInstance
    have hcomm : ∀ r : AddMonoidAlgebra ℂ S1,
        (Scheme.ΓSpecIso Γ(V, U)).commRingCatIsoToRingEquiv
            (algebraMap (AddMonoidAlgebra ℂ S1) Γ(Spec Γ(V, U), ⊤) r) =
          algebraMap (AddMonoidAlgebra ℂ S1) Γ(V, U) r := by
      intro r
      show (Scheme.ΓSpecIso Γ(V, U)).hom
          ((((Scheme.ΓSpecIso _).inv ≫ (hUaff.fromSpec ≫ e1).appTop).hom) r) = φ1 r
      rw [show hUaff.fromSpec = hUaff.isoSpec.inv ≫ U.ι from rfl]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
        hUaff.isoSpec_inv_appTop, RingHom.comp_apply]
      rw [← CategoryTheory.ConcreteCategory.comp_apply, Iso.inv_hom_id]
      exact htop _
    exact Algebra.Etale.of_equiv (AlgEquiv.ofCommutes
      (Scheme.ΓSpecIso Γ(V, U)).commRingCatIsoToRingEquiv hcomm)
  haveI hEt2 : Algebra.Etale (AddMonoidAlgebra ℂ S2) Γ(V, U) := by
    letI : Algebra (AddMonoidAlgebra ℂ S2) Γ(Spec Γ(V, U), ⊤) :=
      ((((Scheme.ΓSpecIso _).inv ≫ (hUaff.fromSpec ≫ e2).appTop).hom)).toAlgebra
    haveI htopEt : Algebra.Etale (AddMonoidAlgebra ℂ S2) Γ(Spec Γ(V, U), ⊤) :=
      (Scheme.Hom.etale_iff_algebraEtale (hUaff.fromSpec ≫ e2) rfl).mp inferInstance
    have hcomm : ∀ r : AddMonoidAlgebra ℂ S2,
        (Scheme.ΓSpecIso Γ(V, U)).commRingCatIsoToRingEquiv
            (algebraMap (AddMonoidAlgebra ℂ S2) Γ(Spec Γ(V, U), ⊤) r) =
          algebraMap (AddMonoidAlgebra ℂ S2) Γ(V, U) r := by
      intro r
      show (Scheme.ΓSpecIso Γ(V, U)).hom
          ((((Scheme.ΓSpecIso _).inv ≫ (hUaff.fromSpec ≫ e2).appTop).hom) r) = φ2 r
      rw [show hUaff.fromSpec = hUaff.isoSpec.inv ≫ U.ι from rfl]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, Function.comp_apply,
        hUaff.isoSpec_inv_appTop, RingHom.comp_apply]
      rw [← CategoryTheory.ConcreteCategory.comp_apply, Iso.inv_hom_id]
      exact htop _
    exact Algebra.Etale.of_equiv (AlgEquiv.ofCommutes
      (Scheme.ΓSpecIso Γ(V, U)).commRingCatIsoToRingEquiv hcomm)
  letI : Algebra (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q) :=
    ((algebraMap Γ(V, U) (V.presheaf.stalk q)).comp φ1).toAlgebra
  letI : Algebra (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q) :=
    ((algebraMap Γ(V, U) (V.presheaf.stalk q)).comp φ2).toAlgebra
  haveI : Module.Flat Γ(V, U) (V.presheaf.stalk q) :=
    IsLocalization.flat (V.presheaf.stalk q) 𝔮.primeCompl
  haveI htow1 : IsScalarTower (AddMonoidAlgebra ℂ S1) Γ(V, U) (V.presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_eq (fun r => rfl)
  haveI htow2 : IsScalarTower (AddMonoidAlgebra ℂ S2) Γ(V, U) (V.presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_eq (fun r => rfl)
  haveI : Module.Flat (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q) :=
    Module.Flat.trans (AddMonoidAlgebra ℂ S1) Γ(V, U) (V.presheaf.stalk q)
  haveI : Module.Flat (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q) :=
    Module.Flat.trans (AddMonoidAlgebra ℂ S2) Γ(V, U) (V.presheaf.stalk q)
  have hχ1A : ∀ x : S1,
      algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single x (1 : ℂ)) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop1 (AddMonoidAlgebra.single x (1 : ℂ))) := by
    intro x
    show (V.presheaf.germ U q hqU).hom (φ1 (AddMonoidAlgebra.single x (1 : ℂ))) = _
    exact hφ1germ _
  have hχ2A : ∀ x : S2,
      algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single x (1 : ℂ)) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop2 (AddMonoidAlgebra.single x (1 : ℂ))) := by
    intro x
    show (V.presheaf.germ U q hqU).hom (φ2 (AddMonoidAlgebra.single x (1 : ℂ))) = _
    exact hφ2germ _
  have key1 : ∀ s : Γ(V, U), ¬ IsUnit ((V.presheaf.germ U q hqU).hom s) → s ∈ 𝔮 := by
    intro s hs
    by_contra hmem
    refine hs ((IsLocalization.AtPrime.isUnit_to_map_iff (V.presheaf.stalk q) 𝔮 s).mpr ?_)
    exact hmem
  have key2 : ∀ s : Γ(V, U), s ∈ 𝔮 → ¬ IsUnit ((V.presheaf.germ U q hqU).hom s) := by
    intro s hs hu
    have hmem : s ∈ 𝔮.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff (V.presheaf.stalk q) 𝔮 s).mp hu
    exact hmem hs
  have hmapgen1 : ∀       {lt : J1 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {φtop : AddMonoidAlgebra ℂ St →+* Γ(V, ⊤)}
      {φ : AddMonoidAlgebra ℂ St →+* Γ(V, U)}
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hφgerm : ∀ r, (V.presheaf.germ U q hqU).hom (φ r) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop r))
      (hcentre : ∀ x (hx : x ∈ St),
        (¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
          (φtop (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ St)
      (j : J1),
      (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ ≤ 𝔮 := by
    intro lt St φtop φ hSt hφgerm hcentre j
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [mem_monomialIdeal_iff (l := lt) hSt] at hr
    rw [Ideal.mem_comap]
    apply key1
    rw [show φ r = r.coeff.sum (fun x c => φ (AddMonoidAlgebra.single x c)) by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
      simp only [Finsupp.sum, map_sum]]
    simp only [Finsupp.sum, map_sum]
    intro hunit
    -- every summand germ lies in the maximal ideal, hence so does the sum, which is a unit
    have hmemmax : ∀ x ∈ r.coeff.support,
        (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (r.coeff x))) ∈
          IsLocalRing.maximalIdeal (V.presheaf.stalk q) := by
      intro x hx
      have hlj : (1 : ℤ) ≤ lt j x.1 := by
        have h1 := hr x hx j
        simpa using h1
      have hnotmem : -x.1 ∉ St := by
        intro hneg
        have h2 := (hSt _).mp hneg j
        rw [map_neg] at h2
        omega
      have hnu : ¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
          (φtop (AddMonoidAlgebra.single x (1 : ℂ)))) :=
        (hcentre x.1 x.2).mpr hnotmem
      have hmem1 : φ (AddMonoidAlgebra.single x (1 : ℂ)) ∈ 𝔮 :=
        key1 _ (by rw [hφgerm]; exact hnu)
      have hfact : φ (AddMonoidAlgebra.single x (r.coeff x)) =
          φ (AddMonoidAlgebra.single x (1 : ℂ)) *
            φ (AddMonoidAlgebra.single (0 : St) (r.coeff x)) := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      have hgermfact : (V.presheaf.germ U q hqU).hom
            (φ (AddMonoidAlgebra.single x (r.coeff x))) =
          (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (1 : ℂ))) *
            (V.presheaf.germ U q hqU).hom
              (φ (AddMonoidAlgebra.single (0 : St) (r.coeff x))) := by
        rw [hfact, map_mul]
      rw [hgermfact]
      exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr (key2 _ hmem1)))
    have hsum_mem : (∑ x ∈ r.coeff.support,
        (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (r.coeff x)))) ∈
        IsLocalRing.maximalIdeal (V.presheaf.stalk q) :=
      sum_mem fun x hx => hmemmax x hx
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hsum_mem)) hunit
  have hmapgen2 : ∀       {lt : J2 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {φtop : AddMonoidAlgebra ℂ St →+* Γ(V, ⊤)}
      {φ : AddMonoidAlgebra ℂ St →+* Γ(V, U)}
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hφgerm : ∀ r, (V.presheaf.germ U q hqU).hom (φ r) =
        (V.presheaf.germ ⊤ q trivial).hom (φtop r))
      (hcentre : ∀ x (hx : x ∈ St),
        (¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
          (φtop (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ))))) ↔ -x ∉ St)
      (j : J2),
      (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ ≤ 𝔮 := by
    intro lt St φtop φ hSt hφgerm hcentre j
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [mem_monomialIdeal_iff (l := lt) hSt] at hr
    rw [Ideal.mem_comap]
    apply key1
    rw [show φ r = r.coeff.sum (fun x c => φ (AddMonoidAlgebra.single x c)) by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
      simp only [Finsupp.sum, map_sum]]
    simp only [Finsupp.sum, map_sum]
    intro hunit
    -- every summand germ lies in the maximal ideal, hence so does the sum, which is a unit
    have hmemmax : ∀ x ∈ r.coeff.support,
        (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (r.coeff x))) ∈
          IsLocalRing.maximalIdeal (V.presheaf.stalk q) := by
      intro x hx
      have hlj : (1 : ℤ) ≤ lt j x.1 := by
        have h1 := hr x hx j
        simpa using h1
      have hnotmem : -x.1 ∉ St := by
        intro hneg
        have h2 := (hSt _).mp hneg j
        rw [map_neg] at h2
        omega
      have hnu : ¬ IsUnit ((V.presheaf.germ ⊤ q trivial).hom
          (φtop (AddMonoidAlgebra.single x (1 : ℂ)))) :=
        (hcentre x.1 x.2).mpr hnotmem
      have hmem1 : φ (AddMonoidAlgebra.single x (1 : ℂ)) ∈ 𝔮 :=
        key1 _ (by rw [hφgerm]; exact hnu)
      have hfact : φ (AddMonoidAlgebra.single x (r.coeff x)) =
          φ (AddMonoidAlgebra.single x (1 : ℂ)) *
            φ (AddMonoidAlgebra.single (0 : St) (r.coeff x)) := by
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      have hgermfact : (V.presheaf.germ U q hqU).hom
            (φ (AddMonoidAlgebra.single x (r.coeff x))) =
          (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (1 : ℂ))) *
            (V.presheaf.germ U q hqU).hom
              (φ (AddMonoidAlgebra.single (0 : St) (r.coeff x))) := by
        rw [hfact, map_mul]
      rw [hgermfact]
      exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr (key2 _ hmem1)))
    have hsum_mem : (∑ x ∈ r.coeff.support,
        (V.presheaf.germ U q hqU).hom (φ (AddMonoidAlgebra.single x (r.coeff x)))) ∈
        IsLocalRing.maximalIdeal (V.presheaf.stalk q) :=
      sum_mem fun x hx => hmemmax x hx
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hsum_mem)) hunit
  have hmap1 : ∀ j, (monomialIdeal (K := ℂ) (l := l1) (S := S1)
      (Pi.single j 1)).map φ1 ≤ 𝔮 :=
    fun j => hmapgen1 hS1 hφ1germ hcentre1 j
  have hmap2 : ∀ j, (monomialIdeal (K := ℂ) (l := l2) (S := S2)
      (Pi.single j 1)).map φ2 ≤ 𝔮 :=
    fun j => hmapgen2 hS2 hφ2germ hcentre2 j
  have hfacetgen1 : ∀       {lt : J1 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {sft xxt : J1 → Fin n → ℤ}
      [Algebra (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      [Module.Flat (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hsfSt : ∀ j, sft j ∈ St) (hsf0t : ∀ j, lt j (sft j) = 0)
      (hsfpost : ∀ j k, k ≠ j → 0 < lt k (sft j)) (hxxt : ∀ j, lt j (xxt j) = 1)
      (j : J1),
      facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j =
        (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
    intro lt St sft xxt _ _ hSt hsfSt hsf0t hsfpost hxxt j
    have hcomap : Ideal.comap
        (AddMonoidAlgebra.mapDomainRingHom ℂ
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := lt) hSt j)))
        (Ideal.span {(facetPi (K := ℂ) (l := lt) j (hxxt j)) ^ 1}) =
        monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1) := by
      ext r
      rw [mem_comap_mapDomainRingHom_span_facetPi_pow_iff (l := lt) hSt (hxxt j),
        mem_monomialIdeal_iff (l := lt) hSt]
      simp only [pow_one, Nat.cast_one]
      constructor
      · intro hr x hx k
        by_cases hkj : k = j
        · subst hkj
          simpa using hr x hx
        · simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
          exact (hSt x.1).mp x.2 k
      · intro hr x hx
        have h1 := hr x hx j
        simpa using h1
    set π := facetPiAway (K := ℂ) (l := lt) (S := St) (hS := hSt)
      (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost) (hxx := hxxt)
      (A := V.presheaf.stalk q) j with hπdef
    calc facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j =
        Ideal.comap (algebraMap (V.presheaf.stalk q) _)
            (Ideal.span {π}) :=
          facetPrimeIdeal_eq_comap (hS := hSt) (hsfS := hsfSt) (hsf0 := hsf0t)
            (hsfpos := hsfpost) (hxx := hxxt) (A := V.presheaf.stalk q) j
      _ = Ideal.comap (algebraMap (V.presheaf.stalk q) _)
            (Ideal.map (facetAwayMap (K := ℂ) (l := lt) (S := St) (hS := hSt)
              (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost)
              (A := V.presheaf.stalk q) j)
              (Ideal.span {facetPi (K := ℂ) (l := lt) j (hxxt j)})) := by
          congr 1
          rw [Ideal.map_span, Set.image_singleton]
          congr 1
          rw [hπdef, facetPiAway_eq_single (K := ℂ) (l := lt) (S := St) (hS := hSt)
            (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost) (hxx := hxxt)
            (A := V.presheaf.stalk q) j, facetPi_eq_single (l := lt) (hxxt j)]
      _ = (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
            (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
          rw [← pow_one (facetPi (K := ℂ) (l := lt) j (hxxt j)),
            ← facetPrimeIdeal_eq_comap_map (hS := hSt) (hsfS := hsfSt) (hsf0 := hsf0t)
              (hsfpos := hsfpost) (A := V.presheaf.stalk q) j
              (Ideal.span {(facetPi (K := ℂ) (l := lt) j (hxxt j)) ^ 1})]
          congr 1
  have hfacetgen2 : ∀       {lt : J2 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {sft xxt : J2 → Fin n → ℤ}
      [Algebra (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      [Module.Flat (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hsfSt : ∀ j, sft j ∈ St) (hsf0t : ∀ j, lt j (sft j) = 0)
      (hsfpost : ∀ j k, k ≠ j → 0 < lt k (sft j)) (hxxt : ∀ j, lt j (xxt j) = 1)
      (j : J2),
      facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j =
        (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
    intro lt St sft xxt _ _ hSt hsfSt hsf0t hsfpost hxxt j
    have hcomap : Ideal.comap
        (AddMonoidAlgebra.mapDomainRingHom ℂ
          (AddSubmonoid.inclusion (facetSubmonoid_le (l := lt) hSt j)))
        (Ideal.span {(facetPi (K := ℂ) (l := lt) j (hxxt j)) ^ 1}) =
        monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1) := by
      ext r
      rw [mem_comap_mapDomainRingHom_span_facetPi_pow_iff (l := lt) hSt (hxxt j),
        mem_monomialIdeal_iff (l := lt) hSt]
      simp only [pow_one, Nat.cast_one]
      constructor
      · intro hr x hx k
        by_cases hkj : k = j
        · subst hkj
          simpa using hr x hx
        · simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
          exact (hSt x.1).mp x.2 k
      · intro hr x hx
        have h1 := hr x hx j
        simpa using h1
    set π := facetPiAway (K := ℂ) (l := lt) (S := St) (hS := hSt)
      (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost) (hxx := hxxt)
      (A := V.presheaf.stalk q) j with hπdef
    calc facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j =
        Ideal.comap (algebraMap (V.presheaf.stalk q) _)
            (Ideal.span {π}) :=
          facetPrimeIdeal_eq_comap (hS := hSt) (hsfS := hsfSt) (hsf0 := hsf0t)
            (hsfpos := hsfpost) (hxx := hxxt) (A := V.presheaf.stalk q) j
      _ = Ideal.comap (algebraMap (V.presheaf.stalk q) _)
            (Ideal.map (facetAwayMap (K := ℂ) (l := lt) (S := St) (hS := hSt)
              (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost)
              (A := V.presheaf.stalk q) j)
              (Ideal.span {facetPi (K := ℂ) (l := lt) j (hxxt j)})) := by
          congr 1
          rw [Ideal.map_span, Set.image_singleton]
          congr 1
          rw [hπdef, facetPiAway_eq_single (K := ℂ) (l := lt) (S := St) (hS := hSt)
            (hsfS := hsfSt) (hsf0 := hsf0t) (hsfpos := hsfpost) (hxx := hxxt)
            (A := V.presheaf.stalk q) j, facetPi_eq_single (l := lt) (hxxt j)]
      _ = (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
            (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
          rw [← pow_one (facetPi (K := ℂ) (l := lt) j (hxxt j)),
            ← facetPrimeIdeal_eq_comap_map (hS := hSt) (hsfS := hsfSt) (hsf0 := hsf0t)
              (hsfpos := hsfpost) (A := V.presheaf.stalk q) j
              (Ideal.span {(facetPi (K := ℂ) (l := lt) j (hxxt j)) ^ 1})]
          congr 1
  have h𝔭gen1 : ∀       {lt : J1 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {sft xxt : J1 → Fin n → ℤ}
      {φ : AddMonoidAlgebra ℂ St →+* Γ(V, U)}
      [Algebra (AddMonoidAlgebra ℂ St) Γ(V, U)] [Algebra.Etale (AddMonoidAlgebra ℂ St) Γ(V, U)]
      [Algebra (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      [Module.Flat (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hsfSt : ∀ j, sft j ∈ St) (hsf0t : ∀ j, lt j (sft j) = 0)
      (hsfpost : ∀ j k, k ≠ j → 0 < lt k (sft j)) (hxxt : ∀ j, lt j (xxt j) = 1)
      (hφalg : ∀ r, algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U) r = φ r)
      (hφ : ∀ r, algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q) r =
        algebraMap Γ(V, U) (V.presheaf.stalk q) (φ r))
      (j : J1)
      (hmap : (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ ≤ 𝔮),
      (facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j).IsPrime := by
    intro lt St sft xxt φ _ _ _ _ hSt hsfSt hsf0t hsfpost hxxt hφalg hφ j hmap
    rw [hfacetgen1 hSt hsfSt hsf0t hsfpost hxxt j]
    haveI : (monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).IsPrime :=
      monomialIdeal_facet_isPrime hSt j
    haveI : IsIntegrallyClosed (AddMonoidAlgebra ℂ St ⧸
        monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)) :=
      isIntegrallyClosed_quotient_monomialIdeal_facet hSt j
    have hmap' : (monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).map (algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U)) ≤ 𝔮 := by
      have heq : (monomialIdeal (K := ℂ) (l := lt) (S := St)
          (Pi.single j 1)).map (algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U)) =
          (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ := by
        congr 1
        exact RingHom.ext fun r => hφalg r
      rw [heq]
      exact hmap
    have hprime : ((monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).map
        (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).IsPrime :=
      isPrime_map_localization_atPrime_of_etale hmap'
    let e := IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮)
      (V.presheaf.stalk q)
    have heq : (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) =
        ((monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).map
          e.toRingHom := by
      rw [Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro r
      show algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q) r =
        e.toRingHom (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮) r)
      rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ℂ St) Γ(V, U) (Localization.AtPrime 𝔮), hφalg,
        show e.toRingEquiv.toRingHom (algebraMap Γ(V, U) (Localization.AtPrime 𝔮) (φ r)) =
          algebraMap Γ(V, U) (V.presheaf.stalk q) (φ r) from e.commutes (φ r)]
      exact hφ r
    have hmapcomap : ((monomialIdeal (K := ℂ) (l := lt) (S := St)
          (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).comap
          e.symm.toRingHom =
        (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
      rw [heq]
      exact Ideal.comap_symm e.toRingEquiv
    rw [← hmapcomap]
    exact (PrimeSpectrum.comap e.symm.toRingHom ⟨_, hprime⟩).2
  have h𝔭gen2 : ∀       {lt : J2 → (Fin n → ℤ) →+ ℤ} {St : AddSubmonoid (Fin n → ℤ)}
      {sft xxt : J2 → Fin n → ℤ}
      {φ : AddMonoidAlgebra ℂ St →+* Γ(V, U)}
      [Algebra (AddMonoidAlgebra ℂ St) Γ(V, U)] [Algebra.Etale (AddMonoidAlgebra ℂ St) Γ(V, U)]
      [Algebra (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      [Module.Flat (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
      (hSt : ∀ x, x ∈ St ↔ ∀ j, 0 ≤ lt j x)
      (hsfSt : ∀ j, sft j ∈ St) (hsf0t : ∀ j, lt j (sft j) = 0)
      (hsfpost : ∀ j k, k ≠ j → 0 < lt k (sft j)) (hxxt : ∀ j, lt j (xxt j) = 1)
      (hφalg : ∀ r, algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U) r = φ r)
      (hφ : ∀ r, algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q) r =
        algebraMap Γ(V, U) (V.presheaf.stalk q) (φ r))
      (j : J2)
      (hmap : (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ ≤ 𝔮),
      (facetPrimeIdeal (K := ℂ) (l := lt) (S := St) (A := V.presheaf.stalk q) j).IsPrime := by
    intro lt St sft xxt φ _ _ _ _ hSt hsfSt hsf0t hsfpost hxxt hφalg hφ j hmap
    rw [hfacetgen2 hSt hsfSt hsf0t hsfpost hxxt j]
    haveI : (monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).IsPrime :=
      monomialIdeal_facet_isPrime hSt j
    haveI : IsIntegrallyClosed (AddMonoidAlgebra ℂ St ⧸
        monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)) :=
      isIntegrallyClosed_quotient_monomialIdeal_facet hSt j
    have hmap' : (monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).map (algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U)) ≤ 𝔮 := by
      have heq : (monomialIdeal (K := ℂ) (l := lt) (S := St)
          (Pi.single j 1)).map (algebraMap (AddMonoidAlgebra ℂ St) Γ(V, U)) =
          (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map φ := by
        congr 1
        exact RingHom.ext fun r => hφalg r
      rw [heq]
      exact hmap
    have hprime : ((monomialIdeal (K := ℂ) (l := lt) (S := St)
        (Pi.single j 1)).map
        (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).IsPrime :=
      isPrime_map_localization_atPrime_of_etale hmap'
    let e := IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮)
      (V.presheaf.stalk q)
    have heq : (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) =
        ((monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).map
          e.toRingHom := by
      rw [Ideal.map_map]
      congr 1
      apply RingHom.ext
      intro r
      show algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q) r =
        e.toRingHom (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮) r)
      rw [IsScalarTower.algebraMap_apply (AddMonoidAlgebra ℂ St) Γ(V, U) (Localization.AtPrime 𝔮), hφalg,
        show e.toRingEquiv.toRingHom (algebraMap Γ(V, U) (Localization.AtPrime 𝔮) (φ r)) =
          algebraMap Γ(V, U) (V.presheaf.stalk q) (φ r) from e.commutes (φ r)]
      exact hφ r
    have hmapcomap : ((monomialIdeal (K := ℂ) (l := lt) (S := St)
          (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (Localization.AtPrime 𝔮))).comap
          e.symm.toRingHom =
        (monomialIdeal (K := ℂ) (l := lt) (S := St) (Pi.single j 1)).map
          (algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)) := by
      rw [heq]
      exact Ideal.comap_symm e.toRingEquiv
    rw [← hmapcomap]
    exact (PrimeSpectrum.comap e.symm.toRingHom ⟨_, hprime⟩).2
  have h𝔭1 : ∀ j, (facetPrimeIdeal (K := ℂ) (l := l1) (S := S1)
      (A := V.presheaf.stalk q) j).IsPrime :=
    fun j => h𝔭gen1 hS1 hsfS1 hsf01 hsfpos1 hxx1 (φ := φ1) (fun r => rfl)
      (fun r => rfl) j (hmap1 j)
  have h𝔭2 : ∀ j, (facetPrimeIdeal (K := ℂ) (l := l2) (S := S2)
      (A := V.presheaf.stalk q) j).IsPrime :=
    fun j => h𝔭gen2 hS2 hsfS2 hsf02 hsfpos2 hxx2 (φ := φ2) (fun r => rfl)
      (fun r => rfl) j (hmap2 j)

  have hbdA : ∀ p : Ideal (V.presheaf.stalk q), p.IsPrime →
      ((∀ x (hx : x ∈ S1),
        algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
            (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ p) ↔
       (∀ y (hy : y ∈ S2),
        algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
            (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) ∉ p)) := by
    intro p hp
    haveI := hp
    set pB := p.under Γ(V, U) with hpBdef
    haveI : pB.IsPrime := inferInstance
    have hpBle : pB ≤ 𝔮 := by
      intro s hs
      have hunder : (IsLocalRing.maximalIdeal (V.presheaf.stalk q)).under Γ(V, U) = 𝔮 :=
        IsLocalization.AtPrime.under_maximalIdeal _ _
      have hmax : IsLocalRing.maximalIdeal (V.presheaf.stalk q) =
          𝔮.map (algebraMap Γ(V, U) (V.presheaf.stalk q)) := by
        rw [← IsLocalization.map_under 𝔮.primeCompl (V.presheaf.stalk q)
          (IsLocalRing.maximalIdeal (V.presheaf.stalk q)), hunder]
      have h1 : algebraMap Γ(V, U) (V.presheaf.stalk q) s ∈
          𝔮.map (algebraMap Γ(V, U) (V.presheaf.stalk q)) := by
        rw [← hmax]
        exact IsLocalRing.le_maximalIdeal hp.ne_top hs
      have h2 : s ∈ (𝔮.map (algebraMap Γ(V, U) (V.presheaf.stalk q))).under Γ(V, U) := h1
      rwa [IsLocalization.under_map_of_isPrime_disjoint 𝔮.primeCompl _ inferInstance
        (LE.le.disjoint_compl_left le_rfl)] at h2
    set v := hUaff.fromSpec ⟨pB, inferInstance⟩ with hvdef
    have hvU : v ∈ U := by
      show v ∈ (U : Set V)
      rw [← hUaff.range_fromSpec]
      exact Set.mem_range_self _
    have hprimev : (hUaff.primeIdealOf ⟨v, hvU⟩).asIdeal = pB :=
      congrArg PrimeSpectrum.asIdeal (Stacks.AlgebraicGeometry.primeIdealOf_fromSpec hUaff ⟨pB, inferInstance⟩)
    letI : Algebra Γ(V, U) (V.presheaf.stalk v) :=
      TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨v, hvU⟩
    haveI : IsLocalization.AtPrime (V.presheaf.stalk v) pB :=
      hUaff.isLocalization_stalk' ⟨pB, inferInstance⟩ hvU
    have hdisjB : Disjoint (𝔮.primeCompl : Set Γ(V, U)) (pB : Set Γ(V, U)) :=
      LE.le.disjoint_compl_left hpBle
    have hgermv1 : ∀ r : AddMonoidAlgebra ℂ S1,
        (V.presheaf.germ U v hvU).hom (φ1 r) =
          (V.presheaf.germ ⊤ v trivial).hom (φtop1 r) :=
      fun r => TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) v hvU (φtop1 r)
    have hgermv2 : ∀ r : AddMonoidAlgebra ℂ S2,
        (V.presheaf.germ U v hvU).hom (φ2 r) =
          (V.presheaf.germ ⊤ v trivial).hom (φtop2 r) :=
      fun r => TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE le_top) v hvU (φtop2 r)
    have hmemgen : ∀ {St : AddSubmonoid (Fin n → ℤ)}
        [Algebra (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)]
        {φ : AddMonoidAlgebra ℂ St →+* Γ(V, U)}
        (hφ : ∀ r, algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q) r =
          algebraMap Γ(V, U) (V.presheaf.stalk q) (φ r))
        (x : Fin n → ℤ) (hx : x ∈ St),
        algebraMap (AddMonoidAlgebra ℂ St) (V.presheaf.stalk q)
            (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ p ↔
          φ (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ pB := by
      intro St _ φ hφ x hx
      rw [hφ]
      constructor
      · intro hnot hpBmem
        apply hnot
        rw [← IsLocalization.map_under 𝔮.primeCompl (V.presheaf.stalk q) p]
        exact Ideal.mem_map_of_mem _ hpBmem
      · intro hnot hpmem
        apply hnot
        have h1 : φ (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∈
            ((pB.map (algebraMap Γ(V, U) (V.presheaf.stalk q))).under Γ(V, U)) := by
          rw [← IsLocalization.map_under 𝔮.primeCompl (V.presheaf.stalk q) p] at hpmem
          exact hpmem
        rwa [IsLocalization.under_map_of_isPrime_disjoint 𝔮.primeCompl _ inferInstance
          hdisjB] at h1
    have hmem1 : ∀ x (hx : x ∈ S1),
        algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
            (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ p ↔
          φ1 (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ pB :=
      fun x hx => hmemgen (fun r => rfl) x hx
    have hmem2 : ∀ y (hy : y ∈ S2),
        algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
            (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) ∉ p ↔
          φ2 (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) ∉ pB :=
      fun y hy => hmemgen (fun r => rfl) y hy
    have hunit1 : ∀ x (hx : x ∈ S1),
        φ1 (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∉ pB ↔
          IsUnit ((V.presheaf.germ ⊤ v trivial).hom
            (φtop1 (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)))) := by
      intro x hx
      rw [← hgermv1]
      constructor
      · intro hnot
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (V.presheaf.stalk v) pB _).mpr hnot
      · intro hunit hmem
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff
          (V.presheaf.stalk v) pB _).mp hunit) hmem
    have hunit2 : ∀ y (hy : y ∈ S2),
        φ2 (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) ∉ pB ↔
          IsUnit ((V.presheaf.germ ⊤ v trivial).hom
            (φtop2 (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)))) := by
      intro y hy
      rw [← hgermv2]
      constructor
      · intro hnot
        exact (IsLocalization.AtPrime.isUnit_to_map_iff (V.presheaf.stalk v) pB _).mpr hnot
      · intro hunit hmem
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff
          (V.presheaf.stalk v) pB _).mp hunit) hmem
    exact (forall_congr' fun x => forall_congr' fun hx =>
      (hmem1 x hx).trans (hunit1 x hx)).trans
      ((hsame v).trans (forall_congr' fun y => forall_congr' fun hy =>
        (hunit2 y hy).symm.trans (hmem2 y hy).symm))
  have hdiv21 : ∀ y (hy : y ∈ S2), ∃ t, ∃ ht : t ∈ S1,
      algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) ∣
        algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single ⟨t, ht⟩ (1 : ℂ)) :=
    fun y hy => exists_dvd_single_of_sameBoundary (J1 := J2) (J2 := J1)
      (l1 := l2) (l2 := l1) (S1 := S2) (S2 := S1) (sf2 := sf1) (xx2 := xx1)
      hS2 hS1 hsfS1 hsf01 hsfpos1 hxx1 (fun p hp => (hbdA p hp).symm) y hy
  have hdiv12 : ∀ x (hx : x ∈ S1), ∃ t, ∃ ht : t ∈ S2,
      algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single ⟨x, hx⟩ (1 : ℂ)) ∣
        algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single ⟨t, ht⟩ (1 : ℂ)) :=
    fun x hx => exists_dvd_single_of_sameBoundary hS1 hS2 hsfS2 hsf02 hsfpos2 hxx2
      hbdA x hx
  obtain ⟨th, hthiff, uA, huA⟩ := exists_addEquiv_and_unitHom_of_two_charts
    (K := ℂ) (A := V.presheaf.stalk q)
    hS1 hsfS1 hsf01 hsfpos1 hxx1 hS2 hsfS2 hsf02 hsfpos2 hxx2 h𝔭1 h𝔭2
    hdiv21 hdiv12
  set wk : Fin n → (V.presheaf.stalk q)ˣ :=
    fun k => uA (Multiplicative.ofAdd (Pi.single k 1)) with hwkdef
  obtain ⟨V0, hV0le, hqV0, srep, hsrep⟩ :=
    TopCat.Presheaf.exists_le_germ_eq_family V.presheaf (x := q)
      (ι := Fin n × Bool)
      (fun kb => if kb.2 then (wk kb.1).val else ((wk kb.1)⁻¹).val)
      (V := ⊤) trivial
  have hgermprod : ∀ k, (V.presheaf.germ V0 q hqV0).hom
        (srep (k, true) * srep (k, false) - 1) = 0 := by
    intro k
    rw [map_sub, map_mul, map_one, hsrep (k, true), hsrep (k, false)]
    simp
  have hex : ∀ k, ∃ W : V.Opens, ∃ hW : W ≤ V0, q ∈ W ∧
      (V.presheaf.map (homOfLE hW).op).hom (srep (k, true) * srep (k, false) - 1) = 0 := by
    intro k
    obtain ⟨W, iW, hqW, hW0⟩ := RingedSpace.exists_res_eq_zero_of_germ_eq_zero
      V.toRingedSpace V0 (srep (k, true) * srep (k, false) - 1) ⟨q, hqV0⟩ (hgermprod k)
    exact ⟨W, CategoryTheory.leOfHom iW, hqW, hW0⟩
  choose Wk hWkle hqWk hWk0 using hex
  set Vall := V0 ⊓ ⨅ k, Wk k with hValldef
  have hqVall : q ∈ Vall := ⟨hqV0, by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hqWk⟩
  obtain ⟨V', hV'aff, hqV', hV'sub⟩ :=
    exists_isAffineOpen_mem_and_subset (U := Vall) hqVall
  have hV'Vall : V' ≤ Vall := hV'sub
  have hV'V0 : V' ≤ V0 := hV'Vall.trans inf_le_left
  have hV'Wk : ∀ k, V' ≤ Wk k :=
    fun k => hV'Vall.trans (inf_le_right.trans (iInf_le _ k))
  haveI : IsDomain Γ(V, V') :=
    @AlgebraicGeometry.IsIntegral.component_integral V _ V' ⟨⟨q, hqV'⟩⟩
  set 𝔮' : Ideal Γ(V, V') := (hV'aff.primeIdealOf ⟨q, hqV'⟩).asIdeal with h𝔮'def
  letI : Algebra Γ(V, V') (V.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨q, hqV'⟩
  haveI : IsLocalization.AtPrime (V.presheaf.stalk q) 𝔮' :=
    hV'aff.isLocalization_stalk ⟨q, hqV'⟩
  have hinj : Function.Injective (algebraMap Γ(V, V') (V.presheaf.stalk q)) := by
    apply IsLocalization.injective (M := 𝔮'.primeCompl)
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro hs0
    subst hs0
    have h0 : (0 : Γ(V, V')) ∉ 𝔮' := hs
    exact h0 (zero_mem _)
  set sk : Fin n → Γ(V, V') :=
    fun k => (V.presheaf.map (homOfLE hV'V0).op).hom (srep (k, true)) with hskdef
  set tk : Fin n → Γ(V, V') :=
    fun k => (V.presheaf.map (homOfLE hV'V0).op).hom (srep (k, false)) with htkdef
  have hsk1 : ∀ k, sk k * tk k = 1 := by
    intro k
    have h0 : (V.presheaf.map (homOfLE hV'V0).op).hom
          (srep (k, true) * srep (k, false) - 1) = 0 := by
      have e1 : (V.presheaf.map (homOfLE hV'V0).op).hom
            (srep (k, true) * srep (k, false) - 1) =
          (V.presheaf.map (homOfLE (hV'Wk k)).op).hom
            ((V.presheaf.map (homOfLE (hWkle k)).op).hom
              (srep (k, true) * srep (k, false) - 1)) := by
        calc (V.presheaf.map (homOfLE hV'V0).op).hom
              (srep (k, true) * srep (k, false) - 1)
            = ((V.presheaf.map ((homOfLE (hWkle k)).op ≫
                (homOfLE (hV'Wk k)).op)).hom) (srep (k, true) * srep (k, false) - 1) := by
              rw [show (homOfLE (hWkle k)).op ≫ (homOfLE (hV'Wk k)).op =
                (homOfLE hV'V0).op from Subsingleton.elim _ _]
          _ = (V.presheaf.map (homOfLE (hV'Wk k)).op).hom
                ((V.presheaf.map (homOfLE (hWkle k)).op).hom
                  (srep (k, true) * srep (k, false) - 1)) := by
              rw [Functor.map_comp]
              rfl
      rw [e1, hWk0 k, map_zero]
    have h0' : sk k * tk k - 1 = 0 := by
      simpa using h0
    exact sub_eq_zero.mp h0'
  set unitk : Fin n → (Γ(V, V'))ˣ :=
    fun k => Units.mkOfMulEqOne (sk k) (tk k) (hsk1 k) with hunitkdef
  have hgermunit : ∀ k, (V.presheaf.germ V' q hqV').hom (unitk k).val = (wk k).val := by
    intro k
    show (V.presheaf.germ V' q hqV').hom (sk k) = (wk k).val
    rw [show sk k = (V.presheaf.map (homOfLE hV'V0).op).hom (srep (k, true)) from rfl,
      TopCat.Presheaf.germ_res_apply]
    simpa using hsrep (k, true)
  let u' : Multiplicative (Fin n → ℤ) →* (Γ(V, V'))ˣ :=
    { toFun := fun z => ∏ k, (unitk k) ^ ((Multiplicative.toAdd z) k),
      map_one' := by simp,
      map_mul' := by
        intro a b
        simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib] }
  have hdecomp : ∀ y : Fin n → ℤ, Multiplicative.ofAdd y =
      ∏ k, (Multiplicative.ofAdd (Pi.single k 1)) ^ (y k) := by
    intro y
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_prod, toAdd_zpow]
    funext i
    simp [Pi.smul_apply, Pi.single_apply, Finset.sum_ite_eq, mul_ite]
  have hmapunit : ∀ k, Units.map (algebraMap Γ(V, V') (V.presheaf.stalk q)).toMonoidHom
        (unitk k) = wk k :=
    fun k => Units.ext (hgermunit k)
  have hgermu : ∀ y : Fin n → ℤ,
      Units.map (algebraMap Γ(V, V') (V.presheaf.stalk q)).toMonoidHom
          (u' (Multiplicative.ofAdd y)) =
        uA (Multiplicative.ofAdd y) := by
    intro y
    show Units.map (algebraMap Γ(V, V') (V.presheaf.stalk q)).toMonoidHom
        (∏ k, (unitk k) ^ (y k)) = uA (Multiplicative.ofAdd y)
    rw [hdecomp y, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro k _
    rw [map_zpow, map_zpow, hmapunit k]
  refine ⟨V', hqV', th, hthiff, u', fun y hy => ?_⟩
  apply hinj
  have hL : algebraMap Γ(V, V') (V.presheaf.stalk q)
        ((V.presheaf.map (homOfLE le_top).op).hom
          (φtop2 (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)))) =
      algebraMap (AddMonoidAlgebra ℂ S2) (V.presheaf.stalk q)
        (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)) := by
    show (V.presheaf.germ V' q hqV').hom
        ((V.presheaf.map (homOfLE le_top).op).hom
          (φtop2 (AddMonoidAlgebra.single ⟨y, hy⟩ (1 : ℂ)))) = _
    rw [TopCat.Presheaf.germ_res_apply]
    exact (hχ2A ⟨y, hy⟩).symm
  have hR : algebraMap Γ(V, V') (V.presheaf.stalk q)
        ((u' (Multiplicative.ofAdd y)).val *
          (V.presheaf.map (homOfLE le_top).op).hom
            (φtop1 (AddMonoidAlgebra.single ⟨th y, (hthiff y).mp hy⟩ (1 : ℂ)))) =
      algebraMap Γ(V, V') (V.presheaf.stalk q) ((u' (Multiplicative.ofAdd y)).val) *
        algebraMap (AddMonoidAlgebra ℂ S1) (V.presheaf.stalk q)
          (AddMonoidAlgebra.single ⟨th y, (hthiff y).mp hy⟩ (1 : ℂ)) := by
    rw [map_mul]
    congr 1
    show (V.presheaf.germ V' q hqV').hom
        ((V.presheaf.map (homOfLE le_top).op).hom
          (φtop1 (AddMonoidAlgebra.single ⟨th y, (hthiff y).mp hy⟩ (1 : ℂ)))) = _
    rw [TopCat.Presheaf.germ_res_apply]
    exact (hχ1A ⟨th y, (hthiff y).mp hy⟩).symm
  have hgermval : algebraMap Γ(V, V') (V.presheaf.stalk q)
        ((u' (Multiplicative.ofAdd y)).val) =
      (uA (Multiplicative.ofAdd y)).val :=
    congrArg Units.val (hgermu y)
  rw [hL, hR, hgermval]
  exact huA ⟨y, hy⟩ ((hthiff y).mp hy)

end HodgeAtoms
