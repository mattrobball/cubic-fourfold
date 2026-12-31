module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Hironaka.Scheme.BlowUp.UniversalProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.boundary_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.cone_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.strata_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.stalk_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.monomial_order
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# The order of the centre of a blow-up along the boundary of a toroidal morphism

The order of an ideal sheaf along boundary components is constant along strata, and for the centre
of a toroidal blow-up it is, on every cone, linear up to a positive multiple.
-/

public section

open AlgebraicGeometry CategoryTheory
open MvPolynomial (X monomial)

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A polynomial ring map sends some monomial into an ideal `J` if every prime containing `J`
contains the image of a variable. -/
private theorem exists_monomial_mem {ι R : Type*} [Fintype ι] [CommRing R]
    (φ : MvPolynomial ι ℂ →+* R) (J : Ideal R)
    (h : ∀ p : Ideal R, p.IsPrime → J ≤ p → ∃ i, φ (X i) ∈ p) :
    ∃ K : ι →₀ ℕ, φ (monomial K 1) ∈ J := by
  have hrad : ∏ i, φ (X i) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.2 fun p hp => ?_
    obtain ⟨i, hi⟩ := h p hp.2 hp.1
    exact Ideal.mem_of_dvd p (Finset.dvd_prod_of_mem (fun i => φ (X i)) (Finset.mem_univ i)) hi
  obtain ⟨m, hm⟩ := hrad
  refine ⟨∑ i, Finsupp.single i m, ?_⟩
  rw [MvPolynomial.monomial_sum_one, map_prod]
  simp only [← MvPolynomial.X_pow_eq_monomial, map_pow]
  rwa [Finset.prod_pow]

/-- Whether an ideal sheaf lies in the monomial ideal of weight `k` of the boundary components
agrees at a point of a cell and at a point of a face containing the weight. -/
@[blueprint "HodgeAtoms.stalkIdeal_le_boundaryOrder_iff_of_faceLE"]
theorem stalkIdeal_le_boundaryOrder_iff_of_faceLE {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    [TopologicalSpace.NoetherianSpace W.left]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (I : W.left.IdealSheafData) {c d : (ConeComplex.mk _ hK).Cell}
    (hdc : (ConeComplex.mk _ hK).faceLE d c) {z z' : W.left}
    (hz : z ∈ toroidalBoundaryComplex.carrier c) (hz' : z' ∈ toroidalBoundaryComplex.carrier d)
    (u : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ)
    (hu : ∀ r, u r ≠ 0 → r ∈ (ConeComplex.mk _ hK).rays d) (k : ℕ) :
    I.stalkIdeal z ≤
        (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
        (_ : k ≤ Finsupp.weight u a), ∏ r ∈ a.support,
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨toroidalBoundaryComplex.component r,
            (toroidalBoundaryComplex.component r).isClosed⟩ :
              TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r) ↔
      I.stalkIdeal z' ≤
        (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
        (_ : k ≤ Finsupp.weight u a), ∏ r ∈ a.support,
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨toroidalBoundaryComplex.component r,
            (toroidalBoundaryComplex.component r).isClosed⟩ :
              TopologicalSpace.Closeds W.left)).stalkIdeal z' ^ a r) := by
  let T : Set W.left := ⋂ r ∈ {r | u r ≠ 0},
    (toroidalBoundaryComplex.component r : Set W.left)
  have hT : IsClosed T :=
    isClosed_biInter fun r _ => (toroidalBoundaryComplex.component r).isClosed
  have hdT : toroidalBoundaryComplex.carrier d ⊆ T := fun y hy =>
    Set.mem_iInter₂.2 fun r hr =>
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d hy r).1 (hu r hr)
  have hC : _root_.IsPreconnected (closure (toroidalBoundaryComplex.carrier d)) := by
    rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn d hz']
    exact isPreconnected_connectedComponentIn.closure
  refine iff_of_isPreconnected_of_specializes hT
    (fun y => I.stalkIdeal y ≤
      (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
      (_ : k ≤ Finsupp.weight u a), ∏ r ∈ a.support,
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal y ^ a r))
    (fun y y' hyy' hy hy' => ?_) hC (closure_minimal hdT hT)
    ((toroidalBoundaryComplex.faceLE_iff d c).1 hdc hz) (subset_closure hz')
  obtain ⟨v, hv⟩ := exists_boundary_valuation hf y' u fun r hr => Set.mem_iInter₂.1 hy' r hr
  refine stalkIdeal_le_iSup_prod_iff_of_specializes
    (κ := (toroidalBoundaryComplex W.left (U : Set W.left)).Ray) I
    (fun r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray =>
      Scheme.IdealSheafData.vanishingIdeal
      (⟨toroidalBoundaryComplex.component r,
        (toroidalBoundaryComplex.component r).isClosed⟩ : TopologicalSpace.Closeds W.left))
    u hyy' (fun r hr => ?_) v hv k
  change y ∈ ((Scheme.IdealSheafData.vanishingIdeal
    (⟨toroidalBoundaryComplex.component r,
      (toroidalBoundaryComplex.component r).isClosed⟩ :
        TopologicalSpace.Closeds W.left)).support : Set W.left)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact Set.mem_iInter₂.1 hy r hr

/-- At a point of a cell, the orders along the boundary of the centre of a blow-up which is trivial
on `U` are, on every cone of the fan, linear up to a positive multiple. -/
@[blueprint "HodgeAtoms.exists_exponent_on_cone_boundaryOrder"]
theorem exists_exponent_on_cone_boundaryOrder {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (I : W.left.IdealSheafData) (hIU : I.comap U.ι = ⊤) (hI : IsBlowUp I f.left)
    {c : (ConeComplex.mk _ hK).Cell} [inst : Fintype ((ConeComplex.mk _ hK).rays c)]
    {z : W.left} (hz : z ∈ toroidalBoundaryComplex.carrier c)
    (Uf : Finset ((ConeComplex.mk _ hK).rays c → ℕ))
    (σ : PointedCone ℝ ((ConeComplex.mk _ hK).rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones) :
    ∃ N : ℕ, 0 < N ∧ ∃ a : (ConeComplex.mk _ hK).rays c → ℕ, ∀ u ∈ Uf,
      N * sSup {k : ℕ | I.stalkIdeal z ≤
          ⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
          (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨toroidalBoundaryComplex.component r,
              (toroidalBoundaryComplex.component r).isClosed⟩ :
                TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r} ≤ ∑ r, a r * u r ∧
        (∑ r, a r * u r = N * sSup {k : ℕ | I.stalkIdeal z ≤
          ⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
          (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨toroidalBoundaryComplex.component r,
              (toroidalBoundaryComplex.component r).isClosed⟩ :
                TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r} ↔ (fun r => (u r : ℝ)) ∈ σ) := by
  classical
  have : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  obtain rfl : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
  let _ : ∀ d : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays d) :=
    fun d => Fintype.ofFinite _
  obtain ⟨O, b, q, φ, jO, hq, hφ, hjO, hjb, hprime, hP⟩ := exists_boundary_chart hf hz
  have hdom : IsDomain (W.left.presheaf.stalk z) := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hzA, -⟩ :=
      W.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    have : Nonempty A := ⟨⟨z, hzA⟩⟩
    let := W.left.presheaf.algebra_section_stalk ⟨z, hzA⟩
    have := hA.isLocalization_stalk ⟨z, hzA⟩
    exact IsLocalization.isDomain_of_atPrime (W.left.presheaf.stalk z)
      (hA.primeIdealOf ⟨z, hzA⟩).asIdeal
  let : Algebra (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
      (W.left.presheaf.stalk z) := φ.toAlgebra
  have : Module.Flat (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
      (W.left.presheaf.stalk z) := hφ
  have hval (u : (ConeComplex.mk _ hK).rays c → ℕ) :=
    exists_weightAddValuation (k := ℂ) (R := W.left.presheaf.stalk z) u
      ((Ideal.Quotient.isDomain_iff_prime _).2 (hprime _))
  choose val hfil hmon using hval
  have : Flat (jO ≫ O.ι) := by
    rw [hjO]
    infer_instance
  have hJ : I.comap (jO ≫ O.ι) = Scheme.IdealSheafData.ofIdealTop
      ((I.stalkIdeal z).map (Scheme.ΓSpecIso (W.left.presheaf.stalk z)).inv.hom) := by
    rw [hjO]
    exact comap_fromSpecStalk_eq_ofIdealTop_stalkIdeal I z
  have hprimes (p : Ideal (W.left.presheaf.stalk z)) (hp : p.IsPrime)
      (hJp : I.stalkIdeal z ≤ p) : ∃ r : (ConeComplex.mk _ hK).rays c, φ (X r) ∈ p := by
    let p' : PrimeSpectrum (W.left.presheaf.stalk z) := ⟨p, hp⟩
    have hyI : W.left.fromSpecStalk z p' ∈ I.support :=
      (fromSpecStalk_mem_support_iff I z p').2 hJp
    have hyU : W.left.fromSpecStalk z p' ∉ (U : Set W.left) := by
      intro hy
      have : (⟨_, hy⟩ : U.toScheme) ∈ (I.comap U.ι).support := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hyI
      rw [hIU, Scheme.IdealSheafData.support_top] at this
      exact this
    obtain ⟨r, hr⟩ := exists_mem_component_of_notMem U.isOpen hyU
    have hyz : W.left.fromSpecStalk z p' ⤳ z := by
      have : W.left.fromSpecStalk z p' ∈ Set.range (W.left.fromSpecStalk z) := ⟨p', rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hzr : z ∈ toroidalBoundaryComplex.component r :=
      hyz.mem_closed (toroidalBoundaryComplex.component r).isClosed hr
    have hrc : r ∈ (ConeComplex.mk _ hK).rays c :=
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hz r).2 hzr
    refine ⟨⟨r, hrc⟩, ?_⟩
    have hle : (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal z ≤ p := by
      refine (fromSpecStalk_mem_support_iff _ z p').1 ?_
      change _ ∈ ((Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).support : Set W.left)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hr
    refine hle ?_
    have h := hP ⟨r, hrc⟩
    exact h ▸ Ideal.mem_span_singleton_self _
  have halg : algebraMap (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
      (W.left.presheaf.stalk z) = φ := RingHom.algebraMap_toAlgebra φ
  have hjb' : jO ≫ b = Spec.map (CommRingCat.ofHom (algebraMap
      (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ) (W.left.presheaf.stalk z))) ≫
      (AffineSpace.SpecIso ((ConeComplex.mk _ hK).rays c) (.of ℂ)).inv := by
    rw [halg]
    exact hjb
  obtain ⟨Kx, hKx⟩ := exists_monomial_mem φ (I.stalkIdeal z) hprimes
  have hKx' : algebraMap (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
      (W.left.presheaf.stalk z) (monomial Kx 1) ∈ I.stalkIdeal z := by
    rw [halg]
    exact hKx
  have : IsDomain (W.left.presheaf.stalk z) := hdom
  obtain ⟨N, hN, a, ha⟩ := @exists_exponent_on_cone_of_isBlowUp _ _ f.left I hI O _ Δ c _ b q hq
    (W.left.presheaf.stalk z) _ hdom _ _ jO hjb' _ (I.stalkIdeal z) hJ Kx hKx' val hfil hmon Uf σ hσ
  refine ⟨N, hN, a, fun u hu => ?_⟩
  have hF (k : ℕ) :
      (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
      (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r) =
        (Ideal.span ((fun a => monomial a (1 : ℂ)) '' {a | k ≤ Finsupp.weight u a})).map
          (algebraMap (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
            (W.left.presheaf.stalk z)) := by
    have h := iSup_prod_pow_eq_map_monomial (k := ℂ) ((ConeComplex.mk _ hK).rays c) φ
      (fun r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray =>
        (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal z) hP (Function.extend Subtype.val u 0)
      (fun r hr => Function.extend_apply' u
        (0 : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ) r
        fun ⟨s, hs⟩ => hr (hs ▸ s.2)) k
    have hu' : (fun r : (ConeComplex.mk _ hK).rays c => Function.extend Subtype.val u 0 r.1) = u :=
      funext fun r => Subtype.val_injective.extend_apply u 0 r
    rw [hu'] at h
    rw [halg]
    exact h
  have hmemF (k : ℕ) : I.stalkIdeal z ≤
      (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
      (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r) ↔
      (k : ℕ∞) ≤ ⨅ g ∈ I.stalkIdeal z, val u g := by
    rw [hF]
    simp only [le_iInf_iff, hfil]
    exact Iff.rfl
  obtain ⟨ha1, ha2⟩ := ha u hu
  have hfin : ⨅ g ∈ I.stalkIdeal z, val u g ≠ ⊤ := by
    intro h
    rw [h, ENat.mul_top (by exact_mod_cast hN.ne')] at ha1
    exact ENat.natCast_ne_top _ (top_le_iff.1 ha1)
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.1 hfin
  have hn : sSup {k : ℕ | I.stalkIdeal z ≤
      (⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
      (_ : k ≤ Finsupp.weight (Function.extend Subtype.val u 0) a), ∏ r ∈ a.support,
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ :
            TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r)} = l := by
    refine (congrArg sSup (Set.ext fun k => ?_ : _ = Set.Iic l)).trans csSup_Iic
    refine (hmemF k).trans ?_
    rw [← hl]
    exact Nat.cast_le
  rw [hn]
  rw [← hl] at ha1 ha2
  exact ⟨by exact_mod_cast ha1, Iff.trans (by exact_mod_cast Iff.rfl) ha2⟩

end HodgeAtoms
