module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.RingTheory.Valuation.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.good_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.stalk_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.monomial_order
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Coordinates and monomial valuations at a point of a toroidal morphism

At every point of the base of a morphism realizing a subdivision, the local ring is flat over the
polynomial ring on the rays of the cell of the point, the boundary components through the point are
cut out by the coordinates, and every weight on these components has a monomial valuation.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial (X)

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A chart at a point of the cell `c` of a realization, on the local ring of the point. -/
@[blueprint "HodgeAtoms.exists_boundary_chart"]
theorem exists_boundary_chart {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    {z : W.left} {c : (ConeComplex.mk _ hK).Cell} (hz : z ∈ toroidalBoundaryComplex.carrier c) :
    ∃ (O : W.left.Opens) (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒))
      (q : (f.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization)
      (φ : MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ →+* W.left.presheaf.stalk z)
      (jO : Spec (W.left.presheaf.stalk z) ⟶ O.toScheme),
      IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left ∧ φ.Flat ∧
      jO ≫ O.ι = W.left.fromSpecStalk z ∧
      jO ≫ b = Spec.map (CommRingCat.ofHom φ) ≫
        (AffineSpace.SpecIso ((ConeComplex.mk _ hK).rays c) (.of ℂ)).inv ∧
      (∀ S : Set ((ConeComplex.mk _ hK).rays c),
        ((Ideal.span ((fun i => (X i : MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)) '' S)).map
          φ).IsPrime) ∧
      ∀ r : (ConeComplex.mk _ hK).rays c,
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨toroidalBoundaryComplex.component r.1,
            (toroidalBoundaryComplex.component r.1).isClosed⟩ :
              TopologicalSpace.Closeds W.left)).stalkIdeal z = Ideal.span {φ (X r)} := by
  have : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  obtain ⟨O, hzO, b, hbs, -, -, hcoord, q, hq⟩ := hf.exists_coordinates hz
  obtain ⟨φ, jO, hφ, hjO, hjb, hprime⟩ :=
    exists_flat_stalk_of_smooth_chart O ((ConeComplex.mk _ hK).rays c) b z hzO
  -- vanishing of a coordinate at a generization of `z`
  have hmem (r : (ConeComplex.mk _ hK).rays c) (p : PrimeSpectrum (W.left.presheaf.stalk z)) :
      φ (X r) ∈ p.asIdeal ↔ W.left.fromSpecStalk z p ∈ toroidalBoundaryComplex.component r.1 := by
    have happ : (jO ≫ b).appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (W.left.presheaf.stalk z)).inv (φ (X r)) := by
      rw [hjb, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord]
      exact (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) (X r)).symm
    have h1 := hcoord r (jO p)
    have h2 := mem_zeroLocus_coord_iff (jO ≫ b) r p
    rw [happ, basicOpen_eq_of_affine] at h2
    have h3 : O.ι (jO p) = W.left.fromSpecStalk z p := by
      rw [← hjO]
      rfl
    rw [h3] at h1
    refine Iff.trans ?_ h1
    refine Iff.trans ?_ h2.symm
    exact not_not.symm
  have hzr (r : (ConeComplex.mk _ hK).rays c) : φ (X r) ∈
      IsLocalRing.maximalIdeal (W.left.presheaf.stalk z) := by
    refine (hmem r (IsLocalRing.closedPoint _)).2 ?_
    rw [Scheme.fromSpecStalk_closedPoint]
    exact (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hz r.1).1 r.2
  refine ⟨O, b, q, φ, jO, hq, hφ, hjO, hjb, hprime hzr, fun r => ?_⟩
  refine stalkIdeal_vanishingIdeal_eq_span_of_forall_mem_iff _ z (φ (X r)) ?_ (hmem r)
  have h := hprime hzr {r}
  rwa [Set.image_singleton, Ideal.map_span, Set.image_singleton] at h

/-- Every weight on the boundary components through a point has a monomial valuation on the local
ring of the point. -/
@[blueprint "HodgeAtoms.exists_boundary_valuation"]
theorem exists_boundary_valuation {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    (z : W.left) (u : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray → ℕ)
    (hu : ∀ r, u r ≠ 0 → z ∈ toroidalBoundaryComplex.component r) :
    ∃ v : AddValuation (W.left.presheaf.stalk z) ℕ∞,
      ∀ (k : ℕ) (g : W.left.presheaf.stalk z), (k : ℕ∞) ≤ v g ↔
        g ∈ ⨆ (a : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray →₀ ℕ)
          (_ : k ≤ Finsupp.weight u a), ∏ r ∈ a.support,
          (Scheme.IdealSheafData.vanishingIdeal
            (⟨toroidalBoundaryComplex.component r,
              (toroidalBoundaryComplex.component r).isClosed⟩ :
                TopologicalSpace.Closeds W.left)).stalkIdeal z ^ a r := by
  have : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  obtain ⟨c, hz⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) z
  let _ : ∀ d : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays d) :=
    fun d => Fintype.ofFinite _
  obtain ⟨O, b, q, φ, jO, -, hφ, -, -, hprime, hP⟩ := exists_boundary_chart hf hz
  let : Algebra (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ) (W.left.presheaf.stalk z) :=
    φ.toAlgebra
  have : Module.Flat (MvPolynomial ((ConeComplex.mk _ hK).rays c) ℂ)
      (W.left.presheaf.stalk z) := hφ
  have : Finite ((ConeComplex.mk _ hK).rays c) := Subtype.finite
  have hur : ∀ r ∉ (ConeComplex.mk _ hK).rays c, u r = 0 := by
    intro r hr
    by_contra h
    exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hz r).2 (hu r h))
  obtain ⟨v, hv, -⟩ := exists_weightAddValuation (k := ℂ) (R := W.left.presheaf.stalk z)
    (fun r : (ConeComplex.mk _ hK).rays c => u r.1)
    ((Ideal.Quotient.isDomain_iff_prime _).2 (hprime _))
  refine ⟨v, fun k g => ?_⟩
  rw [iSup_prod_pow_eq_map_monomial (k := ℂ) ((ConeComplex.mk _ hK).rays c) φ
    (fun r => (Scheme.IdealSheafData.vanishingIdeal
      (⟨toroidalBoundaryComplex.component r,
        (toroidalBoundaryComplex.component r).isClosed⟩ :
          TopologicalSpace.Closeds W.left)).stalkIdeal z) hP u hur k]
  exact hv k g

end HodgeAtoms
