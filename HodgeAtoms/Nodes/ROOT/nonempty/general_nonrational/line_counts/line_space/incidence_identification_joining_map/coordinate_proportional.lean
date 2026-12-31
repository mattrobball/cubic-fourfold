module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Two families of homogeneous coordinates generating the unit ideal define the same `A`-point
of projective space only if they differ by a global unit of `A`. -/
@[blueprint "projective_coordinate_proportional"]
theorem projective_coordinate_proportional
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type} [Fintype ι]
    (x x' : ι → A)
    (hx : Ideal.span (Set.range x) = ⊤)
    (hx' : Ideal.span (Set.range x') = ⊤)
    (heq : projectiveCoordinatePoint (R := R) x hx =
      projectiveCoordinatePoint (R := R) x' hx') :
    ∃ u : Aˣ, ∀ k : ι, x' k = (u : A) * x k := by
  classical
  let 𝒜 := homogeneousSubmodule ι (ULift.{u} ℤ)
  -- Prove the local cross-product identity for an abstract affine scheme `S` so that
  -- `Γ(S, U)` keeps its `CommRing` instance without unfolding `Spec`.
  have hratio_gen : ∀ (S : Scheme.{u}) [IsAffine S]
      (f_x f_x' : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(S, ⊤))
      (hfx : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x = ⊤)
      (hfx' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x' = ⊤)
      (_ : Proj.fromOfGlobalSections 𝒜 f_x hfx = Proj.fromOfGlobalSections 𝒜 f_x' hfx')
      (j i k : ι),
      (S.presheaf.map (homOfLE (show S.basicOpen (f_x (X j)) ≤ ⊤ from le_top)).op).hom
        (f_x (X k) * f_x' (X i) - f_x' (X k) * f_x (X i)) = 0 := by
    intro S _ f_x f_x' hfx hfx' hproj j i k
    have hXj : (X j : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 1 := isHomogeneous_X _ j
    let U : S.Opens := S.basicOpen (f_x (X j))
    let U' : S.Opens := S.basicOpen (f_x' (X j))
    let res := (S.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
    have hU : U = U' := by
      rw [show U = Proj.fromOfGlobalSections 𝒜 f_x hfx ⁻¹ᵁ Proj.basicOpen 𝒜 (X j) from
          (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f_x hfx Nat.zero_lt_one hXj).symm,
        hproj,
        Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f_x' hfx' Nat.zero_lt_one hXj]
    have hres_x : U.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x)
          (S.toRingedSpace.isUnit_res_basicOpen (f_x (X j))))) ≫
        Proj.awayι 𝒜 (X j) hXj Nat.zero_lt_one =
        U.ι ≫ Proj.fromOfGlobalSections 𝒜 f_x hfx := by
      have h1 := Proj.fromOfGlobalSections_resLE 𝒜 f_x hfx Nat.zero_lt_one hXj
      have h2 := TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f_x Nat.zero_lt_one hXj
      have h3 := congrArg (· ≫ (Proj.basicOpen 𝒜 (X j)).ι) (h1.trans h2)
      simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι, Proj.basicOpenIsoSpec_inv_ι] using h3.symm
    have hres_x' : U'.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜
          ((S.presheaf.map (homOfLE (show U' ≤ ⊤ from le_top)).op).hom.comp f_x')
          (S.toRingedSpace.isUnit_res_basicOpen (f_x' (X j))))) ≫
        Proj.awayι 𝒜 (X j) hXj Nat.zero_lt_one =
        U'.ι ≫ Proj.fromOfGlobalSections 𝒜 f_x' hfx' := by
      have h1 := Proj.fromOfGlobalSections_resLE 𝒜 f_x' hfx' Nat.zero_lt_one hXj
      have h2 := TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f_x' Nat.zero_lt_one hXj
      have h3 := congrArg (· ≫ (Proj.basicOpen 𝒜 (X j)).ι) (h1.trans h2)
      simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι, Proj.basicOpenIsoSpec_inv_ι] using h3.symm
    have hux : IsUnit (res (f_x (X j))) :=
      S.toRingedSpace.isUnit_res_basicOpen (f_x (X j))
    have hux' : IsUnit (res (f_x' (X j))) := by
      have htr : ∀ (V : S.Opens) (hUV : U = V),
          IsUnit ((S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom (f_x' (X j))) →
          IsUnit (res (f_x' (X j))) := by
        intro V hUV hV; subst hUV; exact hV
      exact htr U' hU (S.toRingedSpace.isUnit_res_basicOpen (f_x' (X j)))
    have hspec_eq :
        U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x) hux)) =
        U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x') hux')) := by
      apply (cancel_mono (Proj.awayι 𝒜 (X j) hXj Nat.zero_lt_one)).mp
      simp only [Category.assoc]
      rw [hres_x, hproj]
      have hsub : ∀ (V : S.Opens) (hUV : U = V)
          (huV : IsUnit ((S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom (f_x' (X j)))),
          V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜
            ((S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom.comp f_x') huV)) ≫
            Proj.awayι 𝒜 (X j) hXj Nat.zero_lt_one =
            V.ι ≫ Proj.fromOfGlobalSections 𝒜 f_x' hfx' →
          U.ι ≫ Proj.fromOfGlobalSections 𝒜 f_x' hfx' =
          U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x') hux')) ≫
            Proj.awayι 𝒜 (X j) hXj Nat.zero_lt_one := by
        intro V hUV huV hV
        subst hUV
        exact hV.symm
      exact hsub U' hU _ hres_x'
    have hAffU : IsAffineOpen U :=
      (isAffineOpen_top S).basicOpen (f_x (X j))
    have : IsAffine U.toScheme := hAffU
    have : IsIso U.toSpecΓ := by
      dsimp [Scheme.Opens.toSpecΓ]
      infer_instance
    have hmap_eq :
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x) hux)) =
        Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (res.comp f_x') hux')) :=
      (cancel_epi U.toSpecΓ).mp hspec_eq
    have hlift_eq : Away.lift 𝒜 (res.comp f_x) hux = Away.lift 𝒜 (res.comp f_x') hux' :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hmap_eq)
    have hval (m : ι) :
        res (f_x (X m)) * ↑(hux.unit)⁻¹ = res (f_x' (X m)) * ↑(hux'.unit)⁻¹ := by
      have hXm : (X m : MvPolynomial ι (ULift.{u} ℤ)) ∈ 𝒜 (1 • 1) := by
        simpa [𝒜] using (isHomogeneous_X (ULift.{u} ℤ) m : (X m).IsHomogeneous 1)
      have hm := congrArg (fun φ => φ (Away.mk 𝒜 hXj 1 (X m) hXm)) hlift_eq
      simpa [Away.lift_mk, pow_one] using hm
    have hmul :
        (res (f_x (X k)) * ↑(hux.unit)⁻¹) * (res (f_x' (X i)) * ↑(hux'.unit)⁻¹) =
        (res (f_x' (X k)) * ↑(hux'.unit)⁻¹) * (res (f_x (X i)) * ↑(hux.unit)⁻¹) := by
      rw [hval k, ← hval i]
    have hcancel :
        res (f_x (X k)) * res (f_x' (X i)) = res (f_x' (X k)) * res (f_x (X i)) := by
      let ux : Γ(S, U) := hux.unit
      let ux' : Γ(S, U) := hux'.unit
      let uxinv : Γ(S, U) := ↑(hux.unit)⁻¹
      let ux'inv : Γ(S, U) := ↑(hux'.unit)⁻¹
      have hux_mul : uxinv * ux = 1 := Units.inv_mul hux.unit
      have hux'_mul : ux'inv * ux' = 1 := Units.inv_mul hux'.unit
      have h0 : (res (f_x (X k)) * uxinv) * (res (f_x' (X i)) * ux'inv) * (ux * ux') =
          (res (f_x' (X k)) * ux'inv) * (res (f_x (X i)) * uxinv) * (ux * ux') :=
        congrArg (· * (ux * ux')) hmul
      have h1 : (res (f_x (X k)) * uxinv) * (res (f_x' (X i)) * ux'inv) * (ux * ux') =
          res (f_x (X k)) * res (f_x' (X i)) := by
        calc
          _ = res (f_x (X k)) * res (f_x' (X i)) * ((uxinv * ux) * (ux'inv * ux')) := by ring
          _ = res (f_x (X k)) * res (f_x' (X i)) := by rw [hux_mul, hux'_mul]; ring
      have h2 : (res (f_x' (X k)) * ux'inv) * (res (f_x (X i)) * uxinv) * (ux * ux') =
          res (f_x' (X k)) * res (f_x (X i)) := by
        calc
          _ = res (f_x' (X k)) * res (f_x (X i)) * ((uxinv * ux) * (ux'inv * ux')) := by ring
          _ = res (f_x' (X k)) * res (f_x (X i)) := by rw [hux_mul, hux'_mul]; ring
      rw [h1, h2] at h0
      exact h0
    rw [map_sub, map_mul, map_mul, hcancel, sub_self]
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let f_x : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x)
  let f_x' : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp (eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x')
  have hfx : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x = ⊤ := by
    rw [eq_top_iff, ← Ideal.map_top eA.inv.hom, ← hx, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hX := Ideal.mem_map_of_mem f_x
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one (isHomogeneous_X (ULift.{u} ℤ) i))
    simpa [f_x] using hX
  have hfx' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f_x' = ⊤ := by
    rw [eq_top_iff, ← Ideal.map_top eA.inv.hom, ← hx', Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hX := Ideal.mem_map_of_mem f_x'
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 Nat.zero_lt_one (isHomogeneous_X (ULift.{u} ℤ) i))
    simpa [f_x'] using hX
  have hproj : Proj.fromOfGlobalSections 𝒜 f_x hfx = Proj.fromOfGlobalSections 𝒜 f_x' hfx' := by
    have h := congrArg (· ≫ pullback.snd _ _) heq
    simpa [projectiveCoordinatePoint, 𝒜, f_x, f_x', eA] using h
  -- Glue vanishing on the open cover `{D(x j)}` of `Spec A`.
  have hcover : ⨆ j : ι, (Spec (CommRingCat.of A)).basicOpen (f_x (X j)) = ⊤ := by
    have hspan_top : Ideal.span (Set.range fun j : ι => f_x (X j)) = ⊤ := by
      have hcomp : (fun j : ι => f_x (X j)) = eA.inv.hom ∘ x := by
        ext j; simp [f_x]
      rw [hcomp, Set.range_comp, ← Ideal.map_span, hx, Ideal.map_top]
    ext1
    apply compl_injective
    simp only [TopologicalSpace.Opens.coe_iSup, Set.compl_iUnion, ← Scheme.zeroLocus_singleton,
      ← Scheme.zeroLocus_iUnion, Set.iUnion_singleton_eq_range, TopologicalSpace.Opens.coe_top,
      Set.compl_univ]
    rw [← Scheme.zeroLocus_span, hspan_top]
    simp
  have hcross : ∀ i k : ι, x k * x' i = x' k * x i := by
    intro i k
    have hglob : f_x (X k) * f_x' (X i) - f_x' (X k) * f_x (X i) = 0 := by
      have hglob_gen : ∀ (S : Scheme.{u}) [IsAffine S]
          (gx gx' : MvPolynomial ι (ULift.{u} ℤ) →+* Γ(S, ⊤))
          (hgx : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map gx = ⊤)
          (hgx' : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map gx' = ⊤)
          (_ : Proj.fromOfGlobalSections 𝒜 gx hgx = Proj.fromOfGlobalSections 𝒜 gx' hgx')
          (_ : ⨆ j : ι, S.basicOpen (gx (X j)) = ⊤),
          gx (X k) * gx' (X i) - gx' (X k) * gx (X i) = 0 := by
        intro S _ gx gx' hgx hgx' hpr hcov
        refine TopCat.Presheaf.IsSheaf.section_ext S.sheaf.property fun p _ => ?_
        have hp : p ∈ ⨆ j : ι, S.basicOpen (gx (X j)) := by rw [hcov]; trivial
        obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
        refine ⟨S.basicOpen (gx (X j)), le_top, hj, ?_⟩
        exact (hratio_gen S gx gx' hgx hgx' hpr j i k).trans (map_zero _).symm
      exact hglob_gen (Spec (CommRingCat.of A)) f_x f_x' hfx hfx' hproj hcover
    have happly := congrArg eA.hom.hom hglob
    have hfx_eval (m : ι) : eA.hom.hom (f_x (X m)) = x m := by
      have : f_x (X m) = eA.inv.hom (x m) := by simp [f_x]
      rw [this]
      exact ConcreteCategory.congr_hom eA.inv_hom_id (x m)
    have hfx'_eval (m : ι) : eA.hom.hom (f_x' (X m)) = x' m := by
      have : f_x' (X m) = eA.inv.hom (x' m) := by simp [f_x']
      rw [this]
      exact ConcreteCategory.congr_hom eA.inv_hom_id (x' m)
    simp only [map_sub, map_mul, map_zero, hfx_eval, hfx'_eval] at happly
    exact sub_eq_zero.mp happly
  have h1x : (1 : A) ∈ Ideal.span (Set.range x) := by rw [hx]; trivial
  have h1x' : (1 : A) ∈ Ideal.span (Set.range x') := by rw [hx']; trivial
  rw [Ideal.mem_span_range_iff_exists_fun] at h1x h1x'
  obtain ⟨a, ha⟩ := h1x
  obtain ⟨c, hc⟩ := h1x'
  let uval : A := ∑ i, a i * x' i
  let vval : A := ∑ i, c i * x i
  have hu_mul (k : ι) : uval * x k = x' k := by
    calc
      uval * x k = ∑ i, a i * (x k * x' i) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, a i * (x' k * x i) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hcross i k]
      _ = (∑ i, a i * x i) * x' k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = x' k := by
        have : ∑ i, a i * x i = 1 := by simpa [smul_eq_mul] using ha
        rw [this, one_mul]
  have hv_mul (k : ι) : vval * x' k = x k := by
    calc
      vval * x' k = ∑ i, c i * (x i * x' k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, c i * (x' i * x k) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hcross k i]
      _ = (∑ i, c i * x' i) * x k := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = x k := by
        have : ∑ i, c i * x' i = 1 := by simpa [smul_eq_mul] using hc
        rw [this, one_mul]
  have huv : uval * vval = 1 := by
    calc
      uval * vval = ∑ i, a i * (vval * x' i) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, a i * x i := by refine Finset.sum_congr rfl fun i _ => by rw [hv_mul i]
      _ = 1 := by simpa [smul_eq_mul] using ha
  exact ⟨⟨uval, vval, huv, mul_comm uval vval ▸ huv⟩, fun k => (hu_mul k).symm⟩

end HodgeAtoms
