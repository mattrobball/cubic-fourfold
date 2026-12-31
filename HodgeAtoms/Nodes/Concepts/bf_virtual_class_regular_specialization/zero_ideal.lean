module

public import Mathlib.AlgebraicGeometry.AffineSpace
import TauCeti.RingTheory.MvPolynomial.Ideal

public section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- In the standard affine coordinates, the ideal of the centre inside
the zero section is the sum of the extended ideal and the variables. -/
theorem regularSpecialization_zeroIdeal {T Y : Scheme.{0}} [IsAffine Y]
    (i : T ⟶ Y) (σ : Type) :
    let M := MvPolynomial σ Γ(Y, ⊤)
    let o := AffineSpace.homOfVector i (fun _ : σ => 0)
    let e := AffineSpace.isoOfIsAffine σ Y
    let u := ((Scheme.ΓSpecIso (.of M)).inv ≫ (o ≫ e.hom).appTop).hom
    u = i.appTop.hom.comp constantCoeff ∧
      RingHom.ker u = (RingHom.ker i.appTop.hom).map C ⊔ Ideal.span (Set.range (X : σ → M)) := by
  intro M o e u
  let π := 𝔸(σ; Y) ↘ Y
  have hu : u = i.appTop.hom.comp constantCoeff := by
    have hm : u = o.appTop.hom.comp (eval₂Hom π.appTop.hom (AffineSpace.coord Y)) := by
      unfold u e
      rw [Scheme.Hom.comp_appTop, AffineSpace.isoOfIsAffine_hom_appTop, Category.assoc,
        Iso.inv_hom_id_assoc]
      rfl
    rw [hm]
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, eval₂Hom_C, constantCoeff_C]
      have ho : o ≫ π = i := AffineSpace.homOfVector_over _ _
      rw [← ho, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
      rfl
    · intro a
      simp only [RingHom.comp_apply, eval₂Hom_X', constantCoeff_X, map_zero]
      exact AffineSpace.homOfVector_appTop_coord i (fun _ : σ => 0) a
  refine ⟨hu, ?_⟩
  let c : M →+* Γ(Y, ⊤) := constantCoeff
  have hc : Function.Surjective c := fun a => ⟨C a, DFunLike.congr_fun (constantCoeff_comp_C _ σ) a⟩
  have h := Ideal.comap_map_of_surjective c hc ((RingHom.ker i.appTop.hom).map C)
  rw [Ideal.map_map, show c.comp C = RingHom.id _ from constantCoeff_comp_C _ _,
    Ideal.map_id] at h
  rw [hu]
  refine h.trans ?_
  change _ ⊔ RingHom.ker (constantCoeff (σ := σ) (R := Γ(Y, ⊤))) = _
  rw [ker_constantCoeff]

end HodgeAtoms.Stack
