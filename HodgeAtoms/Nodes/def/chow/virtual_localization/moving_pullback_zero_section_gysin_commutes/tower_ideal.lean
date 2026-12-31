module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.RingTheory.MvPolynomial.Ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.rees_adjoin.api

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- In polynomial coordinates the composite centre adds the ideal of all variables. -/
theorem towerCentreIdeal {R σ : Type} [CommRing R] [Fintype σ] {U : Scheme.{0}}
    (d : U ⟶ Spec (.of R)) :
    let s := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)))
    let I := (d.ker.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (.of R)).hom.hom
    ((d ≫ s).ker.ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (.of (MvPolynomial σ R))).hom.hom = reesTowerIdeal I σ := by
  intro s I
  let e : MvPolynomial σ R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => 0)
  have sur : Function.Surjective e := fun x => ⟨MvPolynomial.C x, by simp [e]⟩
  have he : e = MvPolynomial.constantCoeff :=
    RingHom.ext fun _ => MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ (fun _ _ => rfl)
  have hI : I.comap e = reesTowerIdeal I σ := by
    have hh : (I.map (MvPolynomial.C : R →+* MvPolynomial σ R)).map e = I := by
      rw [Ideal.map_map, show e.comp MvPolynomial.C = RingHom.id R by ext; simp [e], Ideal.map_id]
    have h := Ideal.comap_map_of_surjective' e sur (I.map MvPolynomial.C)
    rw [hh, he, MvPolynomial.ker_constantCoeff] at h
    rw [he, h, reesTowerIdeal_eq]
  rw [← hI]
  unfold I
  rw [← Scheme.Hom.ker_appTop_eq_ideal_ker, ← Scheme.Hom.ker_appTop_eq_ideal_ker]
  have mem {A : CommRingCat.{0}} (K : Ideal Γ(Spec A, ⊤)) (x : A) :
      x ∈ K.map (Scheme.ΓSpecIso A).hom.hom ↔ (Scheme.ΓSpecIso A).inv x ∈ K := by
    let a := Scheme.ΓSpecIso A
    have h : Function.Surjective a.hom.hom := fun y => ⟨a.inv y, by
      exact ConcreteCategory.congr_hom a.inv_hom_id y⟩
    rw [Ideal.mem_map_iff_of_surjective _ h]
    exact ⟨fun ⟨y, hy, eq⟩ => by subst x; exact (show a.inv (a.hom y) = y from ConcreteCategory.congr_hom a.hom_inv_id y).symm ▸ hy,
      fun hy => ⟨a.inv x, hy, ConcreteCategory.congr_hom a.inv_hom_id x⟩⟩
  ext x
  rw [mem, Ideal.mem_comap, mem, RingHom.mem_ker, RingHom.mem_ker, Scheme.Hom.comp_appTop]
  exact congrArg (fun y => d.appTop y = 0)
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e)).symm x) |>.to_iff
end HodgeAtoms
