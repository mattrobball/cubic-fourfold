module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marking_overlap_ideal
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace HodgeAtoms

universe u

/-- Restrict two Cartesian maps of pointed families to a common neighbourhood
of the marking. The comparison of marking ideals on that neighbourhood is
over the unit, and every power on the second chart pulls back injectively. -/
theorem contact_common_marking_open {E U : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily E n) (R : PointedPrestableFamily U n) (j : Fin n)
    (a b : U ⟶ E) (φ ψ : R.total ⟶ P.total)
    (hφ : IsPullback φ R.toBase P.toBase a) (hψ : IsPullback ψ R.toBase P.toBase b)
    (eφ : R.marking j ≫ φ = a ≫ P.marking j) (eψ : R.marking j ≫ ψ = b ≫ P.marking j)
    (Ω : P.total.Opens) (s : E ⟶ Ω.toScheme) (hs : s ≫ Ω.ι = P.marking j) :
    let J := (P.marking j).ker.comap Ω.ι
    ∃ (W : R.total.Opens) (t : U ⟶ W.toScheme) (p q : W.toScheme ⟶ Ω.toScheme),
      t ≫ W.ι = R.marking j ∧ p ≫ Ω.ι = W.ι ≫ φ ∧ q ≫ Ω.ι = W.ι ≫ ψ ∧
      t ≫ p = a ≫ s ∧ t ≫ q = b ≫ s ∧
      ∃ l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf,
        (∀ k : ℕ, Mono ((pullback q).map (J ^ k).sheafι)) ∧
        l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
          (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom := by
  intro J
  let W := (φ ⁻¹ᵁ Ω) ⊓ (ψ ⁻¹ᵁ Ω)
  have hmark (f : R.total ⟶ P.total) (u : U ⟶ E)
      (e : R.marking j ≫ f = u ≫ P.marking j) (x : U) : f (R.marking j x) ∈ Ω := by
    change f (R.marking j x) ∈ (Ω : Set P.total)
    rw [← Scheme.Opens.range_ι]
    refine ⟨s (u x), ?_⟩
    exact congrArg (fun m : U ⟶ P.total => m x)
      (show (u ≫ s) ≫ Ω.ι = R.marking j ≫ f by rw [Category.assoc, hs, e])
  have ht : Set.range (R.marking j) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ⟨hmark φ a eφ x, hmark ψ b eψ x⟩
  let t := IsOpenImmersion.lift W.ι (R.marking j) ht
  have et : t ≫ W.ι = R.marking j := IsOpenImmersion.lift_fac _ _ _
  have lift (f : R.total ⟶ P.total) (u : U ⟶ E) (h : IsPullback f R.toBase P.toBase u)
      (e : R.marking j ≫ f = u ≫ P.marking j) (hw : W ≤ f ⁻¹ᵁ Ω) :
      ∃ p : W.toScheme ⟶ Ω.toScheme, p ≫ Ω.ι = W.ι ≫ f ∧ t ≫ p = u ≫ s ∧
        J.comap p = (R.marking j).ker.comap W.ι := by
    have hp : Set.range (W.ι ≫ f) ⊆ Set.range Ω.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hw x.property
    let p := IsOpenImmersion.lift Ω.ι (W.ι ≫ f) hp
    have ep : p ≫ Ω.ι = W.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
    refine ⟨p, ep, ?_, ?_⟩
    · rw [← cancel_mono Ω.ι, Category.assoc, ep, ← Category.assoc, et, e, Category.assoc, hs]
    · have hk := h.ker_eq_comap_of_comp_eq_id (P.marking_comp_toBase j)
        (R.marking_comp_toBase j) e
      unfold J
      rw [hk, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ep]
  obtain ⟨p, ep, ap, kp⟩ := lift φ a hφ eφ inf_le_left
  obtain ⟨q, eq, bq, kq⟩ := lift ψ b hψ eψ inf_le_right
  refine ⟨W, t, p, q, et, ep, eq, ap, bq, contact_marking_overlap_ideal J
    ((P.isRelativeEffectiveCartier_ker_marking j).isEffectiveCartier.comap Ω.ι)
    p q (kp.trans kq.symm) ?_⟩
  rw [kq]
  exact (R.isRelativeEffectiveCartier_ker_marking j).isEffectiveCartier.comap W.ι

end HodgeAtoms
