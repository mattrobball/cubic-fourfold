module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projective bundle of a sheaf of positive rank over a field has a point. -/
@[blueprint "finite_locally_free_projective_bundle_nonempty_over_field"]
theorem finiteLocallyFree_projectiveBundle_nonempty_over_field (L : Type u) [Field L]
    (E : FiniteLocallyFreeSheaf (Spec (CommRingCat.of L)))
    (hE : 0 < E.rank (IsLocalRing.closedPoint L)) :
    let D : SheafOfModules (Spec (CommRingCat.of L)).ringCatSheaf := E.obj
    haveI : D.IsLocallyFree := E.property.1
    letI : E.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    Nonempty E.obj.projectiveBundle := by
  classical
  intro D
  have hD : D.IsLocallyFree := E.property.1
  letI : E.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  let X := Spec (CommRingCat.of L)
  let R : Type u := Γ(X, (⊤ : X.Opens))
  let M : Type u := Γ(E.obj, (⊤ : X.Opens))
  have hne : Nontrivial M := by
    by_contra! h
    have : Subsingleton Γ(E.obj, ⊤) := h
    have hz := Scheme.Modules.isZero_of_subsingleton_sections_top E.obj
    exact hE.ne' ((E.isZero_obj_iff_forall_rank_eq_zero).mp hz (IsLocalRing.closedPoint L))
  let e : R ≃+* L := (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv
  have hFld : IsField R := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (α := L) ?_⟩, mul_comm, ?_⟩
    · exact (map_zero e).symm.trans ((congrArg e h).trans (map_one e))
    · intro a ha
      have h : e a ≠ 0 := fun he => ha (e.injective (he.trans (map_zero e).symm))
      refine ⟨e.symm (e a)⁻¹, e.injective ?_⟩
      rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ h, map_one]
  letI : Field R := hFld.toField
  let b := Module.Free.chooseBasis R M
  let φ := SymmetricAlgebra.equivMvPolynomial b
  have : IsDomain (SymmetricAlgebra R M) :=
    φ.toRingEquiv.toMulEquiv.isDomain (MvPolynomial (Module.Free.ChooseBasisIndex R M) R)
  obtain ⟨s, hs⟩ := exists_ne (0 : M)
  let t := SymmetricAlgebra.ι R M s
  have ht : t ≠ 0 := fun ht =>
    hs (SymmetricAlgebra.ι_injective R M (ht.trans (map_zero _).symm))
  let A := SymmetricAlgebra.grading R M
  have ht1 : t ∈ A 1 := by
    change t ∈ LinearMap.range (SymmetricAlgebra.ι R M) ^ 1
    rw [pow_one]
    exact ⟨s, rfl⟩
  let y : ProjectiveSpectrum A :=
    ⟨⊥, Ideal.isPrime_bot, fun h => ht (h (HomogeneousIdeal.mem_irrelevant_of_mem A one_pos ht1))⟩
  let V : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let ι : affineProjectiveBundle R M ⟶ E.obj.projectiveBundle :=
    Limits.colimit.ι (projectiveBundleGluingData E.obj).functor V
  exact ⟨ι y⟩

end HodgeAtoms.Stack
