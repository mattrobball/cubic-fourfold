module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Hironaka.Scheme.IdealSheaf.StalkIdeal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonObj

namespace HodgeAtoms

/-- The basic open of the ratio function `t ^ d / s ^ e` on `D_T(s)` is the intersection
`D_T(s) ⊓ D_T(t)`. -/
theorem chartRatioSection_basicOpen {X : Scheme} (E : X.Modules) [E.IsQuasicoherent]
    (T : X.affineOpens) {d e : ℕ} (hd : 0 < d) (_he : 0 < e)
    (s t : SymmetricAlgebra Γ(X, T) Γ(E, T))
    (hs : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d)
    (ht : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e) :
    E.projectiveBundle.basicOpen (chartRatioSection E T hd s t hs ht) =
      chartBasicOpen E T s ⊓ chartBasicOpen E T t := by
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  have htd : t ^ d ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (e • d) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded d ht
  ext pt
  constructor
  · intro hpt
    have hD : pt ∈ chartBasicOpen E T s := Scheme.basicOpen_le _ _ hpt
    obtain ⟨q, hq, hsnot⟩ := (mem_chartBasicOpen_iff E T s pt).mp hD
    subst hq
    have hqmem : q ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s :=
      (Proj.mem_basicOpen _ s q).mpr hsnot
    have hunP : IsUnit (E.projectiveBundle.presheaf.germ (chartBasicOpen E T s)
        ((projectiveBundleGluingData E).cover.f T q) hD
        (chartRatioSection E T hd s t hs ht)) :=
      (Scheme.mem_basicOpen _ _ _ hD).mp hpt
    have hunC : IsUnit ((affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
            (t ^ d) htd))) := by
      have hg := Scheme.Hom.germ_appLE_apply ((projectiveBundleGluingData E).cover.f T)
        (chartBasicOpen E T s) (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩) hqmem hD (chartRatioSection E T hd s t hs ht)
      have h2 : ((projectiveBundleGluingData E).cover.f T).stalkMap q
            (E.projectiveBundle.presheaf.germ (chartBasicOpen E T s)
              ((projectiveBundleGluingData E).cover.f T q) hD
              (chartRatioSection E T hd s t hs ht)) =
          (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem
            (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
                (t ^ d) htd)) :=
        hg.symm.trans (congrArg
          (ConcreteCategory.hom ((affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem))
          (appLE_chartRatioSection E T hd s t hs ht))
      exact h2 ▸ hunP.map _
    have hnot : s * t ^ d ∉ q.asHomogeneousIdeal.toIdeal := by
      have hmem : q ∈ (affineProjectiveBundle Γ(X, T) Γ(E, T)).basicOpen
          (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
              (t ^ d) htd)) :=
        (Scheme.mem_basicOpen _ _ _ hqmem).mpr hunC
      rw [Proj.basicOpen_awayToSection_mk] at hmem
      exact (Proj.mem_basicOpen _ (s * t ^ d) q).mp hmem
    have htnot : t ∉ q.asHomogeneousIdeal.toIdeal := by
      intro htmem
      have hpowmem : ∀ m : ℕ, t ^ (m + 1) ∈ q.asHomogeneousIdeal.toIdeal := by
        intro m
        induction m with
        | zero => simpa using htmem
        | succ m ih =>
          rw [pow_succ']
          exact Ideal.mul_mem_left _ _ ih
      have hmem := hpowmem (d - 1)
      rw [Nat.sub_add_cancel hd] at hmem
      exact hnot (Ideal.mul_mem_left _ _ hmem)
    exact ⟨hD, (mem_chartBasicOpen_iff E T t _).mpr ⟨q, rfl, htnot⟩⟩
  · intro hpt
    obtain ⟨hpts, hptt⟩ := hpt
    obtain ⟨q, hq, hsnot⟩ := (mem_chartBasicOpen_iff E T s pt).mp hpts
    have hqmem : q ∈ Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s :=
      (Proj.mem_basicOpen _ s q).mpr hsnot
    have hD : (projectiveBundleGluingData E).cover.f T q ∈ chartBasicOpen E T s :=
      (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, hsnot⟩
    rw [← hq] at hptt
    obtain ⟨q2, hq2, htnot⟩ := (mem_chartBasicOpen_iff E T t _).mp hptt
    have hqq : q2 = q := by
      have hinj := ((projectiveBundleGluingData E).cover.f T).isOpenEmbedding.injective
      exact hinj hq2
    rw [hqq] at htnot
    have hnot : s * t ^ d ∉ q.asHomogeneousIdeal.toIdeal := by
      intro hmem
      rcases q.isPrime.mem_or_mem hmem with h | h
      · exact hsnot h
      · exact htnot (q.isPrime.mem_of_pow_mem d h)
    have hmem : q ∈ (affineProjectiveBundle Γ(X, T) Γ(E, T)).basicOpen
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
            (t ^ d) htd)) := by
      rw [Proj.basicOpen_awayToSection_mk]
      exact (Proj.mem_basicOpen _ (s * t ^ d) q).mpr hnot
    have hunC : IsUnit ((affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
            (t ^ d) htd))) :=
      (Scheme.mem_basicOpen _ _ _ hqmem).mp hmem
    have hstalk : IsIso (((projectiveBundleGluingData E).cover.f T).stalkMap q) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp ((projectiveBundleGluingData E).cover.map_prop T)).2 q
    have hgerm : (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem
          (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
              (t ^ d) htd)) =
        ((projectiveBundleGluingData E).cover.f T).stalkMap q
          (E.projectiveBundle.presheaf.germ (chartBasicOpen E T s)
            ((projectiveBundleGluingData E).cover.f T q) hD
            (chartRatioSection E T hd s t hs ht)) := by
      rw [← appLE_chartRatioSection E T hd s t hs ht]
      exact Scheme.Hom.germ_appLE_apply _ _ _ _ hqmem hD _
    have hunP : IsUnit (E.projectiveBundle.presheaf.germ (chartBasicOpen E T s)
        ((projectiveBundleGluingData E).cover.f T q) hD
        (chartRatioSection E T hd s t hs ht)) := by
      have h2 : E.projectiveBundle.presheaf.germ (chartBasicOpen E T s)
            ((projectiveBundleGluingData E).cover.f T q) hD
            (chartRatioSection E T hd s t hs ht) =
          ((asIso (((projectiveBundleGluingData E).cover.f T).stalkMap q)).inv).hom
            ((affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.germ
              (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) q hqmem
              (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
                (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs e
                  (t ^ d) htd))) := by
        rw [hgerm]
        exact (Iso.hom_inv_id_apply _ _).symm
      rw [h2]
      exact hunC.map _
    rw [← hq]
    exact (Scheme.mem_basicOpen _ _ _ hD).mpr hunP

end HodgeAtoms
