module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.Localization.Module
import StacksFrontier.AlgebraicGeometry.ProjCoherentDegreeOne.DegreeSections

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- Let `A` be a graded ring with noetherian degree-zero part, generated over it by finitely
many elements of degree one. For all large `q`, every global section of `𝒪(q)` on `Proj A` is
the section of an element of degree `q`. -/
theorem exists_forall_surjective_toTwistingSheaf {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] [IsNoetherianRing (𝒜 0)]
    {k : ℕ} (x : Fin k → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      Function.Surjective (Proj.toTwistingSheaf 𝒜 (n := (q : ℤ)) (j := q) rfl ⊤) := by
  let y : Fin (k + 1 + 1) → A := Fin.cons 0 (Fin.cons 0 x)
  have hy : ∀ i, y i ∈ 𝒜 1 := by
    intro i
    refine Fin.cases (zero_mem _) (fun i => ?_) i
    exact Fin.cases (zero_mem _) (fun i => hx i) i
  have hygen : Algebra.adjoin (𝒜 0) (Set.range y) = ⊤ := by
    refine top_unique (hgen ▸ Algebra.adjoin_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ.succ, rfl⟩
  obtain ⟨q₀, hq₀⟩ :=
    Stacks.ProjCoherentDegreeOne.exists_forall_surjective_degreeSection 𝒜 y hy hygen
  refine ⟨q₀, fun q hq t => ?_⟩
  let e (z : ProjectiveSpectrum 𝒜) :=
    LocalizedModule.equivLocalization z.asHomogeneousIdeal.toIdeal.primeCompl
  have hshift (a : A) (i j : ℕ) (h : (j : ℤ) = (i : ℤ) + (q : ℤ)) :
      a ∈ Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading 𝒜 (q : ℤ)
          (i : ℤ) ↔ a ∈ 𝒜 j := by
    rw [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_apply, ← h,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading_natCast,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_homogeneousSubmodule]
  let M : (Proj 𝒜).Modules :=
    Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 (q : ℤ)
  let s : Γ(M, ⊤) := ⟨fun z => (e z.val).symm (t.val z), by
    intro z
    obtain ⟨W, hz, j, i, m, hm, r, s, h, hw⟩ := t.property z
    refine ⟨W, hz, j, i, r.val, s.val, (hshift r.val i m hm).mpr r.property,
      s.property, h, fun y => ?_⟩
    exact (congrArg (e y.val).symm (hw y)).trans
      (LocalizedModule.equivLocalization_symm_mk _ _ _)⟩
  obtain ⟨a, ha⟩ := hq₀ q hq s
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext z
  have hz : (e z.val) (LocalizedModule.mk a.val (1 : z.val.asHomogeneousIdeal.toIdeal.primeCompl))
      = t.val z :=
    (congrArg (e z.val) (congrFun (congrArg Subtype.val ha) z)).trans
      ((e z.val).apply_symm_apply _)
  rw [← hz]
  exact (LocalizedModule.equivLocalization_mk _ _ _).symm

end HodgeAtoms
