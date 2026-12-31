module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.MultiplicativeSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnitySecondCohomology

public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms.BlowupCoefficientRings

/-- Kummer glue: if the second étale cohomology of the sheaf `μ_n` on a scheme `X` is
finite, then `Pic(X) / n Pic(X)` is finite. The Kummer coboundary
`Pic(X) = H¹(X, 𝐆_m) → H²(X, μ_n)` has kernel `n Pic(X)`, so `Pic(X) / n Pic(X)` is
identified with a subgroup of `H²(X, μ_n)`. -/
@[blueprint "picard_quotient_finite_of_finite_etaleH2"]
theorem picard_quotient_finite_of_finite_etaleH2
    {X : Scheme.{u}} {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    [CategoryTheory.HasExt.{u + 1}
      (CategoryTheory.Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (hfin : Finite (CategoryTheory.Sheaf.H.{u + 1}
      (Stacks.Kummer.rootsOfUnitySheaf.{u, u + 1} X n) 2)) :
    Finite (Stacks.Picard.ofScheme X ⧸
      (nsmulAddMonoidHom n : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X).range) := by
  haveI := hfin
  let e := Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard.{u + 1, u + 1, u} X
  let φ : Stacks.Picard.ofScheme X →+
      CategoryTheory.Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, u + 1} X n) 2 :=
    (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1).comp e.symm.toAddMonoidHom
  have hmap : (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1).ker.map
        (e : CategoryTheory.Sheaf.H.{u + 1}
          (Stacks.Kummer.multiplicativeSheaf.{u, u + 1} X) 1 →+
          Stacks.Picard.ofScheme X) =
      (nsmulAddMonoidHom n : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X).range := by
    rw [Stacks.Kummer.ker_kummerδ_one.{u + 1, u + 1, u} X hn0 hX]
    exact Stacks.AddSubgroup.map_range_nsmulAddMonoidHom e n
  have hker : φ.ker =
      (nsmulAddMonoidHom n : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X).range := by
    ext x
    constructor
    · intro hx
      have hx0 : e.symm x ∈
          (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1).ker := by
        rw [AddMonoidHom.mem_ker] at hx ⊢
        exact hx
      have hx2 : x ∈ (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1).ker.map
          (e : CategoryTheory.Sheaf.H.{u + 1}
            (Stacks.Kummer.multiplicativeSheaf.{u, u + 1} X) 1 →+
            Stacks.Picard.ofScheme X) :=
        ⟨e.symm x, hx0, by simp⟩
      rw [hmap] at hx2
      exact hx2
    · intro hx
      rw [← hmap] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hy0 : (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1) y = 0 := hy
      show (Stacks.Kummer.kummerδ.{u + 1, u, u + 1} X hn0 hX 1) (e.symm x) = 0
      rw [← hyx]
      simp [hy0]
  have e2 : (Stacks.Picard.ofScheme X ⧸
        (nsmulAddMonoidHom n : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X).range) ≃+
      φ.range :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivRange φ)
  exact Finite.of_injective (fun q => (e2 q).1)
    (fun a b h => e2.injective (Subtype.ext h))

end HodgeAtoms.BlowupCoefficientRings
