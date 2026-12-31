module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# The canonical sheaf is invertible
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For a scheme `Y` smooth of relative dimension `d` over `Spec R`, the
canonical sheaf `ω_Y = Λ^d Ω¹_{Y/R}` is invertible. (Named
`canonicalSheaf_isInvertibleGeneral` to avoid colliding with the
`d = 2` special case `HodgeAtoms.canonicalSheaf_isInvertible` in
`canonical_sheaf_invertible_over_field`.) -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4_canonical_invertible"]
theorem canonicalSheaf_isInvertibleGeneral {R : Type u} [CommRing R]
    (Y : Over (Spec (CommRingCat.of R))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] :
    TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf) (canonicalSheaf Y d) := by
  classical
  have hOver : Y.left ↘ Spec (CommRingCat.of R) = Y.hom := rfl
  haveI : SmoothOfRelativeDimension d (Y.left ↘ Spec (CommRingCat.of R)) :=
    hOver ▸ inferInstanceAs (SmoothOfRelativeDimension d Y.hom)
  haveI : Smooth (Y.left ↘ Spec (CommRingCat.of R)) :=
    SmoothOfRelativeDimension.smooth d (Y.left ↘ Spec (CommRingCat.of R))
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y.left :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R Y.left
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y.left :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Y.left d).obj E
  have hRankE : ∀ x : Y.left, E.rank x = d := by
    intro x
    have h2 : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R Y.left).rank x = d :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x
    change (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R Y.left).rank x = d at h2 ⊢
    exact h2
  have hRankF : ∀ x : Y.left, F.rank x = 1 := by
    intro x
    have h1 : F.rank x = (E.rank x).choose d :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_apply d E x
    rw [h1, hRankE x, Nat.choose_self]
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left F.obj := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one F]
    exact hRankF
  have hObj : F.obj = canonicalSheaf Y d := by
    have h2 : E.obj = Y.left.relativeDifferentials R := by
      simp [E, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    have h1 : F.obj = (SheafOfModules.exteriorPower Y.left.sheaf d).obj E.obj :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_obj_obj d E
    simp only [canonicalSheaf, h2, h1]
    rfl
  rwa [hObj] at hInv

end HodgeAtoms
