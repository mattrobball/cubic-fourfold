module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- For a short exact sequence `0 → E' → E → E'' → 0` of finite locally free sheaves
of ranks 1, 5 and 4, the determinant identity is
`E' ⊗ ∧⁴ E'' ≅ ∧⁵ E`. -/
theorem sesExteriorDeterminant
    {X : Scheme}
    (E' E E'' : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X)
    (f : E'.obj ⟶ E.obj) (g : E.obj ⟶ E''.obj)
    (hfg : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g hfg).ShortExact)
    (hr' : ∀ x, E'.rank x = 1)
    (hr : ∀ x, E.rank x = 5)
    (hr'' : ∀ x, E''.rank x = 4) :
    Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf E'.obj
      ((SheafOfModules.exteriorPower X.sheaf 4).obj E''.obj) ≅
      (SheafOfModules.exteriorPower X.sheaf 5).obj E.obj) := by
  let E₁ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X 1 :=
    ⟨E', (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E' 1).2 hr'⟩
  let E₄ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X 4 :=
    ⟨E'', (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E'' 4).2 hr''⟩
  let e1 : ((SheafOfModules.exteriorPower X.sheaf 1).obj E'.obj ≅ E'.obj) :=
    (SheafOfModules.exteriorPowerOneIso X.sheaf).app E'.obj
  let eCongr := TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
    (N := (SheafOfModules.exteriorPower X.sheaf 4).obj E''.obj) e1.symm
  let iso1 := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso
    (E := E₁) (G := E₄) hseq
  let bridge := (TauCeti.SheafOfModules.tensorProductIso X.sheaf
    ((SheafOfModules.exteriorPower X.sheaf 1).obj E'.obj)
    ((SheafOfModules.exteriorPower X.sheaf 4).obj E''.obj)) ≪≫
    ((_root_.SheafOfModules.tensorUnderlyingIso
      ((SheafOfModules.exteriorPower X.sheaf 1).obj E'.obj)
      ((SheafOfModules.exteriorPower X.sheaf 4).obj E''.obj)).symm)
  let iso := eCongr ≪≫ bridge ≪≫ iso1
  exact ⟨iso⟩

end HodgeAtoms
