module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4_canonical_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4_det_tangent_iso
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Determinant of the tangent sheaf and the dual canonical sheaf
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y` of dimension `d`, with tangent sheaf
`T_Y = Hom(Ω¹, O_Y)`, there is an isomorphism `det T_Y ≅ ω_Y^∨ = Hom(ω_Y, O_Y)`, and the dual
canonical sheaf `ω_Y^∨` is invertible. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4"]
theorem determinant_tangent_iso_dual_canonical (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom] :
    Nonempty (((SheafOfModules.exteriorPower Y.left.sheaf d).obj ((ihom (letI : (Y.left).Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩; (Y.left).relativeDifferentials ℂ)).obj
          (SheafOfModules.unit Y.left.ringCatSheaf))) ≅
      (ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf)) ∧
    TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf)
      ((ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf)) := by
  have hIso := det_tangent_iso_dual_canonical Y d
  have hCanInv : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf)
      (canonicalSheaf Y d) :=
    canonicalSheaf_isInvertibleGeneral Y d
  haveI : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf)
      (canonicalSheaf Y d) := hCanInv
  have hDualInv : TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf)
      ((ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf)) :=
    SheafOfModules.IsInvertible.dual (canonicalSheaf Y d)
  exact ⟨hIso, hDualInv⟩

end HodgeAtoms
