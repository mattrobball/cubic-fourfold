module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalLine
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.Order.SuccPred.Fin
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat

/-!
# The projective bundle of lines and its hyperplane line bundle

For a finite locally free module sheaf `E` of positive constant rank on `Z`, the projective
bundle of lines `P(E) = Proj_Z(Sym(Eᵛ))` with its structure morphism `π : P(E) → Z` is
Hironaka's `F.projectiveBundle` / `F.projectiveBundleπ` for `F = Eᵛ`, and the relative
hyperplane line bundle `O(1) = O(-1)^∨` is `InvertibleSheaf.dual` of the tautological line
subbundle `O(-1)` of `tautologicalLineSubbundle`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The projective bundle of lines in `E` with its hyperplane line bundle: the structure
morphism `π : P(E) → Z` of Hironaka's projective bundle `P(E) = (Eᵛ).projectiveBundle`, paired
with the relative hyperplane line bundle `O(1) = O(-1)^∨`, the dual of the tautological line
subbundle `O(-1)` given by `tautologicalLineSubbundle`. -/
@[blueprint "def.projective_bundle_hyperplane_line_bundle"]
noncomputable def projectiveBundleOfLines (Z : Scheme.{u})
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree _ E)
    (r : ℕ) (hr : 1 ≤ r)
    (hrank : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅
        SheafOfModules.free (ULift.{u} (Fin r)))) :
    let D := HodgeAtoms.Stack.dualQuasicoherent
      (⟨E, hE⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
    letI F : Scheme.Modules _ := D.obj
    letI : F.IsQuasicoherent := D.property
    (Over Z) ×
      TauCeti.AlgebraicGeometry.InvertibleSheaf F.projectiveBundle := by
  let D := HodgeAtoms.Stack.dualQuasicoherent
    (⟨E, hE⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z)
  letI F : Scheme.Modules _ := D.obj
  letI : F.IsQuasicoherent := D.property
  have _ := hr
  have _ := hrank
  exact ⟨Over.mk F.projectiveBundleπ,
    (HodgeAtoms.Stack.schemeTautologicalLine D).dual⟩

end HodgeAtoms
