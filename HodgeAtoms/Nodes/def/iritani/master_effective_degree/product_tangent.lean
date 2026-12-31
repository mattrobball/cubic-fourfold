module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.centre
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import HodgeAtoms.Nodes.over_tensor_is_pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P1" => ProjectiveSpace (Fin 2) S

variable (X : SmoothProjectiveComplexVariety) (n : ℕ)
  [SmoothOfRelativeDimension n X.over.hom]

/-- The tangent determinant of a product with the projective line is the tensor
product of the pulled-back tangent determinants. -/
theorem masterProduct_tangentDeterminant_iso :
    letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
    letI : (X.over ⊗ Pline).left.Over (Spec (.of ℂ)) := ⟨(X.over ⊗ Pline).hom⟩
    letI : (ProjectiveSpace (Fin 2) S).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    letI : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension n X.over.hom)
    letI : SmoothOfRelativeDimension (n + 1)
        ((X.over ⊗ Pline).left ↘ Spec (.of ℂ)) :=
      masterProduct_smoothOfRelativeDimension X n
    letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    Nonempty (tangentDeterminant (R := ℂ) (X := (X.over ⊗ Pline).left) (n + 1) ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (fst X.over Pline).left).obj
            (tangentDeterminant (R := ℂ) (X := X.scheme) n))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (snd X.over Pline).left).obj
            (tangentDeterminant (R := ℂ) (X := P1) 1))) := by
  classical
  letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  letI : (X.over ⊗ Pline).left.Over (Spec (.of ℂ)) := ⟨(X.over ⊗ Pline).hom⟩
  letI : (ProjectiveSpace (Fin 2) S).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  letI : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension n X.over.hom)
  haveI : SmoothOfRelativeDimension (n + 1) (X.over ⊗ Pline).hom :=
    masterProduct_smoothOfRelativeDimension X n
  letI : SmoothOfRelativeDimension (n + 1)
      ((X.over ⊗ Pline).left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (n + 1) (X.over ⊗ Pline).hom)
  letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : X.over.left.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  haveI : SmoothOfRelativeDimension n (X.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension n X.over.hom)
  haveI : SmoothOfRelativeDimension 1 ((Pline).left ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : (fst X.over Pline).left.IsOver (Spec (.of ℂ)) := ⟨Over.w (fst X.over Pline)⟩
  haveI : (snd X.over Pline).left.IsOver (Spec (.of ℂ)) := ⟨Over.w (snd X.over Pline)⟩
  exact tangentDeterminant_pullback_square ℂ (fst X.over Pline).left (snd X.over Pline).left
    (isPullback_overTensor X.over Pline) n 1

end HodgeAtoms
