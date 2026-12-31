module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.projective_line_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P1" => ProjectiveSpace (Fin 2) S

/-- If an invertible sheaf on a source is the product of the pullbacks of two invertible sheaves
along proper maps, and the degree of the second is twice that of a third sheaf, then the degrees add
up after pushing forward. -/
theorem two_mul_degree_of_tensor_iso {A B W : Scheme}
    {a : A ⟶ Spec (CommRingCat.of ℂ)} {b : B ⟶ Spec (CommRingCat.of ℂ)}
    {w : W ⟶ Spec (CommRingCat.of ℂ)} [IsProper a] [IsProper b] [IsProper w]
    (p : W ⟶ A) [IsProper p] (hp : p ≫ a = w) (q : W ⟶ B) [IsProper q] (hq : q ≫ b = w)
    {K : InvertibleSheaf W} {KA : InvertibleSheaf A} {KB L : InvertibleSheaf B}
    (e : Nonempty (K ≅ InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback p).obj KA) ((InvertibleSheaf.pullback q).obj KB)))
    (hKB : ∀ c, degreeOnNumericalQuotient b KB c = 2 * degreeOnNumericalQuotient b L c)
    (β : oneCycleGroup W ⧸ (⨅ M : InvertibleSheaf W, (oneCyclePairing w M).ker)) :
    2 * degreeOnNumericalQuotient w K β =
      2 * degreeOnNumericalQuotient a KA (properNumericalCurvePushforward p hp β) +
        4 * degreeOnNumericalQuotient w ((InvertibleSheaf.pullback q).obj L) β := by
  rw [(numericalDegreeTensorAdditive w).2.1 _ _ e β, (numericalDegreeTensorAdditive w).1,
    quotientProjectionFormula p hp KA β, quotientProjectionFormula q hq KB β, hKB,
    ← quotientProjectionFormula q hq L β]
  ring

variable (X : SmoothProjectiveComplexVariety) (n : ℕ)
  [SmoothOfRelativeDimension n X.over.hom]

/-- The tangent degree of a product curve class: twice the tangent determinant
degree on the product is twice the tangent degree on `X` of the first projection
plus four times the hyperplane degree of the second projection. -/
theorem masterProduct_tangent_degree [IsProper (X.over ⊗ Pline).hom]
    [IsProper (fst X.over Pline).left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1)
    (hL : Nonempty
      (L.obj ≅
        (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from S)
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)))
    (β : oneCycleGroup (X.over ⊗ Pline).left ⧸
      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf (X.over ⊗ Pline).left,
        (oneCyclePairing (X.over ⊗ Pline).hom M).ker)) :
    letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
    letI : (X.over ⊗ Pline).left.Over (Spec (.of ℂ)) := ⟨(X.over ⊗ Pline).hom⟩
    letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    letI : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension n X.over.hom)
    letI : SmoothOfRelativeDimension (n + 1)
        ((X.over ⊗ Pline).left ↘ Spec (.of ℂ)) :=
      masterProduct_smoothOfRelativeDimension X n
    letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    2 * degreeOnNumericalQuotient (X.over ⊗ Pline).hom
        (tangentDeterminant (R := ℂ) (X := (X.over ⊗ Pline).left) (n + 1)) β =
      2 * degreeOnNumericalQuotient X.over.hom
          (tangentDeterminant (R := ℂ) (X := X.scheme) n)
          (properNumericalCurvePushforward (fst X.over Pline).left
            (Over.w (fst X.over Pline)) β) +
        4 * degreeOnNumericalQuotient (X.over ⊗ Pline).hom
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (snd X.over Pline).left).obj L) β := by
  letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  letI : (X.over ⊗ Pline).left.Over (Spec (.of ℂ)) := ⟨(X.over ⊗ Pline).hom⟩
  letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  letI : SmoothOfRelativeDimension n (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension n X.over.hom)
  haveI : SmoothOfRelativeDimension (n + 1) (X.over ⊗ Pline).hom :=
    masterProduct_smoothOfRelativeDimension X n
  letI : SmoothOfRelativeDimension (n + 1)
      ((X.over ⊗ Pline).left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (n + 1) (X.over ⊗ Pline).hom)
  letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : IsProjective (Pline).hom := ⟨⟨{
    ambientDimension := 1
    immersion := 𝟙 (Pline).left
    immersion_toBase := Category.id_comp _ }⟩⟩
  haveI : IsProper (Pline).hom := IsProjective.isProper
  haveI : IsProper (ProjectiveSpace.toBase (Fin 2) S) :=
    inferInstanceAs (IsProper (Pline).hom)
  haveI : IsProper (snd X.over Pline).left := by
    haveI : IsProper ((snd X.over Pline).left ≫ (Pline).hom) :=
      (Over.w (snd X.over Pline)).symm ▸ ‹IsProper (X.over ⊗ Pline).hom›
    exact IsProper.of_comp _ (Pline).hom
  exact two_mul_degree_of_tensor_iso (fst X.over Pline).left (Over.w (fst X.over Pline))
    (snd X.over Pline).left (Over.w (snd X.over Pline)) (masterProduct_tangentDeterminant_iso X n)
    (masterProjectiveLine_tangentDeterminant_degree L hL) β

end HodgeAtoms
