module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The defining data of a mixed obstruction arrow: a natural family over the stage and the
stable-map square it gives. -/
theorem isMixedStableMapObstructionArrow_iff (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) :
    IsMixedStableMapObstructionArrow X T hT ρ n β a Y cover hM base smooth f E ↔
      let M := stableMapEquivariantChowStack X T hT n β ρ
      let q := stackActionQuotientForget GTor(r) M.stack M.action
      let B := a.pair.quotient.left
      let bm := (StackOver.twoFibreProductSnd q a.classifying).left
      ∃ (_ : Smooth Y.hom)
        (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅ bm))
        (_ : IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ)
        (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
        (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
          forgetfulMorphism Y.hom n)
        (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
        (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
        (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
        (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
        IsStableMapSquareObstructionArrow Y n ((n : ℤ) - 3 + s)
          (StackOver.mk (a.mixed q).X bm) Φ p₀ mp hBG hBS hCG hCS hM.1 smooth.1 f.left E :=
  Iff.rfl

end HodgeAtoms
