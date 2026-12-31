module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.family
import HodgeAtoms.Nodes.«def».scheme_grr.push_identity

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry (projectiveSpaceOver derivedPushforwardModules RelativeDimension)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Riemann--Roch for a family, with the operators written over another expression `s` of the
structure morphism of the total space. -/
@[blueprint "scheme_grr.family_structure"]
theorem family_structure (C : ChowSituation.{u}) {X T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] [CompactSpace T] (q : X ⟶ T) [Flat q] [IsProper q] (r d : ℕ)
    (hd : RelativeDimension q d) [IsFiniteLocallyFree.{u, u, u} (twistOver (r + d) T 1)]
    (i : X ⟶ projectiveSpaceOver (r + d) T) [IsClosedImmersion i]
    (hi : i ≫ (projectiveSpaceOver (r + d) T ↘ T) = q)
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (N L G : X.Modules) [IsFiniteLocallyFree.{u, u, u} N] [IsFiniteLocallyFree.{u, u, u} L]
    [IsFiniteLocallyFree.{u, u, u} G] (eN : N ≅ dualSheaf (conormalModule i))
    (eL : L ≅ (Scheme.Modules.pullback i).obj (twistOver (r + d) T 1))
    (hG : HasDefinedChernClasses ((derivedPushforwardModules q).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj G))) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) (s : X ⟶ C.S)
    [LocallyOfFiniteType s] (hs : q ≫ sT = s) :
    rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hG p) β =
      rationalProperChowPushforward C s sT (f := q) hs
        (∑ a ∈ Finset.HasAntidiagonal.antidiagonal (p + d),
          rationalChowCap C (gysinSystemOfInvertible C) s a.1
            (chernCharacterOfFiniteLocallyFree C s G a.1)
            ((∑ b ∈ Finset.HasAntidiagonal.antidiagonal a.2,
              totalCap C s b.1 (chernEval C s N
                ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r b.1)) *
              totalCap C s b.2 (chernEval C s L
                ((bernoulli'PowerSeries ℚ ^ (r + d + 1)).multiplicativeSequence 1 b.2)))
              (rationalProperChowPushforward C (q ≫ sT) s (f := 𝟙 _)
                (by rw [Category.id_comp, hs]) (flatPull C sT q d hd β)))) := by
  subst hs
  rw [rationalProperChowPushforward_id, LinearMap.id_apply]
  refine (family C sT q r d hd i hi hreg N L G eN eL hG p β).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [LinearMap.sum_apply, map_sum]
  rfl

end HodgeAtoms.SchemeGRR
