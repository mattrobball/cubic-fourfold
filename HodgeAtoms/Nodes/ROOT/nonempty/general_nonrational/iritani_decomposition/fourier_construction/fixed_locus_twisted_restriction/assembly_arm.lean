module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_arm
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open TauCeti.AlgebraicGeometry.Spaces
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)



local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)

/-- The cone and weighted bundles of a marked arm, on its own fixed
stack and with a chosen trivial quotient projection. -/
structure BigJAssembly.Arm (F : FppfSliceStack S₀)
    (hF : IsSeparatedDMFiniteType (OnBase F)) (m : ℕ) where
  hA : SmoothAlgebraicStackOfDimension pt₀ 0
  O : RelativePerfectObstructionTheory out(F).left hF.1 hA.1
  r₁ : ℕ
  r₀ : ℕ
  H : BehrendFantechiConeWitness (E := O) hF hA out(F) r₁ r₀
  d : (stackActionQuotientSlicePresentation T' F
    ((trivialCoherentAction (yonedaGrp.obj T') F.val).restrictGroup
      (yonedaGrp.map (𝟙 T')))).1 ⟶ F.val
  hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
    (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d
  B : ℤ → Idx → StackFiniteLocallyFreeModule (OnBase F).X
  rank : ℤ → Idx → ℕ
  support : List Idx
  s : Idx ↪ Idx
  line : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase F).X
  weight : Fin (m+1) → Wt
  last : weight (Fin.last m) ≠ 0
  one : ∀ j x t, ((line j).pullback x).rank t = 1
end HodgeAtoms
