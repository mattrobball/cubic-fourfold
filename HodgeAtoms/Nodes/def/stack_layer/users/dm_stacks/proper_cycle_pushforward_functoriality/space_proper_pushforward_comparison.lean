module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_assembly
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_coarse_data

/-!
# Comparison of project proper cycle pushforward with the StacksFrontier space model

The project pushforward `cyclePushforward` acts on rational cycles of Deligne-Mumford
stacks over a field; the StacksFrontier operation `properPushforwardInDimension` acts on
integral cycles of good algebraic spaces over a base in a `BaseSpaceDimensionSituation`.
This lemma states the comparison of the two models: for separated finite-type
Deligne-Mumford stacks `X, Y, Z` over `Spec K` and proper morphisms `p : X ⟶ Y`,
`q : Y ⟶ Z` over `K`, there is a dimension situation over a base with good algebraic
spaces `X', Y', Z'`, proper morphisms `f, g` between them over the base, and
`ℚ`-linear equivalences from the project rational cycle groups to the rationalizations
`ℚ ⊗[ℤ] Z_k` of the library cycle groups, intertwining the project pushforwards along
`p`, `q`, `p ≫ q` and along the identity with the rationalized library pushforwards
along `f`, `g`, `f ≫ g` and `𝟙`. The library pushforward along the identity is the
identity.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Comparison of the project proper pushforward of rational cycles with
`AlgebraicGeometry.Space.properPushforwardInDimension` (Stacks 0EP2): see the file
docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_comparison"]
theorem spaceProperPushforwardComparison {K : Type u} [Field K]
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (k : ℤ) :
    ∃ (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
      (X' Y' Z' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u)
      (sX' : X' ⟶ D.space) (sY' : Y' ⟶ D.space) (sZ' : Z' ⟶ D.space)
      (hX' : D.IsGood sX') (hY' : D.IsGood sY') (hZ' : D.IsGood sZ')
      (f : X' ⟶ Y') (g : Y' ⟶ Z')
      (hfB : f ≫ sY' = sX') (hgB : g ≫ sZ' = sY')
      (hfgB : (f ≫ g) ≫ sZ' = sX') (hidB : (𝟙 X') ≫ sX' = sX')
      (hf : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem f)
      (hg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem g)
      (hfg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (f ≫ g))
      (hid : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (𝟙 X'))
      (eX : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k)
      (eY : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k)
      (eZ : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φf : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k)
      (φg : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φfg : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φid : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k),
      (∀ β, φf β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sY' hX' hY'
        f hfB hf k β) ∧
      (∀ β, φg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sY' sZ' hY' hZ'
        g hgB hg k β) ∧
      (∀ β, φfg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sZ' hX' hZ'
        (f ≫ g) hfgB hfg k β) ∧
      (∀ β, φid β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sX' hX' hX'
        (𝟙 X') hidB hid k β) ∧
      (∀ β, Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sX' hX' hX'
        (𝟙 X') hidB hid k β = β) ∧
      (∀ α, eY (cyclePushforward hX hY p hp k α) =
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φf (eX α)) ∧
      (∀ α, eZ (cyclePushforward hY hZ q hq k α) =
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φg (eY α)) ∧
      (∀ (hpq : IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q)) (α),
        eZ (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k α) =
          TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φfg (eX α)) ∧
      (∀ (hidP : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X))) (α),
        eX (cyclePushforward hX hX (𝟙 (StackOver.toOver X)) hidP k α) =
          TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φid (eX α)) := by
  obtain ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB, hf, hg, hfg,
    hid, ιX, ιY, ιZ, mX, hmX, mY, hmY, mZ, hmZ, hfinX, hfinY, hfinZ, hqcX, hcompatp, hcompatq,
    hcompatfg⟩ :=
    spaceProperPushforwardCoarseData hX hY hZ p q hp hq k
  -- Pass the positive rational weights and the weighted compatibilities from the
  -- coarse-data step straight through to the weighted assembly.
  obtain ⟨eX, eY, eZ, φf, φg, φfg, φid, hφf, hφg, hφfg, hφid, hidPush, hpInt, hqInt, hpqInt,
    hidInt, -, -, -⟩ :=
    spaceProperPushforwardAssembly hX hY hZ p q hp hq k D X' Y' Z' sX' sY' sZ' hX' hY' hZ' f g
      hfB hgB hfgB hidB hf hg hfg hid ιX ιY ιZ (hfinX k) (hfinY k) (hfinZ k) hqcX
      mX hmX mY hmY mZ hmZ hcompatp hcompatq hcompatfg
  exact ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB, hf, hg, hfg,
    hid, eX, eY, eZ, φf, φg, φfg, φid, hφf, hφg, hφfg, hφid, hidPush, hpInt, hqInt, hpqInt,
    hidInt⟩

end HodgeAtoms.Stack
