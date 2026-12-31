module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)


/-- Changing the stability index of an approximation leaves the mixed
stable-map naturality predicate unchanged. -/
theorem bigJFixed_natural_reindex (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S0)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {j d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r j d)
    (v : ℤ) (hb : d - v < (a.codim : ℤ)) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let q := stackActionQuotientForget (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))) X.stack X.action
    let b : EdidinGrahamStablePair (K := ℂ) r v d :=
      ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
    ∀ (Z : Over a.pair.quotient.left)
      (cov : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
      (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
      IsNaturalMixedStableMap Y T hT ρ n β b Z cov Φ →
      IsNaturalMixedStableMap Y T hT ρ n β a Z cov Φ := by
  exact fun _ _ _ h => h

end HodgeAtoms
