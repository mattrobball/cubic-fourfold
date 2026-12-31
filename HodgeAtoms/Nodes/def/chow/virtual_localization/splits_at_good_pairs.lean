module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_split_obstruction_restriction
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" Z:max => stackActionQuotientForget Tgrp (Z).stack (Z).action
local notation "étale[" N "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj (stackFiniteLocallyFree_toEtale N)

/-- Let `i : Y ⟶ X` and `g : Z ⟶ X` be equivariant maps, with compatible families of obstruction
theories on the mixed spaces of `Z` and `Y`, and let `N₀` and `N₁` be bundles on `[Y/T]`. The
families split if at every good pair the mixed space of `Y` maps to that of `Z` over that of `X`
and the restriction of the theory of `Z` splits as the theory of `Y` and the moving part
`N₁^∨ ⟶ N₀^∨`. -/
@[blueprint "splits_at_good_pairs"]
def SplitsAtGoodPairs {Y Z X : AffineEquivariantDMStack k r}
    (i : Y.action.action ⟶ X.action.action) (g : Z.action.action ⟶ X.action.action)
    (N₀ N₁ : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp Y.stack Y.action).X)
    {x₁ x₀ y₁ y₀ : ℕ} {jZ jY : ℤ}
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces (qMap Z))
      (Z.comparisons jZ) 0 x₁ x₀)
    (B : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces (qMap Y))
      (Y.comparisons jY) 0 y₁ y₀) : Prop :=
  ∀ (a : EdidinGrahamStablePair (K := k) r jZ Z.toStackOver.chowDimension)
      (hb : Y.toStackOver.chowDimension - jY < (a.codim : ℤ)),
      let b : EdidinGrahamStablePair (K := k) r jY Y.toStackOver.chowDimension :=
        ⟨a.codim, hb, a.pair, a.classifying, a.classifies⟩
      let gₐ := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying
        X.stack X.action g
      let iₐ := stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying
        X.stack X.action i
      ∃ (hBase : b.mixed (absoluteEdidinGrahamMixedSpaces (qMap Y)).baseAction =
          a.mixed (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction)
        (w : StackOver.Hom (b.mixed (qMap Y)) (a.mixed (qMap Z)))
        (_ : Nonempty ((w.left ≫ gₐ.left : (b.mixed (qMap Y)).X.toSchPseudofunctor ⟶ _) ≅ iₐ.left))
        (e : (w.left ≫ (A.diagram.stage a).left : (b.mixed (qMap Y)).X.toSchPseudofunctor ⟶
            (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap Z)).baseAction).X.toSchPseudofunctor) ≅
          (B.diagram.stage b).left ≫ (eqToHom (congrArg StackOver.toOver hBase)).left),
        IsSplitObstructionRestriction ((Y.comparisons jY).mixedDM b).1
          ((Z.comparisons jZ).mixedDM a).1 (A.stageBase a).1 (B.stageBase b).1
          w.left (A.diagram.stage a).left (B.diagram.stage b).left
          (eqToHom (congrArg StackOver.toOver hBase)).left e (A.stage a) (B.stage b)
          (étale[stackFiniteLocallyFree_pullback (b.toQuotient (qMap Y)).left
            (stackFiniteLocallyFree_dual N₀)])
          (étale[stackFiniteLocallyFree_dual
            (stackFiniteLocallyFree_pullback (b.toQuotient (qMap Y)).left N₁)])

end HodgeAtoms
