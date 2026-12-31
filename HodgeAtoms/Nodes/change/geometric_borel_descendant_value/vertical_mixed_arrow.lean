module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.twist_low
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_twist
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A marked quotient arrow compatible with the chosen torsor map lifts
uniquely to the mixed stable-map stack over the given base point. -/
theorem mixedStableMapArrowLift
    (Y : SmoothProjectiveComplexVariety) (H₀ : Grp (Over S)) [ModObj H₀.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver H₀) {r₀ : ℕ} (ρ₀ : GT(r₀) ⟶ H₀)
    (hr₀ : r₀ = 1 ∨ r₀ = 2) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r₀ v d) :
    let M := stableMapEquivariantChowStack Y H₀ hT n β ρ₀
    let q := stackActionQuotientForget GT(r₀) M.stack M.action
    let H := quotientSlice (GT(r₀)).X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation GT(r₀) M.stack M.action
    let c := map (a.toQuotient q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let χ := Functor.isoWhiskerLeft c (actionQuotientUnderlyingTestMarking GT(r₀) M.stack M.action).val
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (ψ : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ψ.app x)) →
      ∀ (V : Scheme.{0}) (x y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩)
        (m : W.obj ⟨V,x⟩ ⟶ W.obj ⟨V,y⟩) (g : x.snd ⟶ y.snd),
        m.base.base.left ≫ χ.hom.app ⟨V,y⟩ = χ.hom.app ⟨V,x⟩ →
        m.base ≫ ψ.app ⟨V,y⟩ = ψ.app ⟨V,x⟩ →
        ∃! k : x ⟶ y, k.snd = g ∧
          W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) = m := by
  intro M q H P
  rw [EdidinGrahamStablePair.toQuotient_def]
  intro c W t χ hM
  refine mixedTorsorArrowLiftOfTwist a M.stack M.action ?_
  intro L hq hb
  exact mixedProjectionTwist_lowRank Y H₀ hT ρ₀ hr₀ n β a L hq hb

end HodgeAtoms
