module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_arrow
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff.principal.api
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

/-- On the principal cover at a fixed coordinate the presentation
has unique lifting of arrows compatible with the chosen torsor map. -/
theorem principalStableMapArrowLift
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
    let z := map (a.principalProjection q).left
    let χ := Functor.isoWhiskerLeft c (actionQuotientUnderlyingTestMarking GT(r₀) M.stack M.action).val
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (ψ : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ψ.app x)) →
      ∀ (V : Scheme.{0}) (x y : (a.principalCover q).X.toSchPseudofunctor.obj ⟨op V⟩),
        x.snd.down.as = y.snd.down.as →
        ∀ (m : (z ⋙ W).obj ⟨V,x⟩ ⟶ (z ⋙ W).obj ⟨V,y⟩),
        m.base.base.left ≫ χ.hom.app (z.obj ⟨V,y⟩) = χ.hom.app (z.obj ⟨V,x⟩) →
        m.base ≫ ψ.app (z.obj ⟨V,y⟩) = ψ.app (z.obj ⟨V,x⟩) →
        ∃! k : x ⟶ y, (z ⋙ W).map ((Pseudofunctor.CoGrothendieck.ι _ V).map k) = m := by
  intro M q H P c W t z χ hM ψ hψ V x y hu m hm hr
  obtain ⟨g,e,he⟩ := principalCoverHomEquiv a q V x y hu
  obtain ⟨k,⟨_,hk⟩,hu'⟩ := mixedStableMapArrowLift Y H₀ n β hT ρ₀ hr₀ a hM ψ hψ V x.fst y.fst m g hm hr
  have h (f : x ⟶ y) :
      (z ⋙ W).map ((Pseudofunctor.CoGrothendieck.ι _ V).map f) =
      W.map ((Pseudofunctor.CoGrothendieck.ι _ V).map (e f)) := congrArg W.map (he f)
  refine ⟨e.symm k,?_,?_⟩
  · refine (h (e.symm k)).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hk
  intro f hf
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact hu' (e f) ⟨Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _, (h f).symm.trans hf⟩

end HodgeAtoms
