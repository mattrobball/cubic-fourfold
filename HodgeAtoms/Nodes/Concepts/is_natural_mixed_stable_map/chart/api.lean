module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The natural mixed map has a presentation at each principal coordinate
by a degree beta stable map. -/
theorem naturalMixedStableMap_chart
    (X : SmoothProjectiveComplexVariety) (G : Grp (Over S)) [ModObj G.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hT : IsSplitTorusOver G) {m : ℕ} (σ : GT(m) ⟶ G)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    let M := stableMapEquivariantChowStack X G hT n β σ
    let q := stackActionQuotientForget GT(m) M.stack M.action
    ∀ (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
      IsNaturalMixedStableMap X G hT σ n β a Y cover Φ →
      let U := a.pair.torsorObject.E
      letI := stableMapObjectProperty_isClosed X.structureMap n
      ∀ (V : Scheme.{0}) (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩)
        (u : V ⟶ U.left), y.snd.down.as = u ≫ a.pair.torsorObject.π.left →
        let z := (Φ.app ⟨op V⟩).toFunctor.obj y
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = V := z.property
        ∃ (x : (stableMapObjectProperty X.structureMap n).fullsubcategory.CoGrothendieck)
          (hx : x.base.left = V),
          (degreeStableMapProperty X n β).prop ⟨op x.base⟩ x.fiber.obj ∧
          let ξ := x.fiber.obj.of.obj
          ∃ k : ζ.curve.total ≅ ξ.curve.total,
            k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (h.trans hx.symm) ∧
            (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom (h.trans hx.symm) ≫ ξ.curve.marking l) ∧
            ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
              j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
                ξ.curve.toBase ≫ eqToHom hx ≫ u ∧
              j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
                ξ.map ≫ pullback.fst X.structureMap x.base.hom ∧
              ζ.map ≫ pullback.fst Y.hom z.val.base.hom = k.hom ≫ j ≫ cover.left := by
  intro M q Φ hΦ U V y u hy z ζ h
  let := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  unfold IsNaturalMixedStableMap IsNaturalMixedStableMap.family at hΦ
  obtain ⟨p,_,_,_,_,_,hX,_,K,_,hp⟩ := hΦ
  let r : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V,⟨y,⟨⟨u⟩⟩,schemeStack_iso_mk hy⟩⟩
  let t := (p.app ⟨op V⟩).toFunctor.obj r.fiber
  exact ⟨⟨t.val.base,⟨t.val.fiber.obj,degreeStableMapProperty_stable t.val.fiber.property⟩⟩,
    hX r,t.val.fiber.property,K r,(hp r).2.2⟩

end HodgeAtoms
