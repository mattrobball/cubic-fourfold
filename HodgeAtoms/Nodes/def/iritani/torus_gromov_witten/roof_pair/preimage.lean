module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.preimage.api
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_principal_preimage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_associated_preimage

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

/-- Recover a preimage from the chart equations with a test scheme
identified by equality, as supplied by the principal cover. -/
theorem naturalMixedStableMap_chart_preimage
    (X : SmoothProjectiveComplexVariety) (G : Grp (Over S)) [ModObj G.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hT : IsSplitTorusOver G) {m : ℕ} (σ : GT(m) ⟶ G) (hr : m = 1 ∨ m = 2)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hsq : IsPullback cover.left
      (SemiCartesianMonoidalCategory.fst a.pair.torsorObject.E X.over).left Y.hom
      a.pair.torsorObject.π.left) :
    let M := stableMapEquivariantChowStack X G hT n β σ
    let q := stackActionQuotientForget GT(m) M.stack M.action
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
      IsNaturalMixedStableMap X G hT σ n β a Y cover Φ →
      let U := a.pair.torsorObject.E
      letI := stableMapObjectProperty_isClosed X.structureMap n
      ∀ (V : Scheme.{0}) (u : V ⟶ U.left)
        (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op V⟩)
        (x : (stableMapObjectProperty X.structureMap n).fullsubcategory.CoGrothendieck)
        (hx : x.base.left = V),
        (degreeStableMapProperty X n β).prop ⟨op x.base⟩ x.fiber.obj →
        let ξ := x.fiber.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = V := z.property
        ∀ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (h.trans hx.symm) →
          (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom (h.trans hx.symm) ≫ ξ.curve.marking l) →
          ∀ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
            j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
              ξ.curve.toBase ≫ eqToHom hx ≫ u →
            j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
              ξ.map ≫ pullback.fst X.structureMap x.base.hom →
            ζ.map ≫ pullback.fst Y.hom z.val.base.hom = k.hom ≫ j ≫ cover.left →
            ∃ y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩,
              y.snd.down.as = u ≫ a.pair.torsorObject.π.left ∧
              Nonempty ((Φ.app ⟨op V⟩).toFunctor.obj y ≅ z) := by
  intro M q hM Φ hΦ U V u z x hx hd ξ ζ h k hk hm j ju jx jy
  subst V
  rw [eqToHom_refl, Category.id_comp] at ju
  have hu : u ≫ U.hom = x.base.hom := by
    haveI := Flat.epi_of_flat_of_surjective ξ.curve.toBase
    apply (cancel_epi ξ.curve.toBase).mp
    have he := congrArg (fun b => j ≫ b)
      ((Over.w (SemiCartesianMonoidalCategory.fst U X.over)).trans
        (Over.w (SemiCartesianMonoidalCategory.snd U X.over)).symm)
    dsimp only at he
    rw [← Category.assoc, ju, ← Category.assoc j, jx] at he
    have hproj : (ξ.map ≫ pullback.fst X.structureMap x.base.hom) ≫ X.structureMap =
        ξ.curve.toBase ≫ x.base.hom := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.w]
    exact (Category.assoc ξ.curve.toBase u U.hom).symm.trans (he.trans hproj)
  letI := degreeStableMapProperty_isClosed X n β
  exact naturalMixedStableMap_preimage X G n β hT σ hr a Y cover hsq hM Φ hΦ
    x.base (Over.homMk u hu) ⟨x.fiber.obj, hd⟩ z k hk hm j ju jx jy

end HodgeAtoms
