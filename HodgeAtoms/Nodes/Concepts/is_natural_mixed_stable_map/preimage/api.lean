module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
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

/-- The natural mixed map realizes every family described in a principal chart
by a degree beta stable map. -/
theorem naturalMixedStableMap_preimage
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
      letI := degreeStableMapProperty_isClosed X n β
      let U := a.pair.torsorObject.E
      ∀ (V : Over S) (u : V ⟶ U)
        (v : (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op V⟩)
        (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op V.left⟩),
        let ξ := v.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = V.left := z.property
        ∀ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom h →
          (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom h ≫ ξ.curve.marking l) →
          ∀ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
            j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left = ξ.curve.toBase ≫ u.left →
            j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
              ξ.map ≫ pullback.fst X.structureMap V.hom →
            ζ.map ≫ pullback.fst Y.hom z.val.base.hom = k.hom ≫ j ≫ cover.left →
            ∃ y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V.left⟩,
              y.snd.down.as = u.left ≫ a.pair.torsorObject.π.left ∧
              Nonempty ((Φ.app ⟨op V.left⟩).toFunctor.obj y ≅ z) := by
  intro M q hM Φ hΦ U V u v z ξ ζ h k hk hm j ju jx jy
  let := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  unfold IsNaturalMixedStableMap IsNaturalMixedStableMap.family at hΦ
  obtain ⟨p,_,ρ,s,hρ,hs,hX,hY,K,_,hp⟩ := hΦ
  obtain ⟨w,hw,e,he⟩ := principalStableMapFamilyPreimage X G n β hT σ hr a hM ρ hρ s hs p hX
    (fun r => ⟨(hp r).1,(hp r).2.1⟩) V u v
  have hb : w.fst.snd.down.as = u.left ≫ a.pair.torsorObject.π.left := by
    rw [← hw]
    exact Discrete.eq_of_hom w.iso.hom
  refine ⟨w.fst,hb,?_⟩
  let r : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck := ⟨V.left,w⟩
  refine associatedFamilyPreimage U X.over Y cover.left
    (degreeStableMapProperty X n β) (stableMapObjectProperty Y.hom n)
    u.left a.pair.torsorObject.π.left hsq
    (x' := ⟨V,v⟩) (z := (Φ.app ⟨op V.left⟩).toFunctor.obj w.fst)
    (z' := z) (hX r) rfl e he ?_ ?_
  · obtain ⟨h₁,h₂,l,hl,h₃,h₄⟩ := (hp r).2.2
    refine ⟨K r,h₁,h₂,l,?_,h₃,h₄⟩
    rw [← hw]
    exact hl
  · exact ⟨k,hk,hm,j,ju.trans (by rw [eqToHom_refl, Category.id_comp]),jx,jy⟩

end HodgeAtoms
