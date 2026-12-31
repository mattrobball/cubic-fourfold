module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_family_lift
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff.associated.api

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The natural mixed map on the principal cover is fully faithful
between objects at the same principal coordinate. -/
theorem naturalMixedStableMap_fixed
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
      let D := (a.principalCover q).X.toSchPseudofunctor
      let g : D ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n) :=
        (a.principalProjection q).left ≫ Φ
      ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩), x.snd.down.as = y.snd.down.as →
        ∀ r : (g.app ⟨op V⟩).toFunctor.obj x ≅ (g.app ⟨op V⟩).toFunctor.obj y,
          ∃! m : x ⟶ y, (g.app ⟨op V⟩).toFunctor.map m = r.hom := by
  intro M q hM Φ hΦ D g V x y hu r
  letI := degreeStableMapProperty_isClosed X n β
  letI := stableMapObjectProperty_isClosed Y.hom n
  unfold IsNaturalMixedStableMap IsNaturalMixedStableMap.family at hΦ
  obtain ⟨p,_,ρ,s,hρ,hs,hX,hY,k,hn,hp⟩ := hΦ
  refine associatedFamilyLift a.pair.torsorObject.E X.over Y cover.left
    (degreeStableMapProperty X n β) (stableMapObjectProperty Y.hom n) (D := D)
    a.pair.torsorObject.π.left hsq (fun z => z.fiber.snd.down.as) p g hX hY k hn
    (fun z => (hp z).2.2) V x y hu ?_ r
  exact principalStableMapFamilyLift X G n β hT σ hr a hM ρ hρ s hs p hX
    (fun z => ⟨(hp z).1,(hp z).2.1⟩) V x y hu

end HodgeAtoms
