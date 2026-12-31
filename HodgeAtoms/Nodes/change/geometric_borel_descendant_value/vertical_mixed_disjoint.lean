module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chart.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_associated_degree
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation sliceExtensionTotalComparison stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Isomorphic natural mixed images on a nonempty test
come from the same integral degree. -/
theorem naturalMixedStableMap_degree
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over] (n : ℕ) (i : Fin n)
    (b₁ b₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hsq : IsPullback cover.left
      (SemiCartesianMonoidalCategory.fst a.pair.torsorObject.E X.over).left Y.hom
      a.pair.torsorObject.π.left) :
    let M := fun d₁ => stableMapEquivariantChowStack X T hT n d₁ (𝟙 T)
    let q := fun d₁ => stackActionQuotientForget T (M d₁).stack (M d₁).action
    let F := stableMapSlicePseudofunctor Y.hom n
    let p := sliceToBase F
    let b := fun d₁ => (StackOver.twoFibreProductSnd (q d₁) a.classifying).left
    ∀ (Φ : (a.mixed (q b₁)).X.toSchPseudofunctor ⟶ sliceExtension F)
      (Ψ : (a.mixed (q b₂)).X.toSchPseudofunctor ⟶ sliceExtension F),
      Nonempty (Φ ≫ p ≅ b b₁) → Nonempty (Ψ ≫ p ≅ b b₂) →
      IsNaturalMixedStableMap X T hT (𝟙 T) n b₁ a Y cover Φ →
      IsNaturalMixedStableMap X T hT (𝟙 T) n b₂ a Y cover Ψ →
      ∀ (W : Scheme.{0}) (_ : W) (r : (a.mixed (q b₁)).X.toSchPseudofunctor.obj ⟨op W⟩)
        (r' : (a.mixed (q b₂)).X.toSchPseudofunctor.obj ⟨op W⟩),
        ((Φ.app ⟨op W⟩).toFunctor.obj r ≅ (Ψ.app ⟨op W⟩).toFunctor.obj r') → b₁ = b₂ := by
  intro M q F p b Φ Ψ e e' hΦ hΨ W w r r' l
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := e'
  let π := a.pair.torsorObject.π.left
  have hπ : Surjective π := a.pair.torsorObject.isTorsor.isSurjective
  let V := pullback r.snd.down.as π
  let f := pullback.fst r.snd.down.as π
  let u := pullback.snd r.snd.down.as π
  obtain ⟨v,_⟩ := f.surjective w
  let y := ((a.mixed (q b₁)).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj r
  let y' := ((a.mixed (q b₂)).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj r'
  have hy : y.snd.down.as = u ≫ π := by
    have h := (b b₁).naturalityObjIso f.op.toLoc r
    exact (Discrete.eq_of_hom (X := y.snd.down) (Y := Discrete.mk (f ≫ r.snd.down.as))
      h.hom).trans pullback.condition
  let z := (Φ.app ⟨op V⟩).toFunctor.obj y
  let z' := (Ψ.app ⟨op V⟩).toFunctor.obj y'
  let g : z ≅ z' := Φ.naturalityObjIso f.op.toLoc r ≪≫
    ((sliceExtension F).map f.op.toLoc).toFunctor.mapIso l ≪≫
    (Ψ.naturalityObjIso f.op.toLoc r').symm
  have hy' : y'.snd.down.as = u ≫ π := by
    have m : ((b b₁).app ⟨op V⟩).toFunctor.obj y ⟶ ((b b₂).app ⟨op V⟩).toFunctor.obj y' :=
      (e.inv.as.app ⟨op V⟩).toNatTrans.app y ≫ (p.app ⟨op V⟩).toFunctor.map g.hom ≫
        (e'.hom.as.app ⟨op V⟩).toNatTrans.app y'
    exact (Discrete.eq_of_hom (X := y.snd.down) (Y := y'.snd.down) m).symm.trans hy
  let := stableMapObjectProperty_isClosed X.structureMap n
  let := stableMapObjectProperty_isClosed Y.hom n
  obtain ⟨x,hx,hb₁,k,hk,hm,j,ju,jx,jy⟩ := naturalMixedStableMap_chart X T n b₁ hT (𝟙 T) a Y cover Φ hΦ V y u hy
  obtain ⟨x',hx',hb₂,k',hk',hm',j',ju',jx',jy'⟩ := naturalMixedStableMap_chart X T n b₂ hT (𝟙 T) a Y cover Ψ hΨ V y' u hy'
  let L : z.val ≅ z'.val := Functor.Fiber.fiberInclusion.mapIso g
  have hl : L.hom.base.left ≫ eqToHom z'.property = eqToHom z.property := by
    have := g.hom.property
    exact (IsHomLift.commSq (totalProj F) (𝟙 V) g.hom.val).w.trans (Category.comp_id _)
  exact associatedFamilyDegree a.pair.torsorObject.E X Y cover.left
    (stableMapObjectProperty X.structureMap n) (stableMapObjectProperty Y.hom n)
    u v hx hx' z.property z'.property i π hsq L hl k k' hk hk' hm hm'
    j j' ju ju' jx jx' jy jy' hb₁ hb₂

end HodgeAtoms
