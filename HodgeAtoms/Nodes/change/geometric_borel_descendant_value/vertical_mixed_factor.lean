module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_factor
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_chart_degree
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget

/-- The natural mixed family followed by vertical inclusion factors
through ordinary stable maps of the pushed-forward integral class. -/
theorem verticalMixedFactor (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (hT : IsSplitTorusOver T)
    {s : ℕ} {r l : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 r l)
    {Y : Over a.pair.quotient.left}
    {cover : a.pair.torsorObject.E ⊗ W.over ⟶ (Over.map a.pair.quotient.hom).obj Y}
    {coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map a.pair.quotient.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s a.pair.torsorObject.E W.over a.pair.quotient Y
      a.pair.torsorObject.π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ a.pair.quotient.hom)]
    [Smooth (Y.hom ≫ a.pair.quotient.hom)] (v : ComplexPoint a.pair.torsorObject.E)
    (n : ℕ) (i : Fin n) :
    let B := a.pair.quotient
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    let t : W.over ⟶ a.pair.torsorObject.E := Over.homMk (W.over.hom ≫ v.left)
      (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let f : W.over ⟶ V.over := lift t (𝟙 W.over) ≫ cover
    ∀ b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over),
      let M := stableMapEquivariantChowStack W T hT n b (𝟙 T)
      let q := stackActionQuotientForget T M.stack M.action
      ∀ (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
        IsNaturalMixedStableMap W T hT (𝟙 T) n b a Y cover Φ →
        IsSeparatedDMFiniteType (a.mixed q) →
        Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
          (StackOver.twoFibreProductSnd q a.classifying).left) →
        let c := IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b
        let D := degreeStableMapProperty V n c
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let Q := stableMapObjectProperty V.structureMap n
        ∀ [_hD : (sliceExtension D.fullsubcategory).IsStack Scheme.fppfTopology]
          (α : sliceExtension (stableMapSlicePseudofunctor Y.hom n) ⟶ sliceExtension Q.fullsubcategory),
          (∀ (A : Scheme.{0}) (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op A⟩),
            let w := (α.app ⟨op A⟩).toFunctor.obj z
            ∃ (g : w.val.base ≅ (Over.map B.hom).obj z.val.base)
              (e : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
              g.hom.left ≫ eqToHom z.property = eqToHom w.property ∧
              e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
                w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ∧
              w.val.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap w.val.base.hom =
                e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom) →
          ∃ ψ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory,
            Nonempty (ψ ≫ sliceExtensionMap D.ι ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) ∧
            ∀ (A : Scheme.{0}) (x : (a.mixed q).X.toSchPseudofunctor.obj ⟨op A⟩),
              SliceExtension.g (((Φ ≫ α).app ⟨op A⟩).toFunctor.obj x) = (a.mixed q).str x := by
  intro B V t f b M q Φ hΦ hM h₀ c D Q hD α ha
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  let p := StackOver.twoFibreProductSnd q a.classifying
  have hs (A : Scheme.{0}) (x : (a.mixed q).X.toSchPseudofunctor.obj ⟨op A⟩) :
      SliceExtension.g (((Φ ≫ α).app ⟨op A⟩).toFunctor.obj x) = (a.mixed q).str x := by
    let z := (Φ.app ⟨op A⟩).toFunctor.obj x
    let w := (α.app ⟨op A⟩).toFunctor.obj z
    obtain ⟨g,e,hg,_,_⟩ := ha A z
    have hz : SliceExtension.g z = x.snd.down.as :=
      Discrete.eq_of_hom (X := Discrete.mk (SliceExtension.g z)) (Y := x.snd.down)
        ((h₀.some.hom.as.app ⟨op A⟩).toNatTrans.app x)
    have hp : x.snd.down.as ≫ B.hom = (a.mixed q).str x := StackOver.Hom.str_app p A x
    change SliceExtension.g w = _
    rw [← hp,← hz]
    apply (cancel_epi (eqToHom w.property)).mp
    rw [eqToHom_comp_sliceExtension_g,← hg,Category.assoc,← Category.assoc (eqToHom z.property),
      eqToHom_comp_sliceExtension_g]
    exact g.hom.w.symm
  have := a.pair.torsorObject.isTorsor.isFlat
  have := a.pair.torsorObject.isTorsor.isSurjective
  have := a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  suffices ∃ ψ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory,
      Nonempty (ψ ≫ sliceExtensionMap D.ι ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) from
    this.imp fun _ h => ⟨h,hs⟩
  apply stableMapDegreeFactor V n c (a.mixed q) hM.2.2 a.pair.torsorObject.π.left p.left (Φ ≫ α) hs
  intro A hA x u hu w pt
  let z := (Φ.app ⟨op A⟩).toFunctor.obj x
  obtain ⟨g,e,_,he,hm⟩ := ha A z
  have : ConnectedSpace w.val.base.left := (show w.val.base.left = A from w.property).symm ▸ hA
  exact verticalMixedChartDegree W hT a h v n i b Φ hΦ A x u hu w.val.base pt w.val.fiber.obj
    (stableMapObjectProperty_prop_iff.mp w.val.fiber.property) e ((Over.forget S).mapIso g) he hm

end HodgeAtoms
