module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_coverage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_factor_partition
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_factor_over
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_disjoint
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack

/-- Realize the mixed comparison as a morphism over the ground scheme
into a specified ordinary component. -/
theorem verticalMixedFactorAt (W : SmoothProjectiveComplexVariety)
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
        ∀ c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over),
        c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b →
        let D := degreeStableMapProperty V n c
        letI hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let Q := stableMapObjectProperty V.structureMap n
        ∀ (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (D.fullsubcategory.obj ⟨U⟩))
          (hs : D.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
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
          let X := StackOver.ofSlice D.fullsubcategory hg hs
          ∃ F : StackOver.Hom (a.mixed q) X,
            Nonempty (((show (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory
              from F.left) ≫ sliceExtensionMap D.ι) ≅ (Φ ≫ α) ≫ sliceExtensionMap Q.ι) := by
  intro B V t f b M q Φ hΦ hM hb c eq
  subst c
  intro D Q hg hs α ha X
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n _
  have : (sliceExtension D.fullsubcategory).IsStack Scheme.fppfTopology := X.X.isStack
  obtain ⟨ψ,⟨l⟩,hw⟩ := verticalMixedFactor W hT a h v n i b Φ hΦ hM hb α ha
  obtain ⟨F,hF,_⟩ := sliceFactorOver hg hs D.ι Q.ι ψ (Φ ≫ α) l hw
  exact ⟨F,by rw [hF]; exact ⟨l⟩⟩

/-- Partition the contracted ordinary component by represented fibre
classes, with the marked family comparison on each equivalence. -/
theorem verticalMixedPartition (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)] (hT : IsSplitTorusOver T)
    {s : ℕ} {r l : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 r l)
    {Y : Over a.pair.quotient.left}
    {cover : a.pair.torsorObject.E ⊗ W.over ⟶ (Over.map a.pair.quotient.hom).obj Y}
    {actU : (T).X ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : (T).X ⊗ W.over ⟶ W.over}
    (ha : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y cover)
    {coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ (Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ))}
    {eB : ComplexPoint a.pair.quotient ≃ₜ borelApproximation PUnit.{1} s}
    {eY : ComplexPoint ((Over.map a.pair.quotient.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint W.over) s}
    (h : BorelAssociatedBundleChart s a.pair.torsorObject.E W.over a.pair.quotient Y
      a.pair.torsorObject.π cover coordinates eB eY)
    [IsIntegral Y.left] [IsProjective (Y.hom ≫ a.pair.quotient.hom)]
    [Smooth (Y.hom ≫ a.pair.quotient.hom)] (v : ComplexPoint a.pair.torsorObject.E)
    [IsIntegral a.pair.quotient.left] [IsProjective a.pair.quotient.hom] [Smooth a.pair.quotient.hom]
    (n : ℕ) (i : Fin n) :
    let B := a.pair.quotient
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.hom, smooth := inferInstance }
    letI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
    let t : W.over ⟶ a.pair.torsorObject.E := Over.homMk (W.over.hom ≫ v.left)
      (by rw [Category.assoc,v.w]; exact Category.comp_id _)
    let f : W.over ⟶ V.over := lift t (𝟙 W.over) ≫ cover
    ∀ [IsClosedImmersion f.left]
      (inc : effectiveNumericalCurveClasses W.structureMap →+
        effectiveNumericalCurveClasses V.structureMap), Function.Injective inc →
      (∀ d : effectiveNumericalCurveClasses W.structureMap,
        properNumericalCurvePushforward f.left f.w d.val = (inc d).val) →
      ∀ (d : effectiveNumericalCurveClasses W.structureMap)
        (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over)),
        c ∈ representedStableMapHomologyClasses V.over (inc d) →
        let p : V.over ⟶ B := Over.homMk Y.hom rfl
        IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map p) c = 0 →
        let D := degreeStableMapProperty V n c
        letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
        let Q := stableMapObjectProperty V.structureMap n
        let R := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
        let I := {b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over) //
          b ∈ representedStableMapHomologyClasses W.over d ∧
          c = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) b}
        let M := fun b : I => stableMapEquivariantChowStack W T hT n b.val (𝟙 T)
        let q := fun b : I => stackActionQuotientForget T (M b).stack (M b).action
        let N := fun b : I => a.mixed (q b)
        ∀ (Φ : ∀ b : I, (N b).X.toSchPseudofunctor ⟶ R),
          (∀ b, IsSeparatedDMFiniteType (N b)) →
          (∀ b, IsNaturalMixedStableMap W T hT (𝟙 T) n b.val a Y cover (Φ b)) →
          (∀ b, Nonempty ((Φ b ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
            (StackOver.twoFibreProductSnd (q b) a.classifying).left)) →
          ∀ α : R ⟶ sliceExtension Q.fullsubcategory,
          (∀ (A : Scheme.{0}) (z : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op A⟩),
            let w := (α.app ⟨op A⟩).toFunctor.obj z
            ∃ (g : w.val.base ≅ (Over.map B.hom).obj z.val.base)
              (e : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
              g.hom.left ≫ eqToHom z.property = eqToHom w.property ∧
              e.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
                w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ∧
              w.val.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap w.val.base.hom =
                e.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst Y.hom z.val.base.hom) →
      (∀ (A : Scheme.{0}) (z : (sliceExtension Q.fullsubcategory).obj ⟨op A⟩),
        let ξ := z.val.fiber.obj.of.obj
        ∀ y : z.val.base.left ⟶ B.left, y ≫ B.hom = z.val.base.hom →
          ξ.map ≫ pullback.fst V.structureMap z.val.base.hom ≫ Y.hom = ξ.curve.toBase ≫ y →
          (α.app ⟨op A⟩).toFunctor.essImage z) →
          let j := sliceExtensionMap D.ι
          let _m := α ≫ sliceExtensionMap Q.ι
          (∀ A : Scheme.{0}, (α.app ⟨op A⟩).toFunctor.Full ∧ (α.app ⟨op A⟩).toFunctor.Faithful) →
          ∀ (hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (D.fullsubcategory.obj ⟨U⟩))
            (hs : D.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
            let X := StackOver.ofSlice D.fullsubcategory hg hs
            dmFiniteTypeProperStacks.IsFiniteTypeStack X →
            ∃ H : ConePresentationPartition X I, ∀ b : I,
              ∃ g : StackOver.Hom (N b) ((H.piece b).toStackOver X),
                g.left.IsFiberwiseEquiv ∧
                Nonempty (((show (N b).X.toSchPseudofunctor ⟶ sliceExtension D.fullsubcategory from
                  g.left.vcomp ((H.piece b).inclusionOver X).left) ≫ j) ≅ (Φ b ≫ α) ≫ sliceExtensionMap Q.ι) := by
  intro B V t f hcl inc hi he d c hc p hp D Q R I M q N Φ hM hΦ hb α hα him j m ff hg hs X hX
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  choose F hF using fun b : I => verticalMixedFactorAt W hT a h v n i b.val (Φ b)
    (hΦ b) (hM b) (hb b) c b.property.2 hg hs α hα
  have hsq := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp ha).1.map (Over.forget S)
  have hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((markedMapSlicePseudofunctor V.structureMap n).obj ⟨U⟩) := by
    intro U
    constructor
    intro x y l
    exact (Core.isoMk l.iso).isIso_hom
  have hj := sliceExtensionMap_fullyFaithful D.ι hG (fun U =>
    ⟨inferInstanceAs (D.prop ⟨op U⟩).ι.Full, inferInstanceAs (D.prop ⟨op U⟩).ι.Faithful⟩)
  have hQ := sliceExtensionMap_fullyFaithful Q.ι hG (fun U =>
    ⟨inferInstanceAs (Q.prop ⟨op U⟩).ι.Full, inferInstanceAs (Q.prop ⟨op U⟩).ι.Faithful⟩)
  obtain ⟨H,hH⟩ := verticalFactorPartition (M := N) hX F j m Φ hj (by
    intro A
    have := (hQ A).1
    have := (hQ A).2
    have := (ff A).1
    have := (ff A).2
    change ((α.app ⟨op A⟩).toFunctor ⋙ ((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor).Full ∧
      ((α.app ⟨op A⟩).toFunctor ⋙ ((sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor).Faithful
    exact ⟨inferInstance,inferInstance⟩)
    (fun b => naturalMixedStableMap_fullFaithful W T n b.val hT (𝟙 T) (Or.inl rfl) a Y cover hsq (hM b) (Φ b) (hb b) (hΦ b))
    (fun b A => ⟨Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hF b).some ⟨op A⟩)⟩) (by
      intro A x b k y z l
      exact Subtype.ext (naturalMixedStableMap_degree W n i b.val k.val hT a Y cover hsq
        (Φ b) (Φ k) (hb b) (hb k) (hΦ b) (hΦ k) A x y z l)) (by
      intro A x hx t₀
      obtain ⟨L,g,v',b,z,hv,fl,fp,pre,l⟩ := verticalMixedCoverage W hT a ha h v n i inc hi he d c hc hp
        α hα him A x hx t₀
      exact ⟨L,g,v',b,z,hv,fl,fp,pre (hM b) (Φ b) (hΦ b),l⟩)
  refine ⟨H,fun b => ?_⟩
  obtain ⟨g,hg',eq⟩ := hH b
  exact ⟨g,hg',by rw [eq]; exact hF b⟩

end HodgeAtoms
