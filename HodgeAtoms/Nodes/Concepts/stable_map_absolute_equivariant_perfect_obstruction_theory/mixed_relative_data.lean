module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.natural.cartesian
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.faithful.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.low_degree
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.exists
import HodgeAtoms.Nodes.Concepts.absolute_mixed_stage_base_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_base_dimension
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.faithful_of_smooth_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_finite_type_over_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family

/-! # The relative obstruction data of the natural family on the mixed space

For a stable pair with torsor `U ⟶ B` and the associated bundle `Y` over `B` with fibre `X`, the mixed
space of the stack of stable maps to `X` carries a natural family of stable maps to `Y` over `B`. A
two-term resolution of its obstruction complex gives all the data of a relative perfect obstruction
theory over the prestable curves over `B`, for every choice of atlases. -/

public noncomputable section

namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] stackActionQuotientSlicePresentation
attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The mixed space of a separated Deligne–Mumford stack of finite type is separated and of finite type
over the base of the pair. -/
theorem goodPairMixed_isSeparatedDMFiniteType_overBase {r : ℕ} {v d : ℤ} {Q : StackOver S₀}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S₀))))
    (hM : IsSeparatedDMFiniteType (a.mixed q)) :
    IsSeparatedDMFiniteType (StackOver.mk (a.mixed q).X
      (StackOver.twoFibreProductSnd q a.classifying).left) := by
  have := a.pair.separated
  exact isSeparatedDMFiniteType_of_comp _ a.pair.quotient.hom (a.mixed q).toBase
    (Over.w (StackOver.twoFibreProductSnd q a.classifying)).symm hM

/-- The torsor of a stable pair is smooth and surjective over the base, and flat over the ground
field. -/
theorem goodPairTorsor_smoothSurjective {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) :
    Smooth a.pair.torsorObject.π.left ∧ Surjective a.pair.torsorObject.π.left ∧
      Flat a.pair.torsorObject.E.hom := by
  have : SmoothOfRelativeDimension r (Grp.X GTor(r)).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := ℂ) (r := r)
  have : IsFppfGTorsor (G := Grp.X GTor(r)) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have : SmoothOfRelativeDimension r a.pair.torsorObject.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := Grp.X GTor(r)) a.pair.torsorObject.π
  have h₁ := SmoothOfRelativeDimension.smooth r a.pair.torsorObject.π.left
  have := pair_quotient_smoothOfRelativeDimension r a
  have h₂ := SmoothOfRelativeDimension.smooth (a.pair.dimension - r) a.pair.quotient.hom
  refine ⟨h₁, a.pair.torsorObject.isTorsor.isSurjective, ?_⟩
  rw [← Over.w a.pair.torsorObject.π]
  infer_instance

/-- The square of schemes of an algebraic associated bundle is Cartesian. -/
theorem IsAlgebraicAssociatedBundle.isPullback_left {S : Scheme.{0}} {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle actU actX π Y cover) :
    IsPullback cover.left (SemiCartesianMonoidalCategory.fst U X).left Y.hom π.left :=
  ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h).1.map (Over.forget S)

/-- Over the base of a stable pair with torsor `U`, the stack of prestable curves with `n` markings is
smooth of dimension `n - 3 + dim U - r`. -/
theorem goodPairPrestableCurves_smoothAlgebraicStackOfDimension {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d) (n : ℕ)
    (hG : ∀ V : (Over a.pair.quotient.left)ᵒᵖ,
      IsGroupoid ((prestableCurveStack n a.pair.quotient.left).obj ⟨V⟩))
    (hS : (prestableCurveStack n a.pair.quotient.left).IsStack
      (Scheme.fppfTopology.over a.pair.quotient.left)) :
    SmoothAlgebraicStackOfDimension (StackOver.ofSlice (prestableCurveStack n a.pair.quotient.left)
      hG hS) ((n : ℤ) - 3 + (0 + a.pair.dimension - r)) := by
  have := pair_quotient_smoothOfRelativeDimension r a
  have h := prestableCurveStack_smoothAlgebraicStackOfDimension
    (d := a.pair.dimension - r) n a.pair.quotient.hom hG hS
  by_cases hr : r ≤ a.pair.dimension
  · have e : ((a.pair.dimension - r : ℕ) : ℤ) = 0 + a.pair.dimension - r := by omega
    rwa [e] at h
  · have hB := pairQuotient_isEmpty_of_dimension_lt a (Nat.lt_of_not_le hr)
    refine ⟨h.1, h.2.1, fun x => ?_⟩
    exact ((geometricPoint_isEmpty_of_isEmpty_scheme hB).false ⟨x.K, x.point.vcomp
      (StackOver.ofSlice (prestableCurveStack n a.pair.quotient.left) hG hS).toBase⟩).elim

/-- A natural mixed stable map is faithful on fibres. -/
theorem naturalMixedStableMap_faithful
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    ∀ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ →
      ∀ V : Scheme.{0}, (Φ.app ⟨op V⟩).toFunctor.Faithful := by
  intro M q Φ hΦ
  have := (goodPairTorsor_smoothSurjective a).1
  have := (goodPairTorsor_smoothSurjective a).2.1
  exact faithful_of_smooth_cover a.pair.torsorObject.π.left
    (StackOver.twoFibreProductSnd q a.classifying).left Φ
    (naturalMixedStableMap_principal_faithful X T hT ρ n β a Y cover Φ hΦ)

/-- There is a normalized trace `system` such that for every natural mixed stable map `Φ` over the base
of a stable pair, with a 2-Cartesian chart `p` on the principal cover, and every choice of the map to the
prestable curves over the base, the square of the universal curve has the geometric properties and a
target map, and a two-term resolution of the obstruction complex gives all the data of a relative perfect
obstruction theory, for every choice of atlases. -/
theorem naturalMixedStableMap_exists_relativePOTData
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    ∃ (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr),
      IsNormalizedSchemeTraceFamily tr ∧
    ∀ {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) (Y : Over a.pair.quotient.left)
      [Smooth Y.hom] (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y),
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    letI := a.pair.torsorObject.act
    let U := a.pair.torsorObject.E
    let N := StackOver.ofSlice M.stack.val M.stack.property.1 M.stack.property.2
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    let moduli : StackOver a.pair.quotient.left :=
      StackOver.mk (a.mixed q).X (StackOver.twoFibreProductSnd q a.classifying).left
    IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
      ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover →
    IsSeparatedDMFiniteType (a.mixed q) →
    ∀ Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅ moduli.toBase) →
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ →
    ∀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension M.stack.val,
      IsTwoCartesian (A := (a.principalCover q).X) (B := N.X) (C := schemeStack U.left)
        (D := schemeStack S₀) p w N.toBase (schemeStackMap U.hom) →
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ →
    ∀ (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n a.pair.quotient.left)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n a.pair.quotient.left ≅
        forgetfulMorphism Y.hom n)
      (hBG : ∀ V : (Over a.pair.quotient.left)ᵒᵖ,
        IsGroupoid ((prestableCurveStack n a.pair.quotient.left).obj ⟨V⟩))
      (hBS : (prestableCurveStack n a.pair.quotient.left).IsStack
        (Scheme.fppfTopology.over a.pair.quotient.left))
      (hCG : ∀ V : (Over a.pair.quotient.left)ᵒᵖ,
        IsGroupoid (((universalPrestableCurve.{0} n).over a.pair.quotient.left).obj ⟨V⟩))
      (hCS : ((universalPrestableCurve.{0} n).over a.pair.quotient.left).IsStack
        (Scheme.fppfTopology.over a.pair.quotient.left)),
    let BB := StackOver.ofSlice (prestableCurveStack n a.pair.quotient.left) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over a.pair.quotient.left) hCG hCS
    let pp : StackInGroupoids.Hom moduli.X BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver a.pair.quotient.left)
    let UU := twoFibreProductStack pp qq
    let π : StackInGroupoids.Hom UU moduli.X := TauCeti.Stack.twoFiberProduct.fst pp qq
    let ρ : StackInGroupoids.Hom UU CC.X := TauCeti.Stack.twoFiberProduct.snd pp qq
    ∃ (F : StackInGroupoids.Hom UU (schemeStack Y.left)) (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F)
      (hN : IsDeligneMumford moduli.X) (hU : IsDeligneMumford UU) (hB : IsAlgebraicStack BB.X)
      (hC : IsAlgebraicStack CC.X) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (eF : Cell(UU, schemeStack a.pair.quotient.left; F.vcomp (schemeStackMap Y.hom),
        ρ.vcomp CC.toBase)) (hc : hasAffineNodalSchemeCharts π),
    ∀ (R₀ : CochainComplex (Modules moduli.X) ℤ) (_ : R₀.IsStrictlyGE (-1)) (_ : R₀.IsStrictlyLE 0)
      (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R₀.X n))
      (_ : Nonempty (DerivedCategory.Q.obj R₀ ≅ relativeMapObstructionComplex F π (SDM Y.left) hU hN
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
          (SDM a.pair.quotient.left) (SDM Y.left)).structureMap).1))
      (aB : SmoothAtlas BB.X.toSchPseudofunctor) (a' : SmoothAtlas CC.X.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack a.pair.quotient.left).toSchPseudofunctor)
      (Good : ∀ (I : RelativeDmCotangentPresentation pp) (R : CochainComplex (Modules moduli.X) ℤ),
        (DerivedCategory.Q.obj R ⟶ I.cotangentObject hN hB) → Prop)
      (_ : ∀ (I : RelativeDmCotangentPresentation pp) (E : Der[moduli.X])
        (φ : E ⟶ I.cotangentObject hN hB),
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.left) hU hN
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
            (SDM a.pair.quotient.left) (SDM Y.left)).structureMap).1) →
        StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN hU hB hC hρ
          CC.toBase F eF system hc (fun condition => condition aB a' aS)
          (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation pp)
            (E : Der[moduli.X]), E ⟶ I.cotangentObject hN hB) = ⟨I, E, φ⟩) →
        ∃ (R : CochainComplex (Modules moduli.X) ℤ) (_ : R.IsStrictlyGE (-1)) (_ : R.IsStrictlyLE 0)
          (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
            SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R.X n))
          (i : DerivedCategory.Q.obj R ≅ E), Good I R (i.hom ≫ φ)),
      ∃ D : StableMapRelativePOTData (U := UU) Y.hom ((n : ℤ) - 3 + (0 + a.pair.dimension - r)) moduli pp qq π ρ
          (twoFibreProductComm pp qq) (fun _ F => IsMixedStableMapTargetMap Y n Φ p₀ mp F),
        D.b = BB.toBase ∧ D.F = F ∧ D.a = aB ∧ D.a' = a' ∧ D.aS = aS ∧
          Good D.pot.presentation D.pot.resolution D.pot.morphism := by
  have hcl := degreeStableMapProperty_isClosed X n β
  obtain ⟨tr, system, htr, H⟩ := exists_trace_sectionComparison_lowDegree X n β
    (stableMapEquivariantChowStack X T hT n β ρ).stack.property.1
    (stableMapEquivariantChowStack X T hT n β ρ).stack.property.2
  refine ⟨tr, system, htr, ?_⟩
  intro v d a Y _ cover M q U N w moduli ha hM Φ hb hnat p hp hcomp p₀ mp hBG hBS hCG hCS BB CC pp
    qq UU π ρ'
  let _ := a.pair.torsorObject.act
  have := stableMapObjectProperty_isClosed Y.hom n
  have hsep := goodPairMixed_isSeparatedDMFiniteType_overBase a q hM
  have hfaith := naturalMixedStableMap_faithful X T hT ρ n β a Y cover Φ hnat
  obtain ⟨hU, hB, hC, hρ, hc, hF⟩ := stableMapFamily_square_geometry Y n
    hsep.1 Φ hfaith p₀ mp hBG hBS hCG hCS
  obtain ⟨F, hF'⟩ := exists_isMixedStableMapTargetMap Y n Φ p₀ mp
  obtain ⟨eF⟩ := hF F hF'
  refine ⟨F, hF', hsep.1, hU, hB, hC, hρ, eF, hc, ?_⟩
  have hsm := goodPairTorsor_smoothSurjective a
  have := hsm.1
  have := hsm.2.1
  have := hsm.2.2
  exact exists_stableMapRelativePOTData_of_family Y n a.pair.quotient.hom _ moduli hsep Φ hb p₀ mp hBG hBS
    (goodPairPrestableCurves_smoothAlgebraicStackOfDimension a n hBG hBS) hCG hCS htr system F hF' hU hB hC hρ eF hc
    (H a.pair.quotient.hom U a.pair.torsorObject.π.left Y cover
      ha.isPullback_left Φ p (a.principalProjection q).left
      (StackOver.twoFibreProductSnd q a.classifying).left hb w hp
      (twoFibreProductComm (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left))
      (fun T => twoFibreProduct_squareComparison_isEquivalence
        (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left) T.as.unop) hcomp p₀ mp hBG hBS hCG hCS F hF' hsep.1 hU hB hC hρ eF hc)

end HodgeAtoms
