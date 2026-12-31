module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.joint.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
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

/-- An intrinsic complex with a marking on a multiplicative overlap. -/
def mixedResolvedByMark
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hX : IsDeligneMumford X.X) (hZ : IsDeligneMumford (a.mixed q).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _))
    (E : DerivedCategory (DifferentialStackModules (a.mixed q).X)) : Prop :=
  IsDmSmallQcoh hZ E ∧
  ∃ (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (O : DmTorsorActionOverlap (a.principalProjection q).left p act)
    (_ : dmTorsorActionTriple (a.principalProjection q).left p act O)
    (jE : (dmStackDerivedPullback (a.principalProjection q).left hZ hP).obj E ≅
      (dmStackDerivedPullback p hX hP).obj K),
    DmEquivariantTorsorObjectMarking (a.principalProjection q).left p act O
      hX hP hZ hGX ht jE desc

/-- Compare the intrinsic universal arrow on a Cartesian family, before constructing
any relative obstruction theory on the mixed stack. -/
def mixedIntrinsicStage (X : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S₀) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (pot : RelativePerfectObstructionTheory f.left hM.1 smooth.1)
    (e : StackInGroupoids.Hom base.X (schemeStack a.pair.quotient.left))
    (he : (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action) a.classifying).left = f.left.vcomp e)
    (mark : Der[(a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X] → Prop)
    (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X)},
      (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop) : Prop :=
    ∀ {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr),
    IsNormalizedSchemeTraceFamily tr → ∀ [Smooth Y.hom],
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
    ∀ (F : StackInGroupoids.Hom UU (schemeStack Y.left)) (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F)
      (hN : IsDeligneMumford moduli.X) (hU : IsDeligneMumford UU) (hB : IsAlgebraicStack BB.X)
      (hC : IsAlgebraicStack CC.X) (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (eF : Cell(UU, schemeStack a.pair.quotient.left; F.vcomp (schemeStackMap Y.hom),
        ρ.vcomp CC.toBase)) (hc : hasAffineNodalSchemeCharts π),
    ∀ hf : moduli.toBase = pp.vcomp BB.toBase,
    mark (relativeMapObstructionComplex F π (SDM Y.left) hU hN
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
          (SDM a.pair.quotient.left) (SDM Y.left)).structureMap).1) ∧
    ∀ (aB : SmoothAtlas BB.X.toSchPseudofunctor) (a' : SmoothAtlas CC.X.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack a.pair.quotient.left).toSchPseudofunctor),
      ∀ (I : RelativeDmCotangentPresentation pp) (E : Der[moduli.X])
        (φ : E ⟶ I.cotangentObject hN hB),
        Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.left) hU hN
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.hom)
            (SDM a.pair.quotient.left) (SDM Y.left)).structureMap).1) →
        StableMapObstructionComplexWith Y.hom pp qq π ρ (twoFibreProductComm pp qq) hN hU hB hC hρ
          CC.toBase F eF system hc (fun condition => condition aB a' aS)
          (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation pp)
            (E : Der[moduli.X]), E ⟶ I.cotangentObject hN hB) = ⟨I, E, φ⟩) →
        ∀ (R : CochainComplex (Modules moduli.X) ℤ) (i : DerivedCategory.Q.obj R ≅ E),
      ∀ P : RelativeDmCotangentPresentation moduli.toBase,
      let c := (RelativeDmCotangentDescent hN hN (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack smooth.1 moduli.toBase f.left
        (𝟙 _) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) moduli.toBase ≪≫
          eqToIso (C := moduli.X.toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) he)
        P pot.presentation).val
      let d := (RelativeDmCotangentDescent hN hN (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack hB moduli.toBase pp
        (𝟙 _) BB.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) moduli.toBase ≪≫
          eqToIso (C := moduli.X.toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) hf)
        P I).val
      ∃ b : pot.presentation.cotangentObject hN smooth.1 ⟶ I.cotangentObject hN hB,
        c ≫ b = d ∧ test pot.morphism (i.hom ≫ φ) b

end HodgeAtoms
