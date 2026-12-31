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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.models
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.models
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.test
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic_transfer.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.relative_resolution.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.stage_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.prescribed.api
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
/-- At an absolute mixed stage the second projection is an equivalence. A marking
by the equivariant relative complex therefore suffices to resolve the intrinsic
complex and realize the relative chart on this precise base. -/
theorem mixedStageOfPrescribedFamily
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let q := stackActionQuotientForget T' X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ {V : DerivedCategory (DifferentialStackModules M.X)}
      (ht : IsDeligneMumford (tripDom (G := T'.X) M.toBase))
      (dE : EquivariantActionGroupoidDescent S T'.X X.isDM.1 act V hGX (smallEtaleHasDerivedCategory _)
        ht (smallEtaleHasDerivedCategory _)) (_ : PerfectAmplitudeComplex M.X X.isDM.1 V)
      (j : ℤ) (r₁ r₀ : ℕ) (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀)
      (a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension),
      letI := a.pair.torsorObject.act
      let actU := ModObj.smul (M := T'.X) (X := a.pair.torsorObject.E)
      let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
      ∀ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
        (_ : IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover)
        (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules (a.mixed q).X)},
          (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop),
        mixedIntrinsicFamily Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
          (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a)
          (StackOver.twoFibreProductSnd D.baseAction a.classifying).left
          (hom_schemeStack_eq_of_iso (A.diagram.stageTorsor a))
          (mixedResolvedByMark q a act X.isDM.1 ((X.comparisons j).mixedDM a).1 hGX ht dE) test →
        MixedChartStage Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
          (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a) test := by
  intro S T' hT' X M act hGX q D V ht dE hp j r₁ r₀ A a actU actY Z cover ha test model
  have : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
  have : IsAffineHom T'.X.hom := splitTorus_isAffineHom (K := ℂ) r
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  obtain ⟨pres, lin, hs⟩ := stableMapRelativeTwoTerm Y T' hT' n β
    (torusStableMapPostcompositionAction Y T' hT' n β) X.isDM.1 hGX ht V dE hp
  obtain ⟨hZ, -⟩ := relativeMixedStageGeometry Y T hT ρ n β a Z cover ha
  have : Smooth Z.hom := hZ
  refine mixedIntrinsicFamily_chart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ha ?_ model
  · intro b
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (absoluteMixedStageSnd_isFiberwiseEquiv q a) b.as.unop
  · intro X₀ q₀ E hm
    unfold mixedResolvedByMark at hm
    obtain ⟨hE,p,hP,O,hO,i,hi⟩ := hm
    exact markedTwoTermResolution q a p act O X.isDM.1 hP _ hGX hO V pres lin dE hs E hE i hi

end HodgeAtoms
