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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.test
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonoidalCategory
/-- Compare the relative obstruction arrow and change of base on the natural
mixed family, uniformly in the absolute stage theory with this presentation. -/
def relativeMarkedProjectionTest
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
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let _hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T' X.stack X.action
    let _D := absoluteEdidinGrahamMixedSpaces q
    ∀ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (pF : RelativeDmCotangentPresentation M.toBase)
      {V K : DerivedCategory (DifferentialStackModules M.X)}
      (ht : IsDeligneMumford (tripDom (G := T'.X) M.toBase))
      (_dE : EquivariantActionGroupoidDescent S T'.X X.isDM.1 act V hGX (smallEtaleHasDerivedCategory _)
        ht (smallEtaleHasDerivedCategory _))
      (_φ : V ⟶ K) (_b : pF.cotangentObject X.isDM.1 hS ⟶ K), Prop := by
  intro S T' hT' X M act base hS hGX hGS q D actS m pF V K ht dE φ b
  exact
    ∀ (E' : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (marked : E'.underlying.presentation = pF),
      (∀ (j : ℤ) (r₁ r₀ : ℕ), E'.underlying.HasRanks r₁ r₀ →
      ∀ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀,
        IsAbsoluteMixedObstructionDescent X E' A →
        ∀ a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension,
          letI := a.pair.torsorObject.act
          let actU := ModObj.smul (M := T'.X) (X := a.pair.torsorObject.E)
          let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
          ∀ (Z : Over a.pair.quotient.left)
            (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
            IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover →
            MixedTestStage Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
              (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a)
              (fun {_ _ _ _} => MixedArrowComparison q a act X.isDM.1 hGX ht E'.sourceDescent dE
                (E'.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation M.toBase =>
                  P.cotangentObject X.isDM.1 hS) marked)) φ b ((X.comparisons j).mixedDM a).1))

/-- The two equivariant relative arrows and their base change on mixed stages. -/
def relativeMarkedArrows
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let act := torusStableMapPostcompositionAction Y T' hT' n β
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S))
      (hf : M.toBase = g.vcomp h) (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B)
      (rel : RelativePerfectObstructionTheory g hM hB)
      (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS), Prop := by
  intro S T' hT' act hS M base B g h hf hM hB rel pF trans et
  letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  let hGX := groupSchemeActionProduct_isDeligneMumford T' M hM
  let hGY := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
  exact
    ∃ (baseAction : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_trivial : (baseAction.smul : (groupSchemeActionProduct T'.X base).X.toSchPseudofunctor ⟶
        base.X.toSchPseudofunctor) = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase
        act.descendedAction baseAction),
      ∃ (ht : IsDeligneMumford (tripDom (G := T'.X) M.toBase))
        (dE : EquivariantActionGroupoidDescent S T'.X hM act.descendedAction
          (DerivedCategory.Q.obj rel.resolution) hGX (smallEtaleHasDerivedCategory _)
          ht (smallEtaleHasDerivedCategory _))
        (dL : EquivariantActionGroupoidDescent S T'.X hM act.descendedAction
          (rel.presentation.cotangentObject hM hB) hGX (smallEtaleHasDerivedCategory _)
          ht (smallEtaleHasDerivedCategory _)),
        IsEquivariantDerivedHom hM act.descendedAction dE dL rel.morphism ∧
        let b := eqToHom et.symm ≫
          relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS
        (∀ P : RelativeDmCotangentPresentation m.onProduct,
          IsEquivariantDerivedHom hM act.descendedAction
            (dmCotangentActionDescent m hM hS hGX hGY pF P (inferInstance : Flat T'.X.hom) ht)
            dL b) ∧
        relativeMarkedProjectionTest Y T hT r ρ n β baseAction m pF ht dE rel.morphism b

end HodgeAtoms
