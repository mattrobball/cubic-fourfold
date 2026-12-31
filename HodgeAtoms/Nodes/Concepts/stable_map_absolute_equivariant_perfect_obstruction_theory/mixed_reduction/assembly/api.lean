module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pull_square
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.test
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.models
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.absolute
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.test
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.models
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariantRelativeArrows
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.chart_transfer.api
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
section
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A sufficient test on the three arrows supplies a local stage. -/
theorem mixedTestStage_mono (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X)},
      (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop)
    (given : MixedTestStage X T hT ρ n β a Y cover hM base smooth f E test)
    (applyTest : ∀ {W U L K : DerivedCategory (DifferentialStackModules (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X)}
      (u : W ⟶ L) (φ : U ⟶ K) (b : L ⟶ K), test u φ b → MixedLocalFibre hM.1 u φ b) :
    MixedLocalStage X T hT ρ n β a Y cover hM base smooth f E := by
  unfold MixedTestStage at given
  unfold MixedLocalStage
  obtain ⟨hs, Φ, hΦ, hn, p₀, mp, hBG, hBS, hCG, hCS, sq⟩ := given
  refine ⟨hs, Φ, hΦ, hn, p₀, mp, hBG, hBS, hCG, hCS, ?_⟩
  unfold MixedTestSquare at sq
  unfold MixedLocalSquare
  obtain ⟨D, hb, hf, pres, trans, e, heq, he, trans₂, u, hl, hu⟩ := sq
  exact ⟨D, hb, hf, pres, trans, e, heq, he, trans₂, u, applyTest _ _ _ hl, hu⟩
end

/-- Compose equivariant markings before reindexing the absolute square. -/
theorem markedProjection_comp {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X B : StackInGroupoids.{0}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B (schemeStack S)}
    {f : StackInGroupoids.Hom X (schemeStack S)} {hf : f = g.vcomp h}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack (schemeStack S)}
    {rel : RelativePerfectObstructionTheory g hX hB}
    {pF : RelativeDmCotangentPresentation f}
    {trans : StackCotangentTransitivityForComposite g h hX hB hS rel.presentation (hf ▸ pF)}
    (abs : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    {dim : ℤ} (hsm : SmoothAlgebraicStackOfDimension (⟨B, h⟩ : StackOver S) dim)
    (P P₁ : RelativePerfectObstructionTheory f hX hS)
    (j : DerivedCategory.Q.obj P₁.resolution ≅ abs.homotopyFiber.fiber)
    (e : DerivedCategory.Q.obj P.resolution ≅ DerivedCategory.Q.obj P₁.resolution)
    (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS =
      pF.cotangentObject hX hS)
    (a : DmStackGroupAction (G := G) X f)
    {hGX : IsDeligneMumford (groupSchemeActionProduct G ⟨X, f⟩).X}
    {ht : IsDeligneMumford (tripDom (G := G) f)}
    (dW : EquivariantActionGroupoidDescent S G hX a (DerivedCategory.Q.obj P.resolution)
      hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _))
    (dW₁ : EquivariantActionGroupoidDescent S G hX a (DerivedCategory.Q.obj P₁.resolution)
      hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _))
    (dE : EquivariantActionGroupoidDescent S G hX a (DerivedCategory.Q.obj rel.resolution)
      hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _))
    (mark : P₁.presentation = pF) (mark' : P.presentation = P₁.presentation)
    (hi : IsEquivariantDerivedHom hX a dW₁ dE (j.hom ≫ abs.homotopyFiber.inclusion))
    (he : IsEquivariantDerivedHom hX a dW dW₁ e.hom)
    (hj : P₁.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation f =>
      A.cotangentObject hX hS) mark) = j.hom ≫ abs.morphism ≫ eqToHom et)
    (he' : P.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation f =>
      A.cotangentObject hX hS) mark') = e.hom ≫ P₁.morphism) :
    let u := P.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation f =>
      A.cotangentObject hX hS) (mark'.trans mark))
    let r := eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
    ∃ (i : DerivedCategory.Q.obj P.resolution ⟶ DerivedCategory.Q.obj rel.resolution)
      (_ : IsEquivariantDerivedHom hX a dW dE i)
      (δ : rel.presentation.cotangentObject hX hB ⟶ (DerivedCategory.Q.obj P.resolution)⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism (-r)) δ ∈
        distTriang (DerivedCategory (DifferentialStackModules X)) ∧
      ∀ n : ℤ, Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).map
        (biprod.lift i u)) := by
  intro u r
  let j' := e ≪≫ j
  refine ⟨j'.hom ≫ abs.homotopyFiber.inclusion, ?_, ?_⟩
  · rw [show j'.hom = e.hom ≫ j.hom from rfl, Category.assoc]
    rw [isEquivariantDerivedHom_iff] at he hi ⊢
    rw [Functor.map_comp _ e.hom, Functor.map_comp _ e.hom, Category.assoc, hi,
      ← Category.assoc, he, Category.assoc]
  · have hu : u = j'.hom ≫ abs.morphism ≫ eqToHom et := by
      dsimp only [u]
      rw [show j'.hom = e.hom ≫ j.hom from rfl, Category.assoc, ← hj,
        ← Category.assoc, ← he', Category.assoc, eqToHom_trans]
    rw [hu]
    exact markedAbsoluteSquare g h f hf hX hB hS rel pF trans abs hsm P j' et

/-- Transport the original absolute fibre through an arbitrary equivariant
remarking and apply the relative comparisons on each good pair. -/
theorem markedModels_localInputs
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI : Smooth T'.X.hom := splitTorus_smooth (k := ℂ) r
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    stableMapRelativeEquivariantInputs Y T' hT' n β
      (torusStableMapPostcompositionAction Y T' hT' n β)
      (schemeStack_isDeligneMumford S).isAlgebraicStack
      (stableMapLocalProjectionTest Y T hT r ρ n β) := by
  dsimp only
  let S := Spec (CommRingCat.of ℂ)
  let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  unfold stableMapRelativeEquivariantInputs
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_
    (stableMapRelativeMarkedModels Y T hT r ρ n β)
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hb, hall⟩ := hex
  refine ⟨D, hb, ?_⟩
  intro hf pF trans S₁ M base hGX hGY transport
  unfold relativeMarkedArrows at hall
  obtain ⟨a, ha, m, ht, dE, dL, hφ, hr, test⟩ := hall hf pF trans
  refine ⟨a, ha, m, ?_⟩
  unfold equivariantRelativeArrows
  refine ⟨ht, dE, dL, hφ, hr, ?_⟩
  intro abs pot mark j hj hi
  unfold stableMapLocalProjectionTest
  unfold relativeMarkedProjectionTest at test
  refine fun E' e mark' he he' v r₁ r₀ ranks A desc pair Z cover associated => ?_
  obtain ⟨i, hi', δ, hd, hm⟩ := markedProjection_comp abs D.hB_dim E'.underlying pot.underlying
    j e (transport hf pF) _ E'.sourceDescent pot.sourceDescent dE mark mark' hi he hj he'
  have model := test E' (mark'.trans mark) v r₁ r₀ ranks A desc pair Z cover associated
  refine mixedTestStage_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ model ?_
  intro W U L K u φ b comp
  exact markedTestStage_local _ _ _ _ _ _ _ _ _ _ _ _ u φ b comp i hi' δ hd hm

end HodgeAtoms
