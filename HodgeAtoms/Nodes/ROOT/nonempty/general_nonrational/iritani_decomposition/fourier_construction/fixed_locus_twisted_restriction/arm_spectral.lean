module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sections_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_projector_pull
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)


variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))
    {N K₀ L : D[M(Y,k,Δ).X]}
    (r : N ⟶ K₀) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w₁ : St W.X ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ x.left) (g₁ : St W.X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj K₀)))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))


open TauCeti.SheafOfModules (ringCatSheaf)

/-- The fixed summand of the sections of an arm, pulled back to a test stack, is the
spectral summand of any action on the pulled back sections which is dual to an
action on the theory with the torus weights. -/
theorem bigJFixed_arm_spectral (hK : IsBundleComplex K) :
  let H := dmStackDerivedPullback x.left P.theory.hM hQ.1
  let H₀ := dmStackDerivedPullback i₀ P.theory.hM hF
  let J := dmStackDerivedPullback w₁ hF hQ.1
  let E := DerivedCategory.Q.obj P.theory.pot.resolution
  let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
  let V := (R*(π₀,P.theory.hM,P.theory.hU)).obj
    ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
  let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF (H₀.obj E) e₂
  let cmp := dmEtaleDerivedTriangleComparison i₀ w₁ x.left c₁ hF P.theory.hM hQ.1
  let ω := dmMonomialEndo g₁ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
  ∀ {B : D[(OnBase F).X]} (S : Retract B (H₀.obj V))
    (i : H₀.obj (complexDual V) ≅ complexDual (H₀.obj V))
    (a₀ : H₀.obj E ⟶ H₀.obj E) (b₀ : H₀.obj V ⟶ H₀.obj V)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X])),
    i.hom = dualPullback P.theory.hM hF i₀ V →
    a₀ ≫ (H₀.mapIso Θ ≪≫ i).hom = (H₀.mapIso Θ ≪≫ i).hom ≫ complexDualMap b₀ →
    bigJFixed_spectral_retract (a₀ - derivedUnitAction (Z := (OnBase F).X) σ _) (W₂.split 1) →
    bigJFixed_spectral_retract (b₀ - derivedUnitAction (Z := (OnBase F).X) σ _) S →
  ∀ (d : H.obj E ⟶ H.obj E) (s : H.obj V ⟶ H.obj V)
    (i' : H.obj (complexDual V) ≅ complexDual (H.obj V)),
    i'.hom = dualPullback P.theory.hM hQ.1 x.left V →
    d ≫ (H.mapIso Θ ≪≫ i').hom = (H.mapIso Θ ≪≫ i').hom ≫ complexDualMap s →
    bigJFixed_series_torus P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₁ e₂ d →
    bigJFixed_spectral_retract (s - derivedUnitAction (Z := W.X) ω _) ((S.map J).trans (cmp.app V).retract) := by
  intro H H₀ J E π₀ V W₂ cmp ω B S i a₀ b₀ σ hi ha hp hs d s i' hi' eq spec
  exact bigJFixed_section_projector_pull P.theory.hM hF hQ.1 i₀ w₁ x.left c₁ Θ
    (W₂.split 1) S i i' hi hi' a₀ b₀ σ ha hp hs d s ω
    (bigJFixed_sections_perfect P hQ.1 x.left hK) eq ((bigJFixed_series_torus_iff ..).mp spec 1 W₂)

end HodgeAtoms.Stack
