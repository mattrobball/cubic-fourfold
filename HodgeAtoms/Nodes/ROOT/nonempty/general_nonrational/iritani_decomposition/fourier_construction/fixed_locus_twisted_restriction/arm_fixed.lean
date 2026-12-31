module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving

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
    (P : PrestableTheory Y k Δ)
    {K : D[schemeStack Y.scheme]}
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N : D[M(Y,k,Δ).X]}
    (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) 
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (g₀ : St (OnBase F).X ⟶ St (schemeStack (Tor base 1).X.left))
    {X₁ : D[(OnBase F).X]} (N₁ : D[(OnBase F).X])
    (S : Retract X₁ ((dmStackDerivedPullback i₀ P.theory.hM hF).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K)))))

open TauCeti.SheafOfModules (ringCatSheaf)
/-- What an arm gives on its own fixed stack: the fixed sections are the spectral summand of an
action dual to one with the weight one summand of the relative theory, and there is a domain with
the torus weights whose moving part is the cone of the moving parts, with complement `N₁` of its
fixed summand. -/
structure BigJFixedArmFixed : Prop where
  out :
    let H := dmStackDerivedPullback i₀ P.theory.hM hF
    let E := DerivedCategory.Q.obj P.theory.pot.resolution
    let K₀ := J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack
    let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
    let V := (R*(π₀,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj E) e₂
    (∃ (σ : SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X]))
      (i : H.obj (complexDual V) ≅ complexDual (H.obj V))
      (a₀ : H.obj E ⟶ H.obj E) (b₀ : H.obj V ⟶ H.obj V),
      i.hom = dualPullback P.theory.hM hF i₀ V ∧
      a₀ ≫ (H.mapIso Θ ≪≫ i).hom = (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap b₀ ∧
      bigJFixed_spectral_retract (a₀ - derivedUnitAction (Z := (OnBase F).X) σ _) (W₂.split 1) ∧
      bigJFixed_spectral_retract (b₀ - derivedUnitAction (Z := (OnBase F).X) σ _) S) ∧
    ∃ (T₀ X₀ B : D[(OnBase F).X]) (u₀ : H.obj N ⟶ H.obj N) (d₀ : H.obj E ⟶ H.obj E)
      (t₀ : H.obj K₀ ⟶ H.obj K₀) (y₀ : T₀ ⟶ T₀) (P₀ : Retract X₀ T₀) (k₀ : X₀ ⊞ B ≅ T₀),
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₁ u₀ ∧
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₂ d₀ ∧
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₃ t₀ ∧
      bigJFixed_series_moving u₀ d₀ t₀ y₀ (H.map a) ∧
      (let q := y₀ -
          derivedUnitAction (Z := (OnBase F).X)
            (dmMonomialEndo g₀ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T₀
       bigJFixed_spectral_retract ((q ≫ q) ≫ q ≫ q) P₀) ∧
      k₀.inv ≫ biprod.fst = P₀.r ∧ Nonempty (B ≅ N₁)

end HodgeAtoms.Stack
