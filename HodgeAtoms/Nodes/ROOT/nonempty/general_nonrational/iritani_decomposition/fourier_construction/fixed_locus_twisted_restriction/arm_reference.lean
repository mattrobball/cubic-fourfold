module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_model_moving
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData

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




open TauCeti.SheafOfModules (ringCatSheaf)

variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (F : FppfSliceStack base) (hF : IsSeparatedDMFiniteType (OnBase F))
    (x : StackOver.Hom (OnBase F) M(Y,k,Δ))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
    (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    (v : Cell((OnBase F).X,P.B;x.left.vcomp P.p,x.left.vcomp P.p))
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N L : D[M(Y,k,Δ).X]}
    (r : N ⟶ (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))
    (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (g₀ : St (OnBase F).X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF.1,((dmStackDerivedPullback x.left P.theory.hM hF.1).obj N)))
    (e₂ : Res(F,hF.1,((dmStackDerivedPullback x.left P.theory.hM hF.1).obj
      (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF.1,((dmStackDerivedPullback x.left P.theory.hM hF.1).obj
      (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))

/-- On the fixed stack itself, the full series data and one chart of the domain with a chosen
complement of its fixed summand give a domain action with its three torus clauses, its moving
clause, a fixed summand and a complement of it that is isomorphic to the chosen one. -/
theorem bigJFixed_arm_reference
    (O : RelativeDmCotangentPresentation (X := (OnBase F).X) (S := schemeStack base) (OnBase F).toBase)
    (h : bigJFixed_series_active P μ hF x A₀ φ₀ pt hT act α v J r a tr out F hF.1 x.left
      (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) g₀ e₁ e₂ e₃ Θ)
    {hS : IsAlgebraicStack (schemeStack base)}
    {F₀ : RelativeDmCotangentPresentation (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)}
    {F' : RelativeDmCotangentPresentation ((x.left ≫ P.p : St (OnBase F).X ⟶ St P.B) ≫ P.theory.b)}
    (T' : StackCotangentTransitivityForComposite (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)
      P.theory.b hF.1 P.theory.hB hS F₀ F')
    (y' : T'.pullback ⟶ T'.pullback)
    (h₁ : 𝟙 _ ≫ relativeDmCotangentChangeBaseMap P.theory.b _ T'.chartComparison hF.1 P.theory.hB hS =
      relativeDmCotangentChangeBaseMap P.theory.b _ T'.chartComparison hF.1 P.theory.hB hS ≫
        (dmDerivedPullbackIdentityIso (OnBase F).X hF.1).inv.app (F₀.cotangentObject hF.1 P.theory.hB) ≫
        (RelativeDmCotangentDescent hF.1 hF.1 P.theory.hB P.theory.hB
          (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B) (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B) (𝟙 _) (𝟙 _)
          ((λ_ (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)) ≪≫ v ≪≫
            (ρ_ (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)).symm) F₀ F₀).val)
    (h₂ : ((dmDerivedPullbackIdentityIso (OnBase F).X hF.1).inv.app (F₀.cotangentObject hF.1 P.theory.hB) ≫
        (RelativeDmCotangentDescent hF.1 hF.1 P.theory.hB P.theory.hB
          (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B) (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B) (𝟙 _) (𝟙 _)
          ((λ_ (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)) ≪≫ v ≪≫
            (ρ_ (x.left ≫ P.p : St (OnBase F).X ⟶ St P.B)).symm) F₀ F₀).val) ≫ T'.transitivity =
      T'.transitivity ≫ y'⟦(1 : ℤ)⟧')
    (h₃ : y'⟦(1 : ℤ)⟧' ≫ T'.middle = T'.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧')
    {I B : D[(OnBase F).X]} {P' : Retract I (T'.pullback⟦(1 : ℤ)⟧)}
    (k' : I ⊞ B ≅ T'.pullback⟦(1 : ℤ)⟧)
    (hP' : (let z := y'⟦(1 : ℤ)⟧' -
                derivedUnitAction (Z := (OnBase F).X)
                  (dmMonomialEndo g₀ (1 : TauCeti.SplitTorus.characterGroup (Fin 1)))
                  (T'.pullback⟦(1 : ℤ)⟧)
            bigJFixed_spectral_retract ((z ≫ z) ≫ z ≫ z) P'))
    (hi' : biprod.inl ≫ k'.hom = P'.i) (hr' : k'.inv ≫ biprod.fst = P'.r) :
    ∃ (T₀ X₀ C : D[(OnBase F).X])
      (u₀ : (dmStackDerivedPullback x.left P.theory.hM hF.1).obj N ⟶
        (dmStackDerivedPullback x.left P.theory.hM hF.1).obj N)
      (d₀ : (dmStackDerivedPullback x.left P.theory.hM hF.1).obj
          (DerivedCategory.Q.obj P.theory.pot.resolution) ⟶
        (dmStackDerivedPullback x.left P.theory.hM hF.1).obj
          (DerivedCategory.Q.obj P.theory.pot.resolution))
      (t₀ : (dmStackDerivedPullback x.left P.theory.hM hF.1).obj
          (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack) ⟶
        (dmStackDerivedPullback x.left P.theory.hM hF.1).obj
          (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))
      (y₀ : T₀ ⟶ T₀) (P₀ : Retract X₀ T₀) (k₀ : X₀ ⊞ C ≅ T₀),
      bigJFixed_series_torus P.theory.hM hF.1 F hF.1 x.left x.left
        (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) g₀ e₁ u₀ ∧
      bigJFixed_series_torus P.theory.hM hF.1 F hF.1 x.left x.left
        (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) g₀ e₂ d₀ ∧
      bigJFixed_series_torus P.theory.hM hF.1 F hF.1 x.left x.left
        (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) g₀ e₃ t₀ ∧
      bigJFixed_series_moving u₀ d₀ t₀ y₀ ((dmStackDerivedPullback x.left P.theory.hM hF.1).map a) ∧
      (let q := y₀ -
          derivedUnitAction (Z := (OnBase F).X)
            (dmMonomialEndo g₀ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T₀
       bigJFixed_spectral_retract ((q ≫ q) ≫ q ≫ q) P₀) ∧
      k₀.inv ≫ biprod.fst = P₀.r ∧
      Nonempty (C ≅ B) := by
  obtain ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,-,-,-,mod,-,⟨-,l2,l3⟩,-,-,spl,w1,w2,w3,mov⟩ :=
    bigJFixed_series_model_moving P μ hF x A₀ φ₀ pt hT act α v J r a tr out F hF.1 x.left
      (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) g₀ e₁ e₂ e₃ Θ h O
  have s1 := (bigJFixed_series_torus_iff ..).mp w1 1 (mkSplitTorusWeightSummandsObjData 1 F hF.1 _ e₁)
  have s2 := (bigJFixed_series_torus_iff ..).mp w2 1 (mkSplitTorusWeightSummandsObjData 1 F hF.1 _ e₂)
  have s3 := (bigJFixed_series_torus_iff ..).mp w3 1 (mkSplitTorusWeightSummandsObjData 1 F hF.1 _ e₃)
  obtain ⟨X₀,P₀,hsum⟩ := (bigJFixed_series_split_iff ..).mp spl _ _ _ _ s1 s2 s3
  have hP₀ := ((bigJFixed_series_summand_iff ..).mp hsum).2.1
  obtain ⟨hi,hr,hu⟩ := (bigJFixed_spectral_retract_iff _ _).mp hP₀
  obtain ⟨C,k₀,hk₁,hk₂,-⟩ := bigJFixed_domain_complement P₀ _ hi hr hu
  refine ⟨D.P,X₀,C,u,d,t,y,P₀,k₀,w1,w2,w3,mov,hP₀,hk₂,?_⟩
  obtain ⟨L₁,F₁,T,a₁,j₁,-,ht,hl,-,-⟩ := (bigJFixed_based_model_iff ..).mp mod
  exact @bigJFixed_domain_unique _ _ _ _ _ _ _ _ _ _ _ _ _ T T' _ _ _ a₁ j₁ _ _ _ _
    (bigJFixed_based_triangle (hm := mod) ..) ht hl _ l2 l3 _
    (bigJFixed_loop_map_eq ..).symm _ h₁ h₂ h₃
    _ (bigJFixed_trivial_character_action g₀ D.P)
    _ (bigJFixed_trivial_character_action g₀ (T'.pullback⟦(1 : ℤ)⟧))
    _ _ _ _ (inferInstance : HasBinaryBiproduct X₀ C) (inferInstance : HasBinaryBiproduct I B)
    _ k₀ hP₀ hk₁ hk₂ _ k' hP' hi' hr'

end HodgeAtoms.Stack
