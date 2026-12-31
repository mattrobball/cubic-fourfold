module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_model_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_spectral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_moving_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_to_domain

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
    (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase)
    {N L : D[M(Y,k,Δ).X]}
    (r : N ⟶ (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack)) (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
    (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (F : FppfSliceStack base) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M(Y,k,Δ).X) (w₁ : St W.X ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ x.left) (g₁ : St W.X ⟶ St (schemeStack (Tor base 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
    (e₃ : Res(F,hF,((dmStackDerivedPullback i₀ P.theory.hM hF).obj (J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack))))
    (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅
      complexDual ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (O : RelativeDmCotangentPresentation W.toBase) (g : St (OnBase F).X ⟶ St P.B)
    {X₁ N₁ : D[(OnBase F).X]}
    (S : Retract X₁ ((dmStackDerivedPullback i₀ P.theory.hM hF).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K)))))


open TauCeti.SheafOfModules (ringCatSheaf)
/-- The full series data at a test stack give everything an arm has to supply there, once the
fixed summand of the sections and one complement of the fixed summand of the domain are known on
the fixed stack. -/
theorem bigJFixed_arm_test_of_active (hK : IsBundleComplex K)
    (h : bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ)
    (cg : i₀ ≫ P.p ≅ g)
    (g₀ : St (OnBase F).X ⟶ St (schemeStack (Tor base 1).X.left))
    (σ : SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[(OnBase F).X])) :
    let H := dmStackDerivedPullback i₀ P.theory.hM hF
    let E := DerivedCategory.Q.obj P.theory.pot.resolution
    let K₀ := J.cotangentObject P.theory.hM (SDM base).isAlgebraicStack
    let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
    let V := (R*(π₀,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF (H.obj E) e₂
    ∀ (i : H.obj (complexDual V) ≅ complexDual (H.obj V))
      (a₀ : H.obj E ⟶ H.obj E) (b₀ : H.obj V ⟶ H.obj V),
      i.hom = dualPullback P.theory.hM hF i₀ V →
      a₀ ≫ (H.mapIso Θ ≪≫ i).hom = (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap b₀ →
      bigJFixed_spectral_retract (a₀ - derivedUnitAction (Z := (OnBase F).X) σ _) (W₂.split 1) →
      bigJFixed_spectral_retract (b₀ - derivedUnitAction (Z := (OnBase F).X) σ _) S →
    ∀ {T₀ X₀ B : D[(OnBase F).X]} (u₀ : H.obj N ⟶ H.obj N) (d₀ : H.obj E ⟶ H.obj E)
      (t₀ : H.obj K₀ ⟶ H.obj K₀) (y₀ : T₀ ⟶ T₀) (P₀ : Retract X₀ T₀) (k₀ : X₀ ⊞ B ≅ T₀),
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₁ u₀ →
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₂ d₀ →
      bigJFixed_series_torus P.theory.hM hF F hF i₀ i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) g₀ e₃ t₀ →
      bigJFixed_series_moving u₀ d₀ t₀ y₀ (H.map a) →
      (let q := y₀ -
          derivedUnitAction (Z := (OnBase F).X)
            (dmMonomialEndo g₀ (1 : TauCeti.SplitTorus.characterGroup (Fin 1))) T₀
       bigJFixed_spectral_retract ((q ≫ q) ≫ q ≫ q) P₀) →
      k₀.inv ≫ biprod.fst = P₀.r →
      Nonempty (B ≅ N₁) →
    BigJFixedArmTest P μ hQ x A₀ φ₀ pt hT act α v J (L := L) a F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ O g N₁ S := by
  intro H E K₀ π₀ V W₂ i a₀ b₀ hi ha hp hs T₀ X₀ B u₀ d₀ t₀ y₀ P₀ k₀ m₁ m₂ m₃ mov₀ s₀ r₀ iso
  obtain ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,⟨i',hi',hΘ⟩,hd,orb,mod,eqv,dom,h1,h2,spl,w1,w2,w3,mov⟩ :=
    bigJFixed_series_model_moving P μ hQ x A₀ φ₀ pt hT act α v J r a tr out F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ Θ h O
  refine ⟨u,d,t,s,ev,Θx,D,y,c,j,φ,⟨i',hi',hΘ⟩,hd,orb,mod,eqv,dom,h1,h2,spl,w1,w2,w3,?_,?_,?_⟩
  · exact bigJFixed_based_to_domain hQ A₀ φ₀ P x (Iso.refl _) v D.t D.l D.ψ O D.p D.m mod (w₁ ≫ g)
      ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁.symm P.p) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) w₁ i₀ P.p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w₁ cg)
  · subst hΘ
    exact bigJFixed_arm_spectral P hQ x F hF i₀ w₁ c₁ g₁ e₂ Θ hK S i a₀ b₀ σ hi ha hp hs d s i' hi' hd w2
  · intro X₄ N₄ P₄ k₄ s₄ r₄
    obtain ⟨f⟩ := iso
    obtain ⟨f'⟩ := bigJFixed_arm_moving_pull P.theory.hM hQ.1 F hF i₀ x.left w₁ c₁ g₀ g₁ e₁ e₂ e₃ a
      u₀ d₀ t₀ y₀ m₁ m₂ m₃ mov₀ P₀ k₀ s₀ r₀ u d t y w1 w2 w3 mov P₄ k₄ s₄ r₄
    exact ⟨(dmStackDerivedPullback w₁ hF hQ.1).mapIso f.symm ≪≫ f'⟩

end HodgeAtoms.Stack
