module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api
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
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (T : Grp (Over base))
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (x : StackOver.Hom Q M(Y,k,Δ))
    {p' : St M(Y,k,Δ).X ⟶ St P.B} {ψ : (show St M(Y,k,Δ).X ⟶ St P.B from P.p) ≅ p'}
    {actM : DmStackGroupAction (G := T.X) M(Y,k,Δ).X M(Y,k,Δ).toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : actM.smul.vcomp p' = (pr[T.X,M(Y,k,Δ)]).vcomp p'}
    (K₀ : TwoFiberProductActionPackage (M := M(Y,k,Δ)) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
    (mF : EquivariantDmStackMorphism Us(P.p,P.q) (schemeStack Y.scheme) (fst(P.p,P.q).vcomp M(Y,k,Δ).toBase)
      (schemeStackMap Y.structureMap) P.theory.F K₀.action actY)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (K : D[schemeStack Y.scheme]) (hK : IsBundleComplex K)
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj K ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj K)

include K₀ hGM mF hK in
seal stableMapDMRealization in
/-- The intermediate orbit at a section of a family uses the restriction
of the normalized loop and the original group action. -/
theorem bigJFixed_middle_section :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    ∀ β : AY.obj K ⟶ PY.obj K,
    ∀ {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X) (s w : St Q.X ⟶ St W)
      (us : s ≫ l ≅ 𝟙 (St Q.X))
      (j : St W ⟶ St (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
      (ep : j ≫ pr[T.X,M(Y,k,Δ)] ≅ l ≫ x.left) (ea : j ≫ actM.smul ≅ l ≫ x.left)
      (z : Over.mk (𝟙 base) ⟶ T.X),
      (s.vcomp j).vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) = Q.toBase.vcomp (schemeStackMap z.left) →
    let pM : St (groupSchemeActionProduct T.X M(Y,k,Δ)).X ⟶ St M(Y,k,Δ).X := pr[T.X,M(Y,k,Δ)]
    let u := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm
    ∀ u₀ : (l ≫ x.left) ≫ P.p ≅ (l ≫ x.left) ≫ P.p,
      bigJFixed_normalized_loop P.p pM actM.smul u j (l ≫ x.left) ep ea w u₀ →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) K β a b →
    let η := (α_ l x.left P.p).symm ≪≫ u₀ ≪≫ (α_ l x.left P.p)
    let v := bigJFixed_section_loop us (x.left ≫ P.p) η
    ∃ (A : D[Q.X]) (d : A ⟶ A)
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj K)),
      bigJFixed_marked_orbit hQ K z hGY actY.smul β x P μ v A d w := by
  intro Z pZ PY AY β W l s w us j ep ea z hj pM u u₀ h₀ hz η v
  let d := (α_ s l x.left).symm ≪≫ whiskerRightIso us x.left ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left)
  let ep' := (α_ s j pM) ≪≫ whiskerLeftIso s ep ≪≫ d
  let ea' := (α_ s j actM.smul) ≪≫ whiskerLeftIso s ea ≪≫ d
  refine bigJFixed_middle_orbit P μ T hQ x K₀ hGM mF hGY K hK z hGY actY.smul β a b
    β (s ≫ j) ep' ea' z hj v ?_ hz hz
  unfold v
  rw [bigJFixed_section_loop_eq]
  refine bigJFixed_domain_slice l s us P.p pM actM.smul u j x.left ep ea
    (x.left ≫ P.p) (𝟙 _) (ρ_ _).symm η ?_
  have H := @((bigJFixed_normalized_loop_iff ..).mp h₀).2
  refine (@H _ _ _ _ η).mpr ?_
  apply Iso.ext
  ext V y
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ cellAt u₀.hom V y ≫ 𝟙 _) =
    cellAt u₀.hom V y ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp,Category.comp_id]

end HodgeAtoms.Stack
