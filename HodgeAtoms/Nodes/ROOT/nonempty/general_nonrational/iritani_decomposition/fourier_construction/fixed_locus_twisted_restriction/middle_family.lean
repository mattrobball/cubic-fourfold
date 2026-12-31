module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_loops.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loops.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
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
/-- At the original group, the loops obtained by specialization of normalized
family loops have marked orbits on the given intermediate model. -/
theorem bigJFixed_middle_family :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    ∀ β : AY.obj K ⟶ PY.obj K,
    ∀ {W : StackInGroupoids.{0}} (l : St W ⟶ St Q.X) (s w : St Q.X ⟶ St W)
      (us : s ≫ l ≅ 𝟙 (St Q.X))
      (t : St W ⟶ St (schemeStack T.X.left))
      (j : St W ⟶ St (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
      (_ep : j ≫ pr[T.X,M(Y,k,Δ)] ≅ l ≫ x.left)
      (_hj₀ : j.vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) = t)
      (z : Over.mk (𝟙 base) ⟶ T.X),
      s.vcomp t = Q.toBase.vcomp (schemeStackMap z.left) →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) K β a b →
    ∃ V, bigJFixed_section_loops l w us actY t x P V ∧
    ∀ v, V v →
    ∃ (A : D[Q.X]) (d : A ⟶ A)
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj K)),
      bigJFixed_marked_orbit hQ K z hGY actY.smul β x P μ v A d w := by
  intro Z pZ PY AY β W l s w us t j ep hj₀ z hj hz
  let pM : St (groupSchemeActionProduct T.X M(Y,k,Δ)).X ⟶ St M(Y,k,Δ).X := pr[T.X,M(Y,k,Δ)]
  let u := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm
  let R := fun v => ∃ ea : j ≫ actM.smul ≅ l ≫ x.left,
    bigJFixed_normalized_loop P.p pM actM.smul u j (l ≫ x.left) ep ea w v
  let V := fun v => ∃ u₀, R u₀ ∧ bigJFixed_section_loop us (x.left ≫ P.p)
    ((α_ l x.left P.p).symm ≪≫ u₀ ≪≫ (α_ l x.left P.p)) = v
  refine ⟨V,(bigJFixed_section_loops_iff ..).mpr ⟨R,?_,fun _ => Iff.rfl⟩,?_⟩
  · have hId : groupSchemeActionProductChangeGroup (𝟙 T.X) Z =
        Pseudofunctor.StrongTrans.id (St (groupSchemeActionProduct T.X Z).X) := by
      apply equivariantLinearization_hbq_action_product_hom_ext (S := base) (G := T.X) (toBase := Z.toBase)
      · refine (groupSchemeActionProductChangeGroup_fst (𝟙 T.X) Z).trans ?_
        rw [Over.id_left, schemeStackMap_id_eq]
        exact (Category.comp_id (obj := StackInGroupoids.{0}) _).trans
          (Category.id_comp (obj := StackInGroupoids.{0}) _).symm
      · exact (groupSchemeActionProductChangeGroup_snd (𝟙 T.X) Z).trans
          (Category.id_comp (obj := StackInGroupoids.{0}) (X := (groupSchemeActionProduct T.X Z).X)
            (Y := Z.X) pr[T.X,Z]).symm
    refine (bigJFixed_family_loops_iff ..).mpr
      ⟨T.X,inferInstance,actY,𝟙 T.X,?_,p',ψ,actM,hi,K₀,mF,j,ep,?_,fun _ => Iff.rfl⟩
    · rw [hId]
      exact (Category.id_comp (obj := StackInGroupoids.{0}) _).symm
    · rw [hj₀, Over.id_left, schemeStackMap_id_eq]
      exact Category.comp_id (obj := StackInGroupoids.{0}) _
  · rintro _ ⟨u₀,⟨ea,h₀⟩,rfl⟩
    refine bigJFixed_middle_section P μ T hQ x K₀ hGM mF hGY K hK a b β l s w us j ep ea z ?_ u₀ h₀ hz
    exact (Category.assoc (obj := StackInGroupoids.{0}) s j (actFst (G := T.X) M(Y,k,Δ).toBase)).trans
      ((congrArg (fun f => s.vcomp f) hj₀).trans hj)

end HodgeAtoms.Stack
