module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_family_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_model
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
attribute [local irreducible] instCategoryDerivedCategory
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
local notation "Tor₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    [ModObj (Tor₁).X Y.over]
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) (x : StackOver.Hom Q M(Y,k,Δ))
    (hx : Nonempty (GeometricPoint Q.X))
    (hGY : IsDeligneMumford (groupSchemeActionProduct (Tor₁).X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (K : D[schemeStack Y.scheme]) (hK : IsBundleComplex K)
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj K ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj K)

include hx hK in
seal stableMapDMRealization in
/-- On a nonempty test stack one prestable theory supports all the intermediate
orbits, independently of the choice of curve model. -/
theorem bigJFixed_middle_natural :
    let actY := (schemeTargetAction Tor₁ Y.over).choose
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct (Tor₁).X Z).X ⟶ St (schemeStack Y.scheme) := pr[(Tor₁).X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    ∀ β : AY.obj K ⟶ PY.obj K,
    ∀ {W : StackOver base} (l : StackOver.Hom W Q) (s w : St Q.X ⟶ St W.X)
      (us : s ≫ l.left ≅ 𝟙 (St Q.X))
      (t : StackOver.Hom W (schemeOverStack (Tor₁).X))
      (z : Over.mk (𝟙 base) ⟶ (Tor₁).X),
      s.vcomp t.left = Q.toBase.vcomp (schemeStackMap z.left) →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := (Tor₁).X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) K β a b →
    ∃ P : PrestableTheory Y k Δ, ∀ μ : P.CurveModel,
    ∃ V, bigJFixed_section_loops l.left w us actY t.left x P V ∧
    ∀ v, V v →
    ∃ (A : D[Q.X]) (d : A ⟶ A)
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj K)),
      bigJFixed_marked_orbit hQ K z hGY actY.smul β x P μ v A d w := by
  intro actY Z pZ PY AY β W l s w us t z hj hz
  obtain ⟨o⟩ := hx
  have hm : Nonempty (GeometricPoint M(Y,k,Δ).X) :=
    ⟨{ K := o.K, point := o.point.vcomp x.left }⟩
  obtain ⟨P,p',ψ,actM,hi,K₀,⟨mF⟩⟩ := bigJFixed_middle_model Y k Δ hm
  have hGM := groupSchemeActionProduct_isDeligneMumford Tor₁ M(Y,k,Δ) P.theory.hM
  exact ⟨P,fun μ => bigJFixed_middle_family_over P μ Tor₁ hQ x K₀ hGM mF hGY K hK
    a b β l s w us t z hj hz⟩

end HodgeAtoms.Stack
