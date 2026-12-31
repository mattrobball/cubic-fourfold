module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_package
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_sections
import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares_exist
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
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
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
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
    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj K ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj K)
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj K ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj K)

include K₀ hGM mF hK in
seal stableMapDMRealization in
/-- Every intermediate prefix has an orbit on its marked section model
for the prescribed target bundle and point action. -/
theorem bigJFixed_middle_orbit :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    ∀ β : AY.obj K ⟶ PY.obj K,
    ∀ (j : St W.X ⟶ St (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
      (ep : j ≫ pr[T.X,M(Y,k,Δ)] ≅ x.left) (ea : j ≫ actM.smul ≅ x.left)
      (z : Over.mk (𝟙 base) ⟶ T.X),
      j.vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) = W.toBase.vcomp (schemeStackMap z.left) →
    let pM : St (groupSchemeActionProduct T.X M(Y,k,Δ)).X ⟶ St M(Y,k,Δ).X := pr[T.X,M(Y,k,Δ)]
    let u := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm

    ∀ (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      bigJFixed_domain_loop P.p pM actM.smul u j x.left ep ea (x.left.vcomp P.p)
        (𝟙 (St P.B)) (ρ_ _).symm v →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) K β a b →
      bigJFixed_target_point (SDM Y.scheme) hT pr[G,YS(Y)] act
        (actFst (G := G) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) K α a b →
    ∃ (A : D[W.X]) (d : A ⟶ A)
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom W.X (schemeStack Y.scheme)),
        Cell(W.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (A ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj K)),
      bigJFixed_marked_orbit hQ K pt hT act α x P μ v A d w := by
  intro Z pZ PY AY β j ep ea z hj pM u v hv hz hp
  let U : StackOver base := ⟨Us(P.p,P.q), fst(P.p,P.q).vcomp M(Y,k,Δ).toBase⟩
  have hGU := groupSchemeActionProduct_isDeligneMumford T U P.theory.hU
  obtain ⟨sq⟩ := dmActionCartesianSquaresExist (C := U) (M := M(Y,k,Δ)) K₀.projection
  let χ := (dmDerivedPullbackSquareOfTwoCell P.theory.F K₀.action.smul actY.smul mF.onProduct
    (eqc mF.smul_hom) (SDM Y.scheme) P.theory.hU hGY hGU).hom.app K ≫
    (dmStackDerivedPullback mF.onProduct hGY hGU).map β ≫
    (dmDerivedPullbackSquareOfTwoCell P.theory.F pr[T.X,U] pZ mF.onProduct
      (eqc mF.onProduct_snd.symm) (SDM Y.scheme) P.theory.hU hGY hGU).inv.app K
  obtain ⟨s,hs⟩ := bigJFixed_marked_sections sq.projection sq.action P.theory.hU P.theory.hM
    hGU hGM (bigJFixed_universal_nodal P)
    (isBundleComplex_pullback P.theory.hU (SDM Y.scheme) P.theory.F hK) χ
  let N := (R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
    ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj K)
  let l := dmEtaleDerivedTriangleComparison pM j x.left ep hGM P.theory.hM hQ.1
  let r := dmEtaleDerivedTriangleComparison actM.smul j x.left ea hGM P.theory.hM hQ.1
  let d := r.inv.app N ≫ (dmStackDerivedPullback j hGM hQ.1).map s ≫ l.hom.app N
  obtain ⟨w,hm,_⟩ := bigJFixed_actual_values hQ K x P μ
  refine ⟨_,d,w,bigJFixed_actual_orbit hQ K pt hT act α x P μ v _ d w z hGY actY.smul β
    a b hz hp (Iso.refl _) hm ?_⟩
  intro D q γ c η hc π V π₀ θ group point ι hV
  exact bigJFixed_middle_package (Q := W) (R := Y.scheme) K₀ q x.left γ c η j ep ea
    (bigJFixed_actual_loop _ _ _ _ _ _ _ _ _ hv q γ c η hc) sq
    P.theory.hU P.theory.hM hGU hGM hV hQ.1 (SDM Y.scheme) (schemeStackMap Y.structureMap)
    hGY actY.smul P.theory.F mF.onProduct (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom)
    z hj (mF.onProduct_fst.trans K₀.projection.onProduct_fst.symm) K β s hs

end HodgeAtoms.Stack
