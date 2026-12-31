module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_orbit.api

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

variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (T : Grp (Over base)) [Flat T.X.hom]
    {W : StackOver base} (hQ : IsSeparatedDMFiniteType W) (x : StackOver.Hom W M(Y,k,Δ))
    {p' : St M(Y,k,Δ).X ⟶ St P.B} {ψ : (show St M(Y,k,Δ).X ⟶ St P.B from P.p) ≅ p'}
    {actM : DmStackGroupAction (G := T.X) M(Y,k,Δ).X M(Y,k,Δ).toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : actM.smul.vcomp p' = (pr[T.X,M(Y,k,Δ)]).vcomp p'}
    (K₀ : TwoFiberProductActionPackage (M := M(Y,k,Δ)) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M(Y,k,Δ).toBase))
    (mF : EquivariantDmStackMorphism Us(P.p,P.q) (schemeStack Y.scheme) (fst(P.p,P.q).vcomp M(Y,k,Δ).toBase)
      (schemeStackMap Y.structureMap) P.theory.F K₀.action actY)
    (dE : EquivariantActionGroupoidDescent base T.X P.theory.hM actM (DerivedCategory.Q.obj P.theory.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW P.theory K₀.projection mF dE)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (s₀ : DmStackGroupAction (G := T.X) Base(base).X Base(base).toBase)
    (hs₀ : s₀.smul = pr[T.X,Base(base)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y.scheme) Base(base).X (schemeStackMap Y.structureMap) Base(base).toBase
      (schemeStackMap Y.structureMap) actY s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(base)).X)

    {G : Over base} (pt : Over.mk (𝟙 base) ⟶ G)
      (hT : IsDeligneMumford (groupSchemeActionProduct G YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K))

include K₀ hGM hW mF dE src A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS in
seal stableMapDMRealization in
/-- At a given section the relative descent operator carries all the actual marked data. -/
theorem bigJFixed_relative_at :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(base)) (G := T.X) (f := schemeStackMap Y.structureMap) (actX := actY) (actY := s₀)
      p₀ (SDM Y.scheme) (SDM base).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y.scheme) hGY pZ K = dualPullback (SDM Y.scheme) hGY actY.smul K ≫ complexDualMap lin.hom →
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
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap z.left)) (complexDual K) β a b →
      bigJFixed_target_point (SDM Y.scheme) hT pr[G,YS(Y)] act
        (actFst (G := G) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
    let E := DerivedCategory.Q.obj P.theory.pot.resolution
    let J := dmStackDerivedPullback j hGM hQ.1
    let l := dmEtaleDerivedTriangleComparison pM j x.left ep hGM P.theory.hM hQ.1
    let r := dmEtaleDerivedTriangleComparison actM.smul j x.left ea hGM P.theory.hM hQ.1
    bigJFixed_relative_orbit P μ hQ x A₀ φ₀ pt hT act α v
      (l.inv.app E ≫ J.map dE.descentIso.hom ≫ r.hom.app E) := by
  intro Z pZ PY AY lin β hb j ep ea z hj pM u v hv hz hp E J l r
  have hh := bigJFixed_marked_actual P μ T hQ x K₀ hGM hW mF dE src A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS
    pt hT act α a b β hb j ep ea z hj v hv hz hp
  refine (bigJFixed_relative_orbit_iff P μ hQ x A₀ φ₀ pt hT act α v _).mpr ?_
  exact hh.elim fun s hs => ⟨r.inv.app _ ≫ J.map s ≫ l.hom.app _,hs⟩

end HodgeAtoms.Stack
