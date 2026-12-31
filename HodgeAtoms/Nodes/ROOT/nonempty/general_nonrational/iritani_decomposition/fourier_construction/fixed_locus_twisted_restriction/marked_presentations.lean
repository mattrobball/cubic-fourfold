module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_operator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_package
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.linearization_common
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.on_product_eq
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


open scoped MonObj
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

/-- For one common target bundle and its prescribed linearization, the
marked relative point action is dual to the section operator on every
pulled curve realizing the given loop, with all marked evaluations. The
same operator and duality isomorphisms work for all presentations. -/
theorem bigJFixed_marked_presentations {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ} {M W : StackOver S}
    {B C : StackInGroupoids.{0}}
    {p p' : St M.X ⟶ St B} {q : St C ⟶ St B} {ψ : p ≅ p'}
    {actM : DmStackGroupAction (G := T.X) M.X M.toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    {hi : actM.smul.vcomp p' = (pr[T.X,M]).vcomp p'}
    (K₀ : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p p' q ψ actM hi)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom Us(p,q) (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := Us(p,q)) y baseDim M p q fst(p,q) snd(p,q)
      (twoFibreProductComm p q) isTargetLift)
    (hπ : IsProperNodalFamily (M := M.X) (U := Us(p,q)) fst(p,q))
    (mF : EquivariantDmStackMorphism Us(p,q) (schemeStack Y) (fst(p,q).vcomp M.toBase)
      (schemeStackMap y) D.F K₀.action actY)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM actM (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW D K₀.projection mF dE)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap y))
    (s₀ : DmStackGroupAction (G := T.X) Base(S).X Base(S).toBase)
    (hs₀ : s₀.smul = pr[T.X,Base(S)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y) Base(S).X (schemeStackMap y) Base(S).toBase
      (schemeStackMap y) actY s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y,schemeStackMap y⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(S)).X) :
    let Z : StackOver S := ⟨schemeStack Y, schemeStackMap y⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(S)) (G := T.X) (f := schemeStackMap y) (actX := actY) (actY := s₀)
      p₀ (SDM Y) (SDM S).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y) hGY pZ K = dualPullback (SDM Y) hGY actY.smul K ≫ complexDualMap lin.hom →
    ∀ (hQ : IsDeligneMumford W.X)
      (j : St W.X ⟶ St (groupSchemeActionProduct T.X M).X) (τ : St W.X ⟶ St M.X)
      (ep : j ≫ pr[T.X,M] ≅ τ) (ea : j ≫ actM.smul ≅ τ)
      (z : Over.mk (𝟙 S) ⟶ T.X),
      j.vcomp (actFst (G := T.X) M.toBase) = W.toBase.vcomp (schemeStackMap z.left) →
    let pM : St (groupSchemeActionProduct T.X M).X ⟶ St M.X := pr[T.X,M]
    let u := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm
    let U := Us(p,q)
    let π : St U ⟶ St M.X := fst(p,q)
    let ρ : St U ⟶ St C := snd(p,q)
    let eComm := twoFibreProductComm.{0,1} p q
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y) (SDM Y) (SDM S).isAlgebraicStack D.aS
    let φY := φ₀ ≪≫ dmCotangentIdentitySquareIso (SDM Y) (SDM S).isAlgebraicStack (schemeStackMap y) A₀ A
    let L := dmStackDerivedPullback D.F (SDM Y) D.hU
    let V := L.obj (complexDual K)
    let N := (R*(π,D.hM,D.hU)).obj V
    let E := DerivedCategory.Q.obj D.pot.resolution
    let H := dmStackDerivedPullback τ D.hM hQ
    let J := dmStackDerivedPullback j hGM hQ
    let l := dmEtaleDerivedTriangleComparison pM j τ ep hGM D.hM hQ
    let r := dmEtaleDerivedTriangleComparison actM.smul j τ ea hGM D.hM hQ
    ∃ (s : (dmStackDerivedPullback actM.smul D.hM hGM).obj N ⟶
        (dmStackDerivedPullback pM D.hM hGM).obj N)
      (Θ : E ≅ complexDual N)
      (i : H.obj (complexDual N) ≅ complexDual (H.obj N)),
      i.hom = dualPullback D.hM hQ τ N ∧
      (l.inv.app E ≫ J.map dE.descentIso.hom ≫ r.hom.app E) ≫ (H.mapIso Θ ≪≫ i).hom =
        (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap (r.inv.app N ≫ J.map s ≫ l.hom.app N) ∧
      (∀ (s : StackInGroupoids.Hom M.X U)
        (c : Cell(M.X, M.X; Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor, s.vcomp π))
        (r : StackInGroupoids.Hom B C)
        (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
        (a : Cell(M.X, C; s.vcomp ρ, p.vcomp r))
        (_ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eComm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
        {t : StackInGroupoids.Hom M.X (schemeStack Y)} (ε : Cell(M.X, schemeStack Y; s.vcomp D.F, t))
        (dt : Cell(M.X, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp D.b)),
        pullbackToDual D.hM (SDM Y) t K ≫
            complexDualMap (mapValue D.hM D.hU (SDM Y) π D.F s c ε (complexDual K)) ≫ Θ.inv ≫ D.pot.morphism =
          (dmStackDerivedPullback t (SDM Y) D.hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) D.hM (SDM S).isAlgebraicStack D.hB (schemeStackMap y) p t D.b dt A D.pot.presentation).val) ∧
      ∀ {D₀ : StackInGroupoids.{0}} (p₁ : St W.X ⟶ St D₀) (γ₀ : St D₀ ⟶ St B) (c : τ ≫ p ≅ p₁ ≫ γ₀) (η₀ : p₁ ≅ p₁),
    (∀ V x, F(p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫
      F(γ₀,V).map (cellAt η₀.hom V x) = cellAt u.hom V (F(j,V).obj x) ≫
      F(p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x) →
      let π' := pulledCurves γ₀ q
      let Z' := twoFibreProductStack p₁ π'
      let r' : St Z' ⟶ St W.X := fst(p₁,π')
      let θ := pulledFamilyMap p q p₁ τ γ₀ c
      let ε := (λ_ p₁) ≪≫ η₀.symm
      let k₀ := pulledCurveBaseMap π' (𝟙 (St W.X)) ε
      ∀ hZ : IsDeligneMumford Z',
        bigJFixed_curve_action D.hU D.hM hZ hQ (SDM Y) hGY pZ actY.smul (actFst (G := T.X) Z.toBase)
          (W.toBase.vcomp (schemeStackMap z.left)) (complexDual K) β π D.F θ r' τ k₀
          ((ρ_ r').symm ≪≫ (pulledCurveBaseMap_over π' (𝟙 (St W.X)) ε).symm)
          (H.obj N) (Iso.refl _) (r.inv.app N ≫ J.map s ≫ l.hom.app N) := by
  intro Z pZ PY AY lin β hb hQ j τ ep ea z hj pM u U π ρ eComm A φY L V N E H J l r
  obtain ⟨sq,hGU,hGY',hGS',sY,hsY,pY,P',α,s,Θ,i,hα,hs,hi',ht,mark⟩ :=
    bigJFixed_marked_operator T hGM hW D hπ K₀.projection mF dE src hK φY hQ j τ ep ea
  refine ⟨s,Θ,i,hi',ht,mark,?_⟩
  intro D₀ p₁ γ₀ c η₀ hη₀ π' Z' r' θ ε k₀ hZ
  have hl := bigJFixed_linearization_common (X := Z) (Y := Base(S)) (f := schemeStackMap y)
    p₀ (SDM Y) (SDM S).isAlgebraicStack hGY hGS A₀ P₀ pY A P'
    (hs₀.trans hsY.symm) (bigJFixed_onProduct_eq p₀ pY) inferInstance φ₀
  have hc := bigJFixed_marked_package (Q := W) (R := Y) K₀ p₁ τ γ₀ c η₀ j ep ea hη₀ sq
    D.hU D.hM hGU hGM hZ hQ (SDM Y) (schemeStackMap y) hGY actY.smul D.F mF.onProduct
    (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom) z hj
    (mF.onProduct_fst.trans K₀.projection.onProduct_fst.symm) K hK lin β hb α s
  refine hc ?_ hs
  unfold lin
  erw [hl]
  exact hα
end HodgeAtoms.Stack
