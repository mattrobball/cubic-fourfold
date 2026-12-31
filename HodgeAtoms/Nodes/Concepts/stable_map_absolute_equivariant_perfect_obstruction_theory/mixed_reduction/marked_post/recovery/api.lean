module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_with_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_lin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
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


/-- A marked postcomposition source supplies a common pairing that recovers the whole obstruction morphism and the tangent actions at all test points. -/
theorem bigJFixed_marked_recovery {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    {u : StackInGroupoids.Hom U (schemeStack S)}
    {actU : DmStackGroupAction (G := T.X) U u}
    {actM : DmStackGroupAction (G := T.X) M.X M.toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hW : IsDeligneMumford (tripDom (G := T.X) M.toBase))
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (hπ : IsProperNodalFamily π)
    (mπ : EquivariantDmStackMorphism U M.X u M.toBase π actU actM)
    (mF : EquivariantDmStackMorphism U (schemeStack Y) u (schemeStackMap y) D.F actU actY)
    (dE : EquivariantActionGroupoidDescent S T.X D.hM actM (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM hW D mπ mF dE)
    {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    (φY : K ≅ (RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y)
      (SDM Y) (SDM S).isAlgebraicStack D.aS).cotangentObject (SDM Y) (SDM S).isAlgebraicStack) :
    let X : StackOver S := ⟨U,u⟩
    let Z : StackOver S := ⟨schemeStack Y, schemeStackMap y⟩
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y) (SDM Y) (SDM S).isAlgebraicStack D.aS
    let L := dmStackDerivedPullback D.F (SDM Y) D.hU
    let V := L.obj (complexDual K)
    let N := (R*(π,D.hM,D.hU)).obj V
    let E := DerivedCategory.Q.obj D.pot.resolution
    ∃ Θ : E ≅ complexDual N,
    bigJFixed_curve_recovery D A φY Θ ∧
    ∀ {W : StackInGroupoids.{0}} (hQ : IsDeligneMumford W)
    (j : StackInGroupoids.Hom W (groupSchemeActionProduct T.X M).X)
    (τ : StackInGroupoids.Hom W M.X)
    (ep : Cell(W,M.X;j.vcomp pr[T.X,M],τ)) (ea : Cell(W,M.X;j.vcomp actM.smul,τ)),
    ∃ (sq : DmActionCartesianSquares (C := X) (M := M) mπ)
      (hGU : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
      (hGY : IsDeligneMumford (groupSchemeActionProduct T.X Z).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(S)).X)
      (sY : DmStackGroupAction (G := T.X) Base(S).X Base(S).toBase)
      (_hs : sY.smul = pr[T.X,Base(S)])
      (pY : EquivariantDmStackMorphism Z.X Base(S).X Z.toBase Base(S).toBase Z.toBase actY sY)
      (P' : RelativeDmCotangentPresentation pY.onProduct),
    let pZ : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X (schemeStack Y) := pr[T.X,Z]
    let pX : StackInGroupoids.Hom (groupSchemeActionProduct T.X X).X U := pr[T.X,X]
    let linY := dmCotangentTorusLinearization (X := Z) (Y := Base(S)) (G := T.X) (f := schemeStackMap y) (actX := actY) (actY := sY) pY (SDM Y) (SDM S).isAlgebraicStack
        hGY hGS A P' inferInstance
    let PY := dmStackDerivedPullback pZ (SDM Y) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φY ≪≫ linY ≪≫ AY.mapIso φY.symm
    let P := dmStackDerivedPullback pX D.hU hGU
    let Q := dmStackDerivedPullback actU.smul D.hU hGU
    let d := fixedObstructionDescentIso D.F mF.onProduct pZ actY.smul
      pX actU.smul (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom) (SDM Y) D.hU hGY hGU K lin
    let b := dualPullback (SDM Y) D.hU D.F K
    let pM : StackInGroupoids.Hom (groupSchemeActionProduct T.X M).X M.X := pr[T.X,M]
    let H := dmStackDerivedPullback τ D.hM hQ
    let J := dmStackDerivedPullback j hGM hQ
    let l := dmEtaleDerivedTriangleComparison pM j τ ep hGM D.hM hQ
    let r := dmEtaleDerivedTriangleComparison actM.smul j τ ea hGM D.hM hQ
    ∃ (α : Q.obj V ⟶ P.obj V)
      (s : (dmStackDerivedPullback actM.smul D.hM hGM).obj N ⟶
        (dmStackDerivedPullback pM D.hM hGM).obj N)
      (i : H.obj (complexDual N) ≅ complexDual (H.obj N)),
      α ≫ P.map b ≫ dualPullback D.hU hGU pX (L.obj K) =
        Q.map b ≫ dualPullback D.hU hGU actU.smul (L.obj K) ≫ complexDualMap d.hom ∧
      s ≫ nodalCartesianDerivedComparison sq.projection D.hU D.hM hGU hGM V =
        nodalCartesianDerivedComparison sq.action D.hU D.hM hGU hGM V ≫
          (R*(mπ.onProduct,hGM,hGU)).map α ∧
      i.hom = dualPullback D.hM hQ τ N ∧
      (l.inv.app E ≫ J.map dE.descentIso.hom ≫ r.hom.app E) ≫ (H.mapIso Θ ≪≫ i).hom =
        (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap (r.inv.app N ≫ J.map s ≫ l.hom.app N) ∧
      ∀ (s : StackInGroupoids.Hom M.X U)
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
            (RelativeDmCotangentDescent (SDM Y) D.hM (SDM S).isAlgebraicStack D.hB (schemeStackMap y) p t D.b dt A D.pot.presentation).val := by

  intro X Z A L V N E
  obtain ⟨A₀,hGU,hGY,hGS,hZ,sY,hsY,pY,P',dA,sq,d,ψ,eE,hA,heE,hψ,hmE⟩ := src
  obtain ⟨j₀,dP,hj,hp,hj'⟩ := hA
  let i₀ := j₀ ≪≫ L.mapIso φY.symm
  have hd : i₀.hom ≫ L.map φY.hom = j₀.hom := by
    change (j₀.hom ≫ L.map φY.inv) ≫ L.map φY.hom = j₀.hom
    erw [Category.assoc, ← L.map_comp, φY.inv_hom_id, L.map_id, Category.comp_id]
  obtain ⟨Θ,hΘ,recovery,mark⟩ := bigJFixed_marked_with_recovery y baseDim M p q π ρ eComm D hπ
    A hK φY i₀ d ψ eE (by erw [← Category.assoc, hd]; exact hj) heE hψ
  refine ⟨Θ,recovery,?_⟩
  intro W hQ j τ ep ea
  refine ⟨sq,hGU,hGY,hGS,sY,hsY,pY,P',?_⟩
  intro pZ pX lin' PY AY lin P Q d₀ b pM H J l r
  have he := (isEquivariantDerivedHom_iff ..).mp hj'
  rw [hp] at he
  obtain ⟨α,hα,hb⟩ := bigJFixed_marked_lin D.hU hGU (SDM Y) hGY D.F mF.onProduct
    pZ actY.smul pX actU.smul (eqc mF.onProduct_snd.symm) (eqc mF.smul_hom)
    hK φY lin' j₀ dA.descentIso he
  obtain ⟨s,hs⟩ := bigJFixed_marked_sections sq.projection sq.action D.hU D.hM hGU hGM hπ
    (isBundleComplex_pullback D.hU (SDM Y) D.F (complexDual_isBundleComplex hK)) α.hom
  obtain ⟨i,hi,ht⟩ := bigJFixed_marked_point mπ D.hU D.hM hGU hGM sq hZ hW D.system D.hc
    A₀ dA eE dE hmE V (i₀.hom ≫ pullbackToDual D.hU (SDM Y) D.F K) α s hb hs Θ hΘ
    hQ j τ ep ea (bigJFixed_nodal_dualPullback D.hM D.hU hQ hπ D.F τ (complexDual_isBundleComplex hK))
  exact ⟨α.hom,s,i,hα,hs,hi,ht,mark⟩
end HodgeAtoms.Stack
