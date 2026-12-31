module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_spectral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_derived
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory.Sheaf
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules MonoidalCategory CartesianMonoidalCategory
open scoped ZeroObject MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "FLF(" X "," M ")" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))) M
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The tangent node action and its character retracts, with the fixed pair given by the transpose of cotangent descent. -/
theorem bigJFixed_node_transpose (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (t : 𝟙_ (Over S) ⟶ (T₀).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (ht2 : (ClosedPointAction.pointsEquiv t).val = (2 : ℂ) ^ (χ ⟨0⟩))
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    {M : DifferentialStackModules (schemeStack Y.scheme)} {N : DifferentialStackModules (schemeStack F.scheme)}
    (hM : FLF(schemeStack Y.scheme,M)) (hN : FLF(schemeStack F.scheme,N)) :
    ∀ (z : Over.mk (𝟙 S) ⟶ (splitTorusOver S (ULift.{0} (Fin 1))).X),
      (∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial S v) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0)) →
    let X : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let _Z : StackOver S := ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
    let hX := schemeStack_isDeligneMumford Y.scheme
    let hF := schemeStack_isDeligneMumford F.scheme
    let hS := schemeStack_isDeligneMumford S
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let a := (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)
    let u := schemeStackMap a.left
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack F.scheme).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) (g.vcomp (schemeStackMap Y.structureMap)) ((schemeStackMap F.structureMap).vcomp b))
      (_φX : (L((schemeStack Y.scheme))).obj M ≅ AX.cotangentObject hX hS.isAlgebraicStack)
      (_φF : (L((schemeStack F.scheme))).obj N ≅ AF.cotangentObject hF hS.isAlgebraicStack),
    ∀ (eu : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor)) (u.vcomp X.toBase) (X.toBase.vcomp b)),
    let du := (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack
      X.toBase X.toBase u b eu AX AX).val
    let K := AX.cotangentObject hX hS.isAlgebraicStack
    ∀ {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
      (p q : StackInGroupoids.Hom Z (schemeStack Y.scheme))
      (w : StackInGroupoids.Hom (schemeStack Y.scheme) Z)
      (ep : Cell(schemeStack Y.scheme,schemeStack Y.scheme; w.vcomp p,
        𝟙 (schemeStack Y.scheme).toSchPseudofunctor))
      (ea : Cell(schemeStack Y.scheme,schemeStack Y.scheme; w.vcomp q,u))
      (θ : (dmStackDerivedPullback p hX hZ).obj K ≅ (dmStackDerivedPullback q hX hZ).obj K),
      (dmEtaleDerivedTriangleComparison q w u ea hZ hX hX).hom.app K ≫ du =
        (dmStackDerivedPullback w hZ hX).map θ.inv ≫
        (dmEtaleDerivedTriangleComparison p w (𝟙 (schemeStack Y.scheme).toSchPseudofunctor) ep hZ hX hX).hom.app K ≫
        (dmDerivedPullbackIdentityIso (schemeStack Y.scheme) hX).hom.app K →
    ∀ {J : Scheme.{0}} (group : StackInGroupoids.Hom Z (schemeStack J)) (r : S ⟶ J),
      w.vcomp group = (schemeStackMap Y.structureMap).vcomp (schemeStackMap r) →
    ∀ {B : D[schemeStack Y.scheme]} (_hB : IsBundleComplex B) (φ : B ≅ K),
    let Dp := dmStackDerivedPullback p hX hZ
    let Dq := dmStackDerivedPullback q hX hZ
    ∀ α : Dq.obj (complexDual B) ⟶ Dp.obj (complexDual B),
      α ≫ dualPullback hX hZ p B = dualPullback hX hZ q B ≫
        complexDualMap (Dp.mapIso φ ≪≫ θ ≪≫ Dq.mapIso φ.symm).hom →
    let G := dmStackDerivedPullback g hX hF
    let A := G.obj K
    let C := G.obj (complexDual B)
    let x := fun v : wt => dmMonomialEndo
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    ∃ l : C ⟶ C, bigJFixed_node_action hF hX hZ p q group
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap r)) (complexDual B) α g l ∧
    ∃ e : C ≅ complexDual A, e.hom = dualPullback hX hF g B ≫ complexDualMap (G.map φ.inv) ∧
    let sep := fun (v : wt) {D : D[schemeStack F.scheme]} (R : Retract D C) =>
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme) (x v) C) R
    (∃ (P : Retract (AF.cotangentObject hF hS.isAlgebraicStack) A)
      (R : Retract (complexDual (AF.cotangentObject hF hS.isAlgebraicStack)) C),
      P.r = δ ∧ R.i = complexDualMap P.r ≫ e.inv ∧ R.r = e.hom ≫ complexDualMap P.i ∧ sep 0 R) ∧
    (∀ j : Wt, ∃ R : Retract (complexDual ((L((schemeStack F.scheme))).obj
      ((normalChartEtaleModule F.scheme).obj (V j).dual.obj))) C, sep (idx χ j) R) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) →
      ∃ R : Retract (complexDual (0 : D[schemeStack F.scheme])) C, sep v R := by
  intro z hz X Z₀ hX hF hS g b a u cell φX φF eu du K Z hZ p q w ep ea θ hd
    J group r ht₀ B hB φ Dp Dq α hα G A C x δ
  let k := g.vcomp w
  have hk : Cell(schemeStack F.scheme,schemeStack J;k.vcomp group,(schemeStackMap F.structureMap).vcomp (schemeStackMap r)) := by
    refine Bicategory.associator (B := SchPseudofunctor.{0}) g w group ≪≫ eqToIso ?_
    change g.vcomp (w.vcomp group) = _
    rw [ht₀,← schemeStackMap_comp_eq]
    unfold g
    rw [← schemeStackMap_comp_eq,← Category.assoc,show i.left ≫ Y.structureMap = F.structureMap from i.w,
      schemeStackMap_comp_eq]
  refine Exists.elim (bigJFixed_node_all Y F i hWt V hV t ht χ hχ ht2 AX AF hM hN z hz
    cell φX φF eu hZ p q w ep ea θ hd) fun β h₁ => ?_
  refine Exists.elim h₁ fun gamma hi => ?_
  refine Exists.elim (bigJFixed_node_tangent hX hZ hF p q group _ k hk
    g β gamma hB φ θ α hα) fun l hl => ?_
  have := bigJFixed_dualPullback_isIso hF hX g hB
  have : IsIso (complexDualMap (G.map φ.inv)) := by
    refine ⟨complexDualMap (G.map φ.hom),?_,?_⟩
    · rw [← complexDualMap_comp,← G.map_comp,Iso.hom_inv_id,G.map_id,complexDualMap_id]
    · rw [← complexDualMap_comp,← G.map_comp,Iso.inv_hom_id,G.map_id,complexDualMap_id]
  let e := asIso (dualPullback hX hF g B ≫ complexDualMap (G.map φ.inv))
  refine ⟨l,hl.1,e,rfl,?_⟩
  intro sep
  obtain ⟨⟨P,hPr,hP⟩,hm,ha⟩ := hi
  refine ⟨?_,fun j => ?_,fun v hv hn => ?_⟩
  · obtain ⟨R,hi,hr,hs⟩ := bigJFixed_spectral_pair (x 0) _ l e hl.2 P hP
    exact ⟨P,R,hPr,hi,hr,hs⟩
  · obtain ⟨Q,hQ⟩ := hm j
    obtain ⟨R,_,_,hs⟩ := bigJFixed_spectral_pair (x (idx χ j)) _ l e hl.2 Q hQ
    exact ⟨R,hs⟩
  · obtain ⟨Q,hQ⟩ := ha v hv hn
    obtain ⟨R,_,_,hs⟩ := bigJFixed_spectral_pair (x v) _ l e hl.2 Q hQ
    exact ⟨R,hs⟩
end HodgeAtoms.Stack
