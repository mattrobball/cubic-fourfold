module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_separating_point

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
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

open scoped MonObj
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
set_option cleanup.letToHave false


local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)



local notation "IsoT" => (Iso₀).hom.hom.hom
local notation "TV" => (Torus).X
local notation "TZ" => (splitTorusOver SpecC (ULift.{0} (Fin 1))).X
local notation "Rep(" Y ")" => (⟨schemeStack (Over.left Y),schemeStackMap (Over.hom Y)⟩ : StackOver SpecC)
local notation "sd(" Y ")" => schemeStack_isDeligneMumford Y
local notation "bas" => (sd(SpecC)).isAlgebraicStack

open TauCeti.SheafOfModules
open scoped ZeroObject
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))


attribute [local instance_reducible] schemeStack

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Specialization at the common point of the cover, for simultaneous
use at the centre and in every component of the ordered gluing. -/
theorem bigJFixed_node_family (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (ρ : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (z : Over.mk (𝟙 SpecC) ⟶ TZ)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (ht2 : (ClosedPointAction.pointsEquiv
      (((z ≫ IsoT) ≫ ρ.hom.hom) ≫ (chr ≫ cochr).hom.hom)).val = (2 : ℂ) ^ (χ ⟨0⟩))
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap))
    (hK : IsBundleComplex (AX.cotangentObject sd(Y.scheme) bas))
    (hN : IsBundleComplex (AF.cotangentObject sd(F.scheme) bas)) :
    let hX := sd(Y.scheme)
    let hF := sd(F.scheme)
    let hS := sd(SpecC)
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (St (schemeStack SpecC))
    let pt := (z ≫ IsoT) ≫ ρ.hom.hom
    let K := AX.cotangentObject hX bas
    let M := Rep(Y.over)
    let Z := (groupSchemeActionProduct TV M).X
    let p : St Z ⟶ St (schemeStack Y.scheme) := pr[TV,M]
    let group := actFst (G := TV) M.toBase
    ∀ cell : Cell(schemeStack F.scheme, schemeStack SpecC; g.vcomp M.toBase,(schemeStackMap F.structureMap).vcomp b),
    ∃ (hZ : IsDeligneMumford Z)
      (q : St Z ⟶ St (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback q hX hZ).obj (complexDual K) ⟶
        (dmStackDerivedPullback p hX hZ).obj (complexDual K))
      (u : St (schemeStack Y.scheme) ⟶ St (schemeStack Y.scheme))
      (β : (dmStackDerivedPullback u hX hX).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme))) hX hX).obj (complexDual K)),
      bigJFixed_target_covers Y.over z ρ AX (Iso.refl K) u β ∧
      bigJFixed_target_point hX hZ p q group (M.toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α u β ∧
    let G := dmStackDerivedPullback g hX hF
    let A := G.obj K
    let C := G.obj (complexDual K)
    let x := fun v : wt => dmMonomialEndo
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    ∃ l : C ⟶ C, bigJFixed_node_action hF hX hZ p q group
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) (complexDual K) α g l ∧
    ∃ e : C ≅ complexDual A, e.hom = dualPullback hX hF g K ∧
    let sep := fun (v : wt) {D : D[schemeStack F.scheme]} (R : Retract D C) =>
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme) (x v) C) R
    (∃ (P : Retract (AF.cotangentObject hF hS.isAlgebraicStack) A)
      (R : Retract (complexDual (AF.cotangentObject hF hS.isAlgebraicStack)) C),
      P.r = δ ∧ R.i = complexDualMap P.r ≫ e.inv ∧ R.r = e.hom ≫ complexDualMap P.i ∧ sep 0 R) ∧
    (∀ j : Wt, ∃ R : Retract (complexDual ((L((schemeStack F.scheme))).obj
      ((normalChartEtaleModule F.scheme).obj (V j).dual.obj))) C, sep (idx χ j) R) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) →
      ∃ R : Retract (complexDual (0 : D[schemeStack F.scheme])) C, sep v R := by
  intro hX hF hS g b pt K M Z p group cell
  let t := pt ≫ (chr ≫ cochr).hom.hom
  have ht (j : Wt) : (ClosedPointAction.pointsEquiv t).val ^ (j : ℤ) ≠ 1 := by
    have hk : χ (ULift.up (0 : Fin 1)) ≠ 0 := by
      intro he
      apply hχ
      refine Finsupp.ext fun a => ?_
      rw [Subsingleton.elim a (ULift.up 0)]
      exact he
    rw [show (ClosedPointAction.pointsEquiv t).val = _ from ht2]
    exact bigJFixed_two_zpow_zpow_ne_one _ _ hk (fun h => hWt (h ▸ j.property))
  have hZ := groupSchemeActionProduct_isDeligneMumford Torus M hX
  have hV₀ := (groupSchemeActionProduct_isDeligneMumford Torus Base(SpecC) hS).isAlgebraicStack
  have src := bigJFixed_target_source Y.over z ρ AX (Iso.refl K) hK hZ hV₀
  obtain ⟨q,w,ep,ea,eu,θ,hd,hw,α,β,hα,hp,cov⟩ := src
  refine ⟨hZ,q,α,_,β,cov,hp,?_⟩
  obtain ⟨U,hU,⟨eU⟩⟩ := hK
  obtain ⟨N,hN,⟨eN⟩⟩ := hN
  have res := bigJFixed_node_transpose Y F i hWt V hV t ht χ hχ ht2 AX AF hU hN
    z hz cell eU.symm eN.symm eu hZ p q w ep ea θ hd group pt.left hw ⟨U,hU,⟨eU⟩⟩ (Iso.refl K) α hα
  obtain ⟨l,hl,e,he,r⟩ := res
  refine ⟨l,hl,e,?_,r⟩
  rw [Iso.refl_inv,CategoryTheory.Functor.map_id,complexDualMap_id,Category.comp_id] at he
  exact he

end HodgeAtoms.Stack
