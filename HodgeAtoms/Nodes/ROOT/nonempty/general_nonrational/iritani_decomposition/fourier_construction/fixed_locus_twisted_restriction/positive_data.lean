module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_ready
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_nontrivial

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
/-- **The node data, once.** The fixed immersion, the normal weight decomposition and the character
of the cover give the common point, the two cotangent presentations with bundle complexes, the
comparison cell, the action on the target with its two clauses, the operator at the node, and the
cotangent and tangent retracts of the fixed locus, with the three facts about them that the arms
use: the cotangent identity, the form of the tangent retraction, and that the tangent retract is
the spectral summand of the operator at the value one. -/
theorem bigJFixed_positive_data (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (ρ : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (hρ : ρ ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ) :
    ∃ (z : Over.mk (𝟙 SpecC) ⟶ TZ)
    (_hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap)),
    IsBundleComplex (AX.cotangentObject sd(Y.scheme) bas) ∧
    IsBundleComplex (AF.cotangentObject sd(F.scheme) bas) ∧
    let hX := sd(Y.scheme)
    let hF := sd(F.scheme)
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (St (schemeStack SpecC))
    let pt := (z ≫ IsoT) ≫ ρ.hom.hom
    let K := AX.cotangentObject hX bas
    let KF := AF.cotangentObject hF bas
    let M := Rep(Y.over)
    let Z := (groupSchemeActionProduct TV M).X
    let p : St Z ⟶ St (schemeStack Y.scheme) := pr[TV,M]
    let group := actFst (G := TV) M.toBase
    ∃ cell : Cell(schemeStack F.scheme, schemeStack SpecC; g.vcomp M.toBase,(schemeStackMap F.structureMap).vcomp b),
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
    let C := G.obj (complexDual K)
    ∃ l : C ⟶ C, bigJFixed_node_action hF hX hZ p q group
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) (complexDual K) α g l ∧
    ∃ e : C ≅ complexDual (G.obj K), e.hom = dualPullback hX hF g K ∧
    ∃ (P : Retract KF (G.obj K)) (R : Retract (complexDual KF) C),
      P.r = (RelativeDmCotangentDescent hX hF bas bas
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val ∧
      R.i = complexDualMap P.r ≫ e.inv ∧
      R.r = e.hom ≫ complexDualMap P.i ∧
      P.i ≫ G.map (Iso.refl K).hom ≫
        (RelativeDmCotangentDescent hX hF bas bas
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g (𝟙 _) cell AX AF).val =
        (Iso.refl KF).hom ∧
      R.r = dualPullback hX hF g K ≫ complexDualMap P.i ∧
      bigJFixed_spectral_retract (l - 𝟙 C) R := by
  have ready := bigJFixed_node_ready Y F i hWt V hV ρ χ hχ hρ
  refine ready.elim fun z ready => ready.elim fun hz ready => ready.elim fun AX ready =>
    ready.elim fun AF ready => ?_
  refine ⟨z,hz,AX,AF,ready.1,ready.2.1,?_⟩
  refine ready.2.2.elim fun cell r => r.elim fun hZ r => r.elim fun q r => r.elim fun α r =>
    r.elim fun u r => r.elim fun β r => ?_
  refine ⟨cell,hZ,q,α,u,β,r.1,r.2.1,?_⟩
  refine r.2.2.elim fun l hn => hn.2.elim fun e he => ?_
  refine ⟨l,hn.1,e,he.1,?_⟩
  refine he.2.1.elim fun P h => h.elim fun R ht => ?_
  have hcot := ht.1
  have htanR := ht.2.2.1
  have htan := ht.2.2.2
  refine ⟨P,R,hcot,ht.2.1,htanR,?_,?_,?_⟩
  · erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,← hcot,P.retract]
    rfl
  · exact htanR.trans (congrArg (fun f => f ≫ complexDualMap P.i) he.1)
  · have h0 := bigJFixed_point_trivial ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left))
      ((dmStackDerivedPullback (schemeStackMap i.left) (schemeStack_isDeligneMumford Y.scheme)
        (schemeStack_isDeligneMumford F.scheme)).obj
        (complexDual (AX.cotangentObject sd(Y.scheme) bas)))
    erw [← h0]
    exact htan

end HodgeAtoms.Stack
