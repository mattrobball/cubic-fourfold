module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.nodal_projection_formula_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.scheme_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport
public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
local notation "Ret" X => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X

/-- Transport the scheme projection isomorphism along an equivalence of a nodal chart. -/
theorem nodalBundleProjectionViaEquivalence
    {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hrep : IsRepresentableWith (fun _ _ _ => True) π)
    (N : DifferentialStackModules U)
    (hN : SheafOfModules.isFiniteLocallyFree (Oet U) N)
    (K : DerivedCategory.{1} (DifferentialStackModules M))
    (hKle : ∃ n : ℤ, DerivedCategory.IsLE K n)
    (hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
    (U' : HodgeAtoms.NodalSchemeChart π)
    (htoBaseEt : IsRepresentableWith (HoldsViaSome @Etale) U'.toBase)
    (hP : IsDeligneMumford (twoFibreProductStack π U'.toBase))
    (e : Bicategory.Equivalence (schemeStack U'.curve).toSchPseudofunctor
      (twoFibreProductStack π U'.toBase).toSchPseudofunctor)
    (aCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U'.curve).toSchPseudofunctor)
      (G := (schemeStack U'.base).toSchPseudofunctor))
      (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π U'.toBase))
      (schemeStackMap U'.family)) :
    IsIso ((dmStackDerivedPullback U'.toBase hM
        (schemeStack_isDeligneMumford U'.base)).map
      ((canonicalProjectionMorphism.{1}
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism π hM hU)).1
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (Oet U)) 0).obj N) K)) := by
  -- Chart case: reduce to the scheme projection formula on the chart curve.
  let C := U'.curve
  let B := U'.base
  let k := U'.family
  have : CompactSpace B := U'.baseCompact
  have : QuasiSeparatedSpace B := U'.baseQuasiSeparated
  have hPrest := U'.prestable
  have := hPrest
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace k
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated k
  have hB' : IsDeligneMumford (schemeStack B) :=
    schemeStack_isDeligneMumford B
  have hC' : IsDeligneMumford (schemeStack C) :=
    schemeStack_isDeligneMumford C
  let P := twoFibreProductStack π U'.toBase
  let p' : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π U'.toBase
  let q' : StackInGroupoids.Hom P (schemeStack B) :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} π U'.toBase
  obtain ⟨nK, hnK⟩ := hKle
  let πm := inducedEtaleRingedToposMorphism p' hU hP
  let ρm := inducedEtaleRingedToposMorphism q' hB' hP
  let im := inducedEtaleRingedToposMorphism e.hom hP hC'
  let νm := inducedEtaleRingedToposMorphism (schemeStackMap U'.family) hB' hC'
  let ψ := inducedEtaleRingedToposMorphism U'.toBase hM hB'
  let φ := inducedEtaleRingedToposMorphism π hM hU
  let Lφ := ringedToposTotalLeftPullback.{1} _ _ φ
  let Lψ := dmStackDerivedPullback U'.toBase hM hB'
  let Lπ := ringedToposTotalLeftPullback.{1} _ _ πm
  let Li := ringedToposTotalLeftPullback.{1} _ _ im
  let Lν := ringedToposTotalLeftPullback.{1} _ _ νm
  let Lρ := ringedToposTotalLeftPullback.{1} _ _ ρm
  letI : Lψ.Braided := pullback_symmetric_monoidal _ _ ψ
  letI : Lπ.Braided := pullback_symmetric_monoidal _ _ πm
  letI : Lρ.Braided := pullback_symmetric_monoidal _ _ ρm
  letI : Li.Braided := pullback_symmetric_monoidal _ _ im
  letI : Lν.Braided := pullback_symmetric_monoidal _ _ νm
  let α := dmEtaleDerivedTriangleComparison q' e.hom (schemeStackMap U'.family) aCell hP hB' hC'
  let θ : (𝟭 _) ⋙ Lν ≅ Lρ ⋙ Li := (Functor.leftUnitor Lν) ≪≫ α.symm
  letI : (dmStackDerivedPullback q' hB' hP).Braided :=
    pullback_symmetric_monoidal (Ret (schemeStack B)) (Ret P)
      (inducedEtaleRingedToposMorphism q' hB' hP)
  letI : (dmStackDerivedPullback e.hom hP hC').Braided :=
    pullback_symmetric_monoidal (Ret P) (Ret (schemeStack C))
      (inducedEtaleRingedToposMorphism e.hom hP hC')
  letI : (dmStackDerivedPullback (schemeStackMap U'.family) hB' hC').Braided :=
    pullback_symmetric_monoidal (Ret (schemeStack B)) (Ret (schemeStack C))
      (inducedEtaleRingedToposMorphism (schemeStackMap U'.family) hB' hC')
  have : NatTrans.IsMonoidal α.hom :=
    chartAlphaMonoidalAux q' e.hom U'.family aCell hP hB' hC'
  have : NatTrans.IsMonoidal α.inv := inferInstance
  have hθhom : θ.hom = (Functor.leftUnitor Lν).hom ≫ α.inv := rfl
  have hθmono : NatTrans.IsMonoidal θ.hom := by
    rw [hθhom]
    exact NatTrans.IsMonoidal.comp (Functor.leftUnitor Lν).hom α.inv
  -- The mate is independent of the source coefficient.
  have products := etaleSite_hasBinaryProducts U hU
  have pbU := etaleSite_hasPullbacks U.toSchPseudofunctor
  have pbP := etaleSite_hasPullbacks P.toSchPseudofunctor
  have hβ := (chartDerivedComparison π hU hM U'.toBase
    (SheafOfModules.free (R := Oet U) PUnit.{2}) 0 C e U'.family aCell hP).2.1
  let A' := (DerivedCategory.singleFunctor (Mod[U]) 0).obj N
  let NP := (modulePullback (Ret U) (Ret P) πm).obj N
  let NC := (modulePullback (Ret P) (Ret (schemeStack C)) im).obj NP
  have hNP : SheafOfModules.isFiniteLocallyFree (Oet P) NP :=
    modulePullback_isFiniteLocallyFree πm N hN
  have hNC : SheafOfModules.isFiniteLocallyFree (Oet (schemeStack C)) NC :=
    modulePullback_isFiniteLocallyFree im NP hNP
  have : NC.IsFinitePresentation := hNC.2
  have := singlePullbackIsIsoOfFiniteLocallyFree (Ret U) (Ret P) πm N hN
  have := singlePullbackIsIsoOfFiniteLocallyFree (Ret P) (Ret (schemeStack C)) im NP hNP
  let coeff : Li.obj (Lπ.obj A') ≅ (DerivedCategory.singleFunctor _ 0).obj NC :=
    Li.mapIso (asIso (ringedToposSinglePullbackComparison πm 0 N)) ≪≫
      asIso (ringedToposSinglePullbackComparison im 0 NP)
  have hKψbound : (Lψ.obj K).IsLE nK :=
    (Sheaf.ringedToposTotalLeftPullback_structures
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack B).toSchPseudofunctor) ψ).2.1 nK K hnK
  have hKψqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor _ i).obj (Lψ.obj K)).IsQuasicoherent :=
    stacksTag08F4DerivedPullbackQcoh U'.toBase hM hB' K hKqc
  have hsch := schemeStackProjectionIso_of_quasicoherent U'.family hB' hC' NC
    (inferInstance : NC.IsQuasicoherent) (Lψ.obj K) ⟨nK, hKψbound⟩ hKψqc
  have hnat := (canonicalProjectionMorphism.{1} _ _ νm).2.2.1 coeff.hom (Lψ.obj K)
  have hgK : IsIso ((canonicalProjectionMorphism.{1} _ _ νm).1
      (Li.obj (Lπ.obj A')) (Lψ.obj K)) := IsIso.of_isIso_fac_right hnat
  -- base change isomorphisms along the étale map from the chart base
  have hbA : IsIso ((dmDerivedBaseChangeComparison π U'.toBase hU hM hB' hP).app A') :=
    dmEtaleBaseChange π U'.toBase hU hM hB' hP hrep htoBaseEt A'
  let Kt : DerivedCategory.{1} (SheafOfModules.{1} (Oet U)) := A' ⊗ Lφ.obj K
  have hbT : IsIso ((dmDerivedBaseChangeComparison π U'.toBase hU hM hB' hP).app Kt) :=
    dmEtaleBaseChange π U'.toBase hU hM hB' hP hrep htoBaseEt Kt
  -- assemble: the projection morphism on the chart, transported back
  have hfin' : IsIso ((dmStackDerivedPullback U'.toBase hM hB').map
      ((canonicalProjectionMorphism.{1}
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor) φ).1 A' K)) :=
    chartFinalAssemblyAux π U'.toBase e.hom U'.family aCell hU hM hB' hC' hP
      A' K θ hβ hgK hbA hbT hθmono
  exact hfin'

end HodgeAtoms.Stack
