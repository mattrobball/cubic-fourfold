module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringSections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalDerived.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.projectionKernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.squareGenerator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringCanonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.siteDouble
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.siteGenerators
import Mathlib.CategoryTheory.Adjunction.Additive
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w u

variable {D : Type (w+1)} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
  [HasSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
open HomologicalComplex CochainComplex CochainComplex.mappingCone
open CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
/-- A square compatible on the smooth and closed projections commutes on
the full conormal comparisons after descent along the base ring isomorphisms. -/
theorem ringMapSquareDerived
    {D' : Type (w+1)} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasSheafify J' AddCommGrpCat.{w+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    {A B C : Sheaf J CommRingCat.{w+1}} {A' B' C' : Sheaf J' CommRingCat.{w+1}}
    (α : A ⟶ B) (β : B ⟶ C) (α' : A' ⟶ B') (β' : B' ⟶ C')
    (v : Sheaf.RingedToposMorphism C C')
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B'))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C'))]
    {R : Sheaf J CommRingCat.{w+1}} {R' : Sheaf J' CommRingCat.{w+1}}
    (r : R ⟶ C) (r' : R' ⟶ C') (u : A ⟶ R) (u' : A' ⟶ R') [IsIso u]
    (hu : α ≫ β = u ≫ r) (hu' : α' ≫ β' = u' ≫ r')
    (a : (Sheaf.ringedInverseImage v.geometric).obj A ⟶ A')

    (b : (ringedInverseImage v.geometric).obj B ⟶ B')
    (hα : (ringedInverseImage v.geometric).map α ≫ b = a ≫ α')
    (hβ : (ringedInverseImage v.geometric).map β ≫ v.structureMap = b ≫ β')
    (b₀ : (Sheaf.ringedInverseImage v.geometric).obj R ⟶ R')
    (hb₀ : (Sheaf.ringedInverseImage v.geometric).map r ≫ v.structureMap = b₀ ≫ r')
    (e : a ≫ u' = (Sheaf.ringedInverseImage v.geometric).map u ≫ b₀)
    {M G : SheafOfModules.{w+1} (ringCatSheaf C)}
    {M' G' : SheafOfModules.{w+1} (ringCatSheaf C')} (d : M ⟶ G) (d' : M' ⟶ G')
    (i : cotangentKernelInQuotientRing β ≅ M)
    (i' : cotangentKernelInQuotientRing β' ≅ M')
    (k : (Sheaf.modulePullback C C' v).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    {eβ : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β))⟦(1 : ℤ)⟧}
    {eβ' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap β')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing β'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation β eβ) (he' : isCotangentConormalTruncation β' eβ')
    (hk : ringedToposCotangentMap β β' v b hβ ≫ conormalTruncationMap eβ' ≫
        (DerivedCategory.singleFunctor _ (-1)).map i'.hom =
      (ringedToposTotalLeftPullback C C' v).map (conormalTruncationMap eβ) ≫
        ringedToposSinglePullbackComparison v (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map ((modulePullback C C' v).map i.hom ≫ k.left)) :
    let Z := SheafOfModules.{w+1} (ringCatSheaf C)
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let Y := cotangentCochainComplexOfSheafMap (α ≫ β)
    let g' := ringedToposMorphismOfRingMap β'
    let F' := Sheaf.modulePullback B' C' g'
    letI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
    let X' := (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α')
    let Y' := cotangentCochainComplexOfSheafMap (α' ≫ β')
    let Z' := SheafOfModules.{w+1} (ringCatSheaf C')
    let S := CochainComplex.singleFunctor Z 0
    let S' := CochainComplex.singleFunctor Z' 0
    let T := cochainDoubleFunctor Z (-1)
    let T' := cochainDoubleFunctor Z' (-1)
    let W := Sheaf.modulePullback C C' v
    letI : W.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
    let P := W.mapHomologicalComplex (ComplexShape.up ℤ)
    let τ := Sheaf.ringedToposPullbackCochainComparison C C' v
    let L := Sheaf.ringedToposTotalLeftPullback C C' v
    ∀ (p : X ⟶ S.obj G) (p' : X' ⟶ S'.obj G')
      (c : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj (T.obj (Arrow.mk d)))
      (c' : DerivedCategory.Q.obj Y' ⟶ DerivedCategory.Q.obj (T'.obj (Arrow.mk d'))),
    isRingedConormalCochainComparison α β d i p c →
    isRingedConormalCochainComparison α' β' d' i' p' c' →
    ∀ (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r) ⟶
          DerivedCategory.Q.obj (T.obj (Arrow.mk d)))
      (m' : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap r') ⟶
          DerivedCategory.Q.obj (T'.obj (Arrow.mk d'))),
    ringedCotangentBaseRingMap (α ≫ β) r u hu ≫ m = c →
    ringedCotangentBaseRingMap (α' ≫ β') r' u' hu' ≫ m' = c' →
      (let f : RingedToposMorphism B B' := ⟨v.geometric, b⟩
      let p₀ : RingedToposMorphism B C' := ⟨v.geometric, b ≫ β'⟩
      let g := ringedToposMorphismOfRingMap β
      let g' := ringedToposMorphismOfRingMap β'
      ∀ (σ : RingedToposMorphism.Iso p₀ (g.comp v)) (ρ : RingedToposMorphism.Iso p₀ (f.comp g')),
      σ.toGeometricIso.alpha = (Functor.leftUnitor v.geometric.L).symm →
      ρ.toGeometricIso.alpha = (Functor.rightUnitor v.geometric.L).symm →
      letI := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p₀).choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (g.comp v)).choose
      letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp g')).choose
      let Lα := cotangentCochainComplexOfSheafMap α
      let rX := Functor.mapHomologicalComplexCompIso
        ((modulePullbackTwoIso σ).trans (modulePullbackCompIso g v)).symm (ComplexShape.up ℤ)
      let t := Functor.mapHomologicalComplexCompIso
        ((modulePullbackTwoIso ρ).trans (modulePullbackCompIso f g')).symm (ComplexShape.up ℤ)
      let x : P.obj X ⟶ X' :=
        (rX.hom.app Lα ≫ t.inv.app Lα ≫
          ((modulePullback B' C' g').mapHomologicalComplex (ComplexShape.up ℤ)).map
            (cotangentTransferComplexMap α α' f a hα))
      L.map (DerivedCategory.Q.map p) ≫ ringedToposSinglePullbackComparison v 0 G ≫
        (DerivedCategory.singleFunctor _ 0).map k.right =
        τ.app X ≫ DerivedCategory.Q.map x ≫ DerivedCategory.Q.map p' ) →
    L.map m ≫ τ.app _ ≫ DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso W (-1)).inv.app
        (Arrow.mk d) ≫ T'.map k) = ringedToposCotangentMap r r' v b₀ hb₀ ≫ m' := by

  intro Z g F
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X Y g' F'
  let : F'.Additive := (modulePullback_preserves_kflat_and_quasi_iso B' C' g').choose
  intro X' Y' Z' S S' T T' W
  let : W.Additive := (modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
  intro P τ L p p' c c' hc hc' m m' hm hm' hp
  let f : RingedToposMorphism B B' := ⟨v.geometric, b⟩
  let t₀ : RingedToposMorphism B C' := ⟨v.geometric, b ≫ β'⟩
  have ha : (ringedInverseImage v.geometric).map (α ≫ β) ≫ v.structureMap = a ≫ (α' ≫ β') := by
    rw [Functor.map_comp, Category.assoc, hβ, ← Category.assoc, hα, Category.assoc]
  refine (ringMapSquareCanonical α β α' β' v a b hα hβ).elim fun σ h => h.elim fun ρ hh => ?_
  have hσ := hh.1
  have hρ := hh.2.1
  have hxy := hh.2.2
  let := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso C C' v).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' t₀).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' (g.comp v)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp g')).choose
  let Lα := cotangentCochainComplexOfSheafMap α
  let rX := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso σ).trans (modulePullbackCompIso g v)).symm (ComplexShape.up ℤ)
  let t := Functor.mapHomologicalComplexCompIso
    ((modulePullbackTwoIso ρ).trans (modulePullbackCompIso f g')).symm (ComplexShape.up ℤ)
  let x : P.obj X ⟶ X' :=
    (rX.hom.app Lα ≫ t.inv.app Lα ≫
      ((modulePullback B' C' g').mapHomologicalComplex (ComplexShape.up ℤ)).map
        (cotangentTransferComplexMap α α' f a hα))
  have out := conormalComparison_derivedSquare α β α' β' v r r' u u' hu hu' a b₀ ha hb₀ e d d' i i' k
  have hp₀ := hp σ ρ hσ hρ
  have hfinal := out p p' c c' hc hc' m m' x hm hm'
  have h := ringMapSquareSections α β α' β' v b hβ d d' i i' k he he' hk x
  have hx := fun {V : D} {U : D'} => ringMapSquareGenerator α β α' β' v a b hα σ ρ hσ hρ (V := V) (U := U)
  with_reducible have hs := h hx
  have result := hfinal hp₀ hxy
  with_reducible exact result hs
end HodgeAtoms.Stack.CotangentLocal
