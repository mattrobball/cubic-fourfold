module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.short_exact_sequence_index_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_direct_image_comparison
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

attribute [local instance] etaleHasDerivedCategory


/-- The canonical shift structure induced by the degreewise direct image and its
right derived functor. -/
@[implicit_reducible]
def curveIndexDirectImageCommShift
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [(CategoryTheory.Sheaf.moduleDirectImage φ).Additive] :
    (unboundedTotalDirectImage φ).CommShift ℤ := by
  unfold unboundedTotalDirectImage
  let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S)) (ComplexShape.up ℤ)
  let h := hasRightDerived_of_kInjectiveReplacement φ
    (fun K => unbounded_k_injective_replacement _ _ (ringCatSheaf S) K)
  letI := h.choose
  let F := (CategoryTheory.Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (DerivedCategory.Q : CochainComplex (SheafOfModules (ringCatSheaf R)) ℤ ⥤
      DerivedCategory (SheafOfModules (ringCatSheaf R)))
  letI : F.HasRightDerivedFunctor W := h.choose_spec
  exact Functor.IsRightDerivedFunctor.commShift
    (F.totalRightDerived DerivedCategory.Q W)
    (F.totalRightDerivedUnit DerivedCategory.Q W) W ℤ

set_option quotPrecheck false in
local notation "𝒪ₑ(" X ")" => structureSheafCommRing (schemeStack X).toSchPseudofunctor
set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒪𝓏(" X ")" => (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Modₑ(" X ")" => SheafOfModules.{u + 1} (ringCatSheaf 𝒪ₑ(X))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Mod𝓏(" X ")" => SheafOfModules.{u + 1} (ringCatSheaf 𝒪𝓏(X))

set_option synthInstance.maxSize 512 in
/-- The underived comparison between the two pullback functors around the
Zariski–étale square of a scheme morphism, given the invertible
ring-compatible 2-cell `a` between the two composites of ringed-topos
morphisms. The 2-cell is an explicit argument, not a choice: any `a` gives
the same construction. -/
@[no_expose] def schemeCurveIndexPullbackSquare {D T : Scheme.{u}} (p : D ⟶ T)
    (a : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} p)
        (etaleZariskiRingedToposMorphism D))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D))))) :
    let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let hD := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D)
    let φp := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p) hT hD
    let φZ := zariskiLiftedRingedToposMorphism.{u, u + 1} p
    let εD := etaleZariskiRingedToposMorphism D
    let εT := etaleZariskiRingedToposMorphism T
    Sheaf.modulePullback 𝒪𝓏(T) 𝒪𝓏(D) φZ ⋙ Sheaf.modulePullback 𝒪𝓏(D) 𝒪ₑ(D) εD ≅
      Sheaf.modulePullback 𝒪𝓏(T) 𝒪ₑ(T) εT ⋙ Sheaf.modulePullback 𝒪ₑ(T) 𝒪ₑ(D) φp := by
  intro hT hD φp φZ εD εT
  exact (Sheaf.modulePullbackCompIso.{u + 1} φZ εD).symm ≪≫
    Sheaf.modulePullbackTwoIso.{u + 1} a ≪≫
    Sheaf.modulePullbackCompIso.{u + 1} εT φp

set_option synthInstance.maxSize 512 in
/-- The derived term of the index comparison, obtained by sending the short
exact sequence and its coefficient maps to degree-zero complexes. -/
@[no_expose] def schemeCurveIndexDerivedComparison {D T : Scheme.{u}} (p : D ⟶ T)
    {HT FT VT : Modₑ(D)} (ιT : HT ⟶ FT)
    {chartComplex chartIndex : DerivedCategory Modₑ(T)}
    (resolutionT : chartComplex ≅ chartIndex) :
    let εD := etaleZariskiRingedToposMorphism D
    let lD := Sheaf.modulePullback 𝒪𝓏(D) 𝒪ₑ(D) εD
    (S : ShortComplex Mod𝓏(D)) → S.ShortExact →
      (lD.obj S.X₁ ⟶ HT) → (lD.obj S.X₂ ⟶ FT) → (lD.obj S.X₃ ⟶ VT) → Prop := by
  intro εD lD S hS compareH compareF compareV
  let Tₒ := 𝒪ₑ(T)
  let Dₒ := 𝒪ₑ(D)
  let ZT := 𝒪𝓏(T)
  let ZD := 𝒪𝓏(D)
  let ModT := Modₑ(T)
  let ModD := Modₑ(D)
  let ModZD := Mod𝓏(D)
  let ModZT := Mod𝓏(T)
  let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
  let hD := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D)
  let φp := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p) hT hD
  let φZ := zariskiLiftedRingedToposMorphism.{u,u + 1} p
  let εB := etaleZariskiRingedToposMorphism T
  let lB := Sheaf.modulePullback ZT Tₒ εB
  letI := zariskiHasDerivedCategory D
  letI := zariskiHasDerivedCategory T
  letI := _root_.Child1 φp
  letI := _root_.Child1 φZ
  letI : lB.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ZT Tₒ εB).choose
  letI : lD.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ZD Dₒ εD).choose
  let RZ : DerivedCategory ModZD ⥤ DerivedCategory ModZT := unboundedTotalDirectImage φZ
  let Rp : DerivedCategory ModD ⥤ DerivedCategory ModT := unboundedTotalDirectImage φp
  letI : RZ.CommShift ℤ := curveIndexDirectImageCommShift φZ
  let changeT : DerivedCategory ModZT ⥤ DerivedCategory ModT :=
    Sheaf.ringedToposTotalLeftPullback ZT Tₒ εB
  let changeD : DerivedCategory ModZD ⥤ DerivedCategory ModD :=
    Sheaf.ringedToposTotalLeftPullback ZD Dₒ εD
  let derivedSchemeBaseChange : RZ ⋙ changeT ⟶ changeD ⋙ Rp :=
    schemeEtaleZariskiDerivedDirectImageComparison p
  let singleZ := DerivedCategory.singleFunctor ModZD 0
  let singleD := DerivedCategory.singleFunctor ModD 0
  let singleZcomparison (M : ModZD) :
      changeD.obj (singleZ.obj M) ⟶ singleD.obj (lD.obj M) :=
    (Sheaf.ringedToposPullbackCochainComparison ZD Dₒ εD).app
      ((HomologicalComplex.single ModZD (ComplexShape.up ℤ) 0).obj M) ≫
      (DerivedCategory.Q (C := ModD)).map ((HomologicalComplex.singleMapHomologicalComplex
        lD (ComplexShape.up ℤ) 0).hom.app M)
  exact HodgeAtoms.shortExactSequenceIndexComparison
    (A := ModZD) (B := ModZT) (A' := ModD) (B' := ModT)
    RZ Rp lB changeD changeT derivedSchemeBaseChange
    (Sheaf.ringedToposPullbackCochainComparison ZT Tₒ εB)
    S hS ιT (singleZcomparison S.X₁ ≫ singleD.map compareH)
    (singleZcomparison S.X₂ ≫ singleD.map compareF)
    (singleZcomparison S.X₃ ≫ singleD.map compareV) resolutionT

set_option synthInstance.maxSize 512 in
/-- Compatibility of the two-term index and its evaluation sequence with the
Zariski to étale change of topology for a morphism of schemes. -/
@[blueprint "scheme_curve_index_comparison", no_expose]
def schemeCurveIndexComparison {D T : Scheme.{u}} (p : D ⟶ T)
    (VT PT PTinv WT HT FT : Modₑ(D))
    (evT : PT ⊗ PTinv ⟶ 𝟙_ _) (twistedComparison : VT ⊗ PT ≅ WT)
    (ιT : HT ⟶ FT) (eT : FT ⟶ VT)
    {chartComplex chartIndex : DerivedCategory Modₑ(T)}
    (resolutionT : chartComplex ≅ chartIndex) : Prop :=
  let Tₒ := 𝒪ₑ(T)
  let Dₒ := 𝒪ₑ(D)
  let ZT := 𝒪𝓏(T)
  let ZD := 𝒪𝓏(D)
  let hT := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
  let hD := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D)
  let φp := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p) hT hD
  let φZ := zariskiLiftedRingedToposMorphism.{u, u + 1} p
  let εD := etaleZariskiRingedToposMorphism D
  let εT := etaleZariskiRingedToposMorphism T
  let lD := Sheaf.modulePullback ZD Dₒ εD
  let lB := Sheaf.modulePullback ZT Tₒ εT
  letI : lD.Monoidal := Sheaf.modulePullbackMonoidal ZD Dₒ εD
  ∃ (a : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp φZ εD)
      (Sheaf.RingedToposMorphism.comp εT φp)),
    curveIndexEvaluationComparison
      (A := Mod𝓏(D)) (B := Mod𝓏(T)) (A' := Modₑ(D)) (B' := Modₑ(T))
      (lD := lD) (lB := lB)
      (Sheaf.modulePullbackDirectImageAdjunction ZT ZD φZ)
      (Sheaf.modulePullbackDirectImageAdjunction Tₒ Dₒ φp)
      (Sheaf.modulePullbackDirectImageAdjunction ZD Dₒ εD)
      (schemeCurveIndexPullbackSquare p a) VT PT PTinv WT HT FT evT twistedComparison ιT eT
      (schemeCurveIndexDerivedComparison (VT := VT) p ιT resolutionT)

end HodgeAtoms.SchemeEtaleZariski
