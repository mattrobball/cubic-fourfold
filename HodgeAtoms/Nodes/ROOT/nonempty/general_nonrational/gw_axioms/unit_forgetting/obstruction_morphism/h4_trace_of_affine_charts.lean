module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.transport_pushforward
public import Mathlib.CategoryTheory.Adjunction.Unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_trace_unit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.descent

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack



attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])

set_option backward.isDefEq.respectTransparency false in
/-- The normalized trace of the source curve determines the unique arrow from the
shifted dualizing line of the contracted curve to the direct image of the source
line which respects the two traces, provided the pushed-forward unit is invertible. -/
theorem forgettingTraceOfAffineCharts
    {P Q M : StackInGroupoids.{0}}
    (p : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (q : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (ρ : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) (e : ρ ≫ q ≅ p)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hM : IsDeligneMumford M)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hproper : IsProperStack p)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) p)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) p)
    (hc : hasAffineNodalSchemeCharts p)
    {tr trQ : SchemeNodalTraceFamily.{0}} (ht : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (D : NodalTraceData q hQ hM trQ) :
    let D' := (system.descent p hP hM hc).data
    let H := (DerivedCategory.singleFunctor (Mod[Q]) (-1)).obj D.line
    let K := (DerivedCategory.singleFunctor (Mod[P]) (-1)).obj D'.line
    let Rp := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP)
    let Rq := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hM hQ)
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism ρ hQ hP)
    let adj : dmStackDerivedPullback ρ hQ hP ⊣ R :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ring[Q]) (Ring[P])
        (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj
    let ap : dmStackDerivedPullback p hM hP ⊣ Rp :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ring[M]) (Ring[P])
        (inducedEtaleRingedToposMorphism p hM hP)).derivedAdj
    let aq : dmStackDerivedPullback q hM hQ ⊣ Rq :=
      (Sheaf.derivedPullbackDirectImageAdjunction (Ring[M]) (Ring[Q])
        (inducedEtaleRingedToposMorphism q hM hQ)).derivedAdj
    let c : R ⋙ Rq ≅ Rp := Adjunction.rightAdjointUniq
      ((aq.comp adj).ofNatIsoLeft
        ((dmDerivedPullbackCompIso q ρ hM hQ hP).symm ≪≫ dmEtaleDerivedTwoMorphism hM hP e)) ap
    IsIso (Rq.map (adj.unit.app H)) →
      ∃! b : H ⟶ R.obj K, Rq.map b ≫ c.hom.app K ≫ D'.trace = D.trace := by
  intro D' H K Rp Rq R adj ap aq c hu
  have := D.invertible
  have hV : SheafOfModules.isFiniteLocallyFree (Oet[Q]) D.line :=
    ⟨inferInstance, inferInstance⟩
  obtain ⟨i⟩ := dmStackDerivedPullback_single_iso ρ hQ hP D.line hV (-1)
  have hW := isFiniteLocallyFree_dmModulePullbackObj_of_isInvertible ρ hQ hP D.line
  have hδ := HodgeAtoms.nodalSingleTrace_isIso_of_affineCharts p s hP hM hproper hflat hfp
    hc tr ht system (dmModulePullbackObj hQ hP ρ D.line) hW
  have hb := traceProperty_shift_of_isIso_delta p hP hM D'
    (dmModulePullbackObj hQ hP ρ D.line) hW hδ
    (Child1 (inducedEtaleRingedToposMorphism p hM hP))
  exact traceComparisonOfUnit adj Rq Rp c (H := H) (K := K) D.trace D'.trace hu
    (bijective_traceProperty_of_iso_source Rp D'.trace i.symm hb)

end HodgeAtoms.Stack
