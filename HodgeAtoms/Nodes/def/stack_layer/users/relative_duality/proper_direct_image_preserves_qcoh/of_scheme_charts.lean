module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_charts_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_qcqs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image (unboundedTotalDirectImage)

namespace HodgeAtoms.Stack

universe u


/-- Reduction to schemes: if the étale direct image of every quasi-compact quasi-separated morphism
of schemes preserves quasi-coherent cohomology, then so does that of a proper morphism `f : X ⟶ S`
of Deligne–Mumford stacks whose base changes to schemes are schemes. Small-etale-site analogue of
Stacks Project Lemmas 75.5.2 (Tag 08F2) and 75.6.1 (Tag 08FA); see the node source. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts"]
theorem directImagePreservesQcOfSchemeCharts {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hproper : IsProperStack f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (_hcase : ∀ {Y T : Scheme.{u}} (g : Y ⟶ T) [QuasiCompact g] [QuasiSeparated g],
      letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) := HasDerivedCategory.standard _
      letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) := HasDerivedCategory.standard _
      letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).Additive := _root_.Child1 _
      ∀ M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))),
        DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))) M →
        DerivedCategory.homologyIn (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M)) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) := HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive := _root_.Child1 _
    ∀ M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ((HomologicalComplexUpToQuasiIso.homologyFunctor (C := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (c := ComplexShape.up ℤ) j).obj M)) →
      ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (C := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) (c := ComplexShape.up ℤ) i).obj ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M)) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) := HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 _
  intro M hM i
  obtain ⟨I, V, hcov, hV⟩ := schemeCharts_coversTop S.toSchPseudofunctor
  have hloc : ∀ j : I,
      (((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
        (c := ComplexShape.up ℤ) i).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M)).over
            (V j)).IsQuasicoherent := by
    intro j
    obtain ⟨T, t, ht, hj⟩ := hV j
    rw [hj]
    obtain ⟨R, Y, ⟨e⟩⟩ := _hscheme T t
    obtain ⟨hqc, hqs⟩ := properSchemeChart_quasiCompact_and_quasiSeparated _hproper R e
    haveI := hqc
    haveI := hqs
    obtain ⟨v, hv, ⟨γ, η⟩, hγ, hcart⟩ := schemeChartPairOfRep hX hS f t ht R e
    subst hγ
    obtain ⟨M', hin, hout⟩ := derivedChartHomology f hS hX ⟨Spaces.AlgSpace.ofScheme.obj T, t, ht⟩
      ⟨Spaces.AlgSpace.ofScheme.obj Y, v, hv⟩ _ hcart M
    have hcase := (@DerivedCategory.homologyIn_iff _ _ _ (HasDerivedCategory.standard _) _ _).1
      (_hcase (yoneda.preimage (e.inv ≫ R.toBase)) M'
        ((@DerivedCategory.homologyIn_iff _ _ _ (HasDerivedCategory.standard _) _ M').2
          fun k => by
            have h1 := (etaleQCLocalityForRingSheaf X hX _ _).1 (hM k)
              ⟨Spaces.AlgSpace.ofScheme.obj Y, v, hv⟩
            have h2 := (normalChartSliceModules_isQuasicoherent_iff hX _ _).1 h1
            exact (SheafOfModules.isQuasicoherent (ringCatSheaf
              (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))).prop_of_iso
                (hin k).some.symm h2)) i
    exact (normalChartSliceModules_isQuasicoherent_iff hS _ _).2
      ((SheafOfModules.isQuasicoherent (ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).prop_of_iso
          (hout i).some.symm hcase)
  haveI := hloc
  exact SheafOfModules.IsQuasicoherent.of_coversTop
    (R := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
      (c := ComplexShape.up ℤ) i).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M)) V hcov

end HodgeAtoms.Stack
