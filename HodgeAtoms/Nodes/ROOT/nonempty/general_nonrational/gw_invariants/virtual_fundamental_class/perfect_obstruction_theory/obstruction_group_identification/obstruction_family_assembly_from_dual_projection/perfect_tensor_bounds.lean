module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.bounded_tensor_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_restriction_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.affine_etale_slice_homology_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.TrivialRange
import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.IntervalDescent
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- A perfect presentation controls the cohomology of the tensor product with
a quasi-coherent sheaf in any single degree. -/
theorem etalePerfectTensorSingleBounds (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (K : Der[X]) (a b : ℤ)
    (hK : etaleLocalPerfectPresentation X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence X hX).inverse.obj K) a b)
    (M : DifferentialStackModules X) (hM : M.IsQuasicoherent) (q n : ℤ) :
    let H := (DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
      (K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules X) q).obj M)
    H.IsQuasicoherent ∧ (n < a + q ∨ b + q < n → IsZero H) := by
  classical
  intro H
  let R := Ret[X]
  let e := etaleDerivedModuleEquivalence X hX
  let P := e.inverse.obj K
  rw [etaleLocalPerfectPresentation_iff] at hK
  obtain ⟨I, U, hcov, hpres⟩ := hK
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{u+1} :=
    fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, ∀ W : Over V,
      HasSheafify (((etaleTopology X.toSchPseudofunctor).over V).over W) AddCommGrpCat.{u+1} :=
    fun V W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have loc (i : I) : (H.over (U i)).IsQuasicoherent ∧
      (n < a + q ∨ b + q < n → IsZero (H.over (U i))) := by
    obtain ⟨haff, F, hz, hf, ⟨hF⟩⟩ := hpres i
    let V := U i
    let c := ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u+1} V).mapIso
      (structureSheafComparison X)
    let G := SheafOfModules.restrictScalars.{u+1} c.hom
    let B := SheafOfModules.{u+1} ((ringCatSheaf R).over V)
    letI hs : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R.over V))) :=
      inferInstance
    letI : HasDerivedCategory.{u+1} B := hs
    letI : MonoidalCategory (DerivedCategory B) := derived_monoidal_structure (R.over V)
    let S := SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) V
    letI : PreservesFiniteLimits S := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.1
    letI : PreservesFiniteColimits S := (sliceModuleRestriction_exact (ringCatSheaf R) V).1.2
    letI : PreservesFiniteLimits G := (sheafRestrictEquivalence c).2.1
    letI : PreservesFiniteColimits G := (sheafRestrictEquivalence c).2.2
    let L := S.mapDerivedCategory
    let E := (G.mapHomologicalComplex (.up ℤ)).obj F
    have hE0 : Nonempty (L.obj K ≅ DerivedCategory.Q.obj E) := by
      letI : HasDerivedCategory.{u+2}
          (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) :=
        HasDerivedCategory.standard _
      letI : HasDerivedCategory.{u+2}
          (SheafOfModules.{u+1} ((structureSheaf X.toSchPseudofunctor).over V)) :=
        HasDerivedCategory.standard _
      let S₀ : DerivedCategory.{u+2} (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) ⥤
          DerivedCategory.{u+2} (SheafOfModules.{u+1} ((structureSheaf X.toSchPseudofunctor).over V)) :=
        Localization.lift
        (((SheafOfModules.overFunctor.{u+1} (structureSheaf X.toSchPseudofunctor) V).mapHomologicalComplex
          (.up ℤ)) ⋙ @DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
        (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor V) DerivedCategory.Q
      obtain ⟨he⟩ := etaleDerivedCompQIso X hX
      obtain ⟨h⟩ := sliceDerivedCommutes (structureSheafComparison X) V e he S₀ L
        (fun Z => ⟨(Localization.fac _ (sliceRestriction_inverts_quasiIso
          X.toSchPseudofunctor V) DerivedCategory.Q).app Z⟩)
        (fun Z => ⟨S.mapDerivedCategoryFactors.app Z⟩) P
      exact ⟨L.mapIso (e.counitIso.app K).symm ≪≫ h.symm ≪≫
        G.mapDerivedCategory.mapIso hF ≪≫ G.mapDerivedCategoryFactors.app F⟩
    obtain ⟨hE⟩ := hE0
    letI : HasBinaryProducts (Over V) :=
      CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
    obtain ⟨D, hD, hDQ, ⟨d⟩⟩ := boundedTensorSingleModel (R.over V) E a b
      (fun j hj => G.map_isZero (hz j hj))
      (fun j hj hj' => restrictScalarsIso_isFiniteLocallyFree c (F.X j) (hf j hj hj'))
      (M.over V) (sliceRestriction_isQuasicoherent M hM V) q
    letI : L.Monoidal := (derivedSliceRestriction_monoidal V R).some
    let N := (DerivedCategory.singleFunctor (DifferentialStackModules X) q).obj M
    have t : L.obj (K ⊗ N) ≅ DerivedCategory.Q.obj D :=
      (Functor.Monoidal.μIso L K N).symm ≪≫
        (hE ⊗ᵢ (S.mapDerivedCategorySingleFunctor q).app M) ≪≫ d
    have j : H.over V ≅ D.homology n :=
      ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso S n).app (K ⊗ N)).symm ≪≫
        (DerivedCategory.homologyFunctor B n).mapIso t ≪≫
        (DerivedCategory.homologyFunctorFactors B n).app D
    refine ⟨?_, fun hn => (Stacks.HomologicalComplex.isZero_homology_of_isZero_X
      D n (hD n hn)).of_iso j⟩
    let G' := SheafOfModules.restrictScalars.{u+1} c.inv
    letI : PreservesFiniteLimits G' := (sheafRestrictEquivalence c.symm).2.1
    letI : PreservesFiniteColimits G' := (sheafRestrictEquivalence c.symm).2.2
    letI : G'.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _
      (sheafRestrictEquivalence c.symm).2.2
    letI : G'.PreservesZeroMorphisms := CategoryTheory.Functor.preservesZeroMorphisms_of_additive G'
    letI : G'.PreservesHomology := Functor.preservesHomologyOfExact G'
    have hqc := affineEtaleSlice_homology_qcoh X hX V haff
      ((G'.mapHomologicalComplex (.up ℤ)).obj D)
      (fun m => isQuasicoherent_restrictScalars_of_iso c.symm (hDQ m)) n
    have hqc' : (G'.obj (D.homology n)).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent _).prop_of_iso ((D.sc n).mapHomologyIso G') hqc
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((sheafRestrictEquiv c).counitIso.app (D.homology n) ≪≫ j.symm)
      (isQuasicoherent_restrictScalars_of_iso c hqc')
  refine ⟨?_, fun hn => Stacks.SheafOfModules.isZero_of_coversTop hcov H
    (fun i => (loc i).2 hn)⟩
  let W : Set.range U → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := Subtype.val
  have hw : (etaleTopology X.toSchPseudofunctor).CoversTop W := by
    intro Z
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ (hcov Z)
    rintro Y f ⟨i, hi⟩
    exact ⟨⟨U i, i, rfl⟩, hi⟩
  haveI : ∀ w, (H.over (W w)).IsQuasicoherent := by
    rintro ⟨_, i, rfl⟩
    exact (loc i).1
  exact SheafOfModules.IsQuasicoherent.of_coversTop H W hw

end HodgeAtoms.Stack
