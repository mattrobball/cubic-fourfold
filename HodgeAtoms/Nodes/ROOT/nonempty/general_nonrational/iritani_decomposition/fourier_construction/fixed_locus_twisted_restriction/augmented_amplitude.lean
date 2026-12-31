module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.ResidueField

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack CategoryTheory.Limits

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
/-- Combine two comparisons through additive functors into a comparison of sums. -/
theorem bigJFixed_biprod_transport {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [HasBinaryBiproducts E] (F : C ⥤ E) (Q : D ⥤ E)
    [F.Additive] [Q.Additive] {G T : C} {P B : D}
    [HasBinaryBiproduct G T] [HasBinaryBiproduct P B]
    (a : F.obj G ≅ Q.obj P) (b : F.obj T ≅ Q.obj B) :
    Nonempty (F.obj (G ⊞ T) ≅ Q.obj (P ⊞ B)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have := preservesBinaryBiproducts_of_preservesBinaryProducts Q
  exact ⟨F.mapBiprod G T ≪≫ biprod.mapIso a b ≪≫ (Q.mapBiprod P B).symm⟩

/-- A globally presented two-term complex may be added on the same
étale charts that present a perfect complex of amplitude in degrees −1 and 0. -/
theorem bigJFixed_augmented_amplitude {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {G T : DerivedCategory (DifferentialStackModules X)} (P : GlobalTwoTermPresentation X hX G)
    (ht : PerfectAmplitudeComplex X hX T) : PerfectAmplitudeComplex X hX (G ⊞ T) := by
  obtain ⟨I,W,w,het,cov,pres⟩ := ht
  refine ⟨I,W,w,het,cov,fun i => ?_⟩
  obtain ⟨hV,instV,B,hz,hb,⟨eB⟩⟩ := pres i
  let := instV
  let V := W i
  let v := w i
  have hv_etale := het i
  let c : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let R := HomologicalComplex.double P.differential c
  have hR : ∀ n, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (R.X n) := by
    intro n hn
    rcases hn with rfl|rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
        (HomologicalComplex.doubleXIso₀ P.differential c).symm P.neg_locallyFree
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
        (HomologicalComplex.doubleXIso₁ P.differential c (by decide)).symm P.zero_locallyFree
  let φv : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism v hX hV
  let Pv := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack V).toSchPseudofunctor) φv
  have hv_flat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v := by
    refine ⟨hv_etale.1, hv_etale.2.1, fun T t => ?_⟩
    obtain ⟨Z, π, hE⟩ := hv_etale.2.2 T t
    refine ⟨Z, π, ?_⟩
    have : Etale (yoneda.preimage (π.a ≫ Z.toBase)) := hE
    change AlgebraicGeometry.Flat (yoneda.preimage (π.a ≫ Z.toBase))
    infer_instance
  let αv := (sheafCompose (etaleTopology (schemeStack V).toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{1})).map φv.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{1}
      (etaleTopology (schemeStack V).toSchPseudofunctor)).inv.app
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor))
  have : (PresheafOfModules.pushforward.{1} (F := 𝟭 _) αv.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) αv.hom)
  have : (SheafOfModules.pushforward.{1} (F := 𝟭 _)
      (J := etaleTopology (schemeStack V).toSchPseudofunctor)
      (K := etaleTopology (schemeStack V).toSchPseudofunctor) αv).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{1}
      (F := 𝟭 _) (J := etaleTopology (schemeStack V).toSchPseudofunctor)
      (K := etaleTopology (schemeStack V).toSchPseudofunctor) αv).isRightAdjoint
  have : Pv.Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φv)
  have hExactV := (Sheaf.modulePullback_preserves_flat
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack V).toSchPseudofunctor) φv).2
      (representableFlat_induces_ringedToposFlat v hX hV hv_flat)
  have : Limits.PreservesFiniteLimits Pv := hExactV.1
  have : Limits.PreservesFiniteColimits Pv := hExactV.2
  have hLiftV := (Sheaf.ringedToposTotalLeftPullback_structures _ _ φv).2.2.choose
  let eFV : Pv.mapDerivedCategory ≅ dmStackDerivedPullback v hX hV :=
    @asIso _ _ _ _ _ hLiftV
  let PV := (Pv.mapHomologicalComplex (ComplexShape.up ℤ)).obj R
  let F := dmStackDerivedPullback v hX hV
  have : F.Additive := Stacks.CategoryTheory.ExactOnHom.additive_of_adjunction
    (Sheaf.derivedPullbackDirectImageAdjunction _ _ φv).derivedAdj
  let eP : F.obj G ≅ DerivedCategory.Q.obj PV :=
    F.mapIso P.iso.symm ≪≫ eFV.symm.app (DerivedCategory.Q.obj R) ≪≫
      Pv.mapDerivedCategoryFactors.app R
  let O := ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
  let ev (n : ℤ) := HomologicalComplex.eval (SheafOfModules.{1} O) (ComplexShape.up ℤ) n
  let Q : CochainComplex (SheafOfModules.{1} O) ℤ ⥤ DerivedCategory (SheafOfModules.{1} O) := DerivedCategory.Q
  have : Q.Additive := inferInstanceAs (DerivedCategory.Q (C := SheafOfModules.{1} O)).Additive
  refine ⟨hV,instV,PV ⊞ B, ?_, ?_, bigJFixed_biprod_transport F Q eP eB⟩
  · intro n hn hm
    have h₁ : IsZero (PV.X n) := Pv.map_isZero
      (HomologicalComplex.isZero_double_X P.differential c n hn hm)
    refine IsZero.of_iso ?_ ((ev n).mapBiprod PV B)
    apply (IsZero.iff_id_eq_zero _).2
    apply biprod.hom_ext
    · exact h₁.eq_of_tgt _ _
    · exact (hz n hn hm).eq_of_tgt _ _
  · intro n hn
    have h := dmModulePullback_preserves_isFiniteLocallyFree v hX hV (R.X n) (hR n hn)
    rw [dmModulePullback_def] at h
    have h' : SheafOfModules.isFiniteLocallyFree O (PV.X n) := h
    exact (SheafOfModules.isFiniteLocallyFree O).prop_of_iso ((ev n).mapBiprod PV B).symm
      (isFiniteLocallyFree_biprod (structureSheafCommRing (schemeStack V).toSchPseudofunctor) h' (hb n hn))
end HodgeAtoms
