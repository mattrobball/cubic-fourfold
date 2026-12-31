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

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A complex of finite locally free modules in degrees `-1` and `0` on a Deligne–Mumford stack has
perfect amplitude: its pullback to an étale atlas is a two-term presentation there. -/
theorem perfectAmplitudeComplex_of_twoTerm {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (R : CochainComplex (DifferentialStackModules X) ℤ) (hge : R.IsStrictlyGE (-1))
    (hle : R.IsStrictlyLE 0)
    (hR : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (R.X n)) :
    PerfectAmplitudeComplex X hX (DerivedCategory.Q.obj R) := by
  obtain ⟨V, v, hv_etale, hv_surj⟩ := hX.exists_etale_atlas
  refine ⟨PUnit, fun _ => V, fun _ => v, fun _ => hv_etale, ?_, ?_⟩
  · intro T t x
    obtain ⟨Z, π, hSurj⟩ := hv_surj.2.2 T t
    let m : π.U ⟶ T := yoneda.preimage (π.a ≫ Z.toBase)
    have hm_eq : yoneda.map m = π.a ≫ Z.toBase := yoneda.map_preimage _
    obtain ⟨z, hz⟩ := hSurj.surj x
    refine ⟨PUnit.unit, Z, Points.map π.a (schemePoint π.U z), ?_⟩
    have hcomp : Points.map Z.toBase (Points.map π.a (schemePoint π.U z)) =
        Points.map (yoneda.map m) (schemePoint π.U z) := by
      rw [← pointsMap_comp, hm_eq]
    rw [hcomp, ← hz]
    simp only [schemePoint, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (π.U.residueField z), ⟨π.U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (m.residueFieldMap z), ?_⟩
    change 𝟙 _ ≫ (π.U.fromSpecResidueField z ≫ m) =
      Spec.map (m.residueFieldMap z) ≫ T.fromSpecResidueField (m z)
    simp
  · intro _
    let hV := schemeStack_isDeligneMumford V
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
    refine ⟨hV, smallEtaleHasDerivedCategory (schemeStack V), PV, ?_, ?_,
      ⟨(eFV.symm.app (DerivedCategory.Q.obj R)) ≪≫
        Pv.mapDerivedCategoryFactors.app R⟩⟩
    · intro n hn1 hn0
      by_cases hlt : n < -1
      · exact Pv.map_isZero ((CochainComplex.isStrictlyGE_iff R (-1)).1 hge n hlt)
      · have hgt : 0 < n := by omega
        exact Pv.map_isZero ((CochainComplex.isStrictlyLE_iff R 0).1 hle n hgt)
    · intro n hn
      have h := dmModulePullback_preserves_isFiniteLocallyFree v hX hV (R.X n) (hR n hn)
      rw [dmModulePullback_def] at h
      exact h

end HodgeAtoms.Stack
