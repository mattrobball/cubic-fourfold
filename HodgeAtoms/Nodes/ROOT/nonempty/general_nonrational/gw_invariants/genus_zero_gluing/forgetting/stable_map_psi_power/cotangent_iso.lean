module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.cotangent_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_presentation_equiv
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Change the form of the target pseudofunctor in a 2-cell `a ≫ φ ≅ b` between maps out of
it. -/
private theorem nonempty_iso_of_heq_source {P P' U V : SchPseudofunctor.{0}} (h : P = P')
    {a : P ⟶ U} {a' : P' ⟶ U} {b : P ⟶ V} {b' : P' ⟶ V} (ha : HEq a a') (hb : HEq b b')
    (φ : U ⟶ V) (e : Nonempty (a ≫ φ ≅ b)) : Nonempty (a' ≫ φ ≅ b') := by
  subst h
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact e

/-- Change the form of the target pseudofunctor in a 2-cell `φ ≫ b ≅ a` between maps into
it. -/
private theorem nonempty_iso_of_heq_target {P P' U V : SchPseudofunctor.{0}} (h : P = P')
    {a : U ⟶ P} {a' : U ⟶ P'} {b : V ⟶ P} {b' : V ⟶ P'} (ha : HEq a a') (hb : HEq b b')
    (φ : U ⟶ V) (e : Nonempty (φ ≫ b ≅ a)) : Nonempty (φ ≫ b' ≅ a') := by
  subst h
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact e

/-- Any two presentations of the tautological curve over `M_{0,n}(Y, β)` give
isomorphic marked cotangent lines at each marking: both comparison properties
tie the projection and marked section to the canonical slice tautological curve
and its universal sections. -/
@[blueprint "stable_map_psi_power_cotangent_iso"]
theorem stableMapPsiPowerCotangentModule_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p q : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    Nonempty (stableMapPsiPowerCotangentModule Y n β hM p i ≅
      stableMapPsiPowerCotangentModule Y n β hM q i) := by
  have := degreeStableMapProperty_isClosed Y n β
  have hMabs : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := rfl
  obtain ⟨πp, hπp, hPp⟩ := p.exists_projection_iso
  obtain ⟨πq, hπq, hPq⟩ := q.exists_projection_iso
  choose σp hσp hsp using p.exists_section_iso
  choose σq hσq hsq using q.exists_section_iso
  obtain ⟨eMp, hMp⟩ := p.exists_jM_iso_liftStrongTrans
  obtain ⟨eMq, hMq⟩ := q.exists_jM_iso_liftStrongTrans
  obtain ⟨φ, hφ, hπ, hσ⟩ := exists_equiv_of_slice_presentations
    (tautologicalCurve Y n β).2 (universalSections Y n β)
    p.isSliceInclusion_iM p.isSliceInclusion_iU p.jM eMp hMp p.eU
    (fun a => p.eU_isEquivalence a.as.unop) πp σp hPp hsp
    q.isSliceInclusion_iM q.isSliceInclusion_iU q.jM eMq hMq q.eU
    (fun a => q.eU_isEquivalence a.as.unop) πq σq hPq hsq
  have hφ' : StackInGroupoids.Hom.IsFiberwiseEquiv (X := p.U) (Y := q.U) φ :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 hφ
  obtain ⟨eπ⟩ := nonempty_iso_of_heq_target hMabs hπp hπq φ hπ
  obtain ⟨eσ⟩ := nonempty_iso_of_heq_source hMabs (hσp i) (hσq i) φ (hσ i)
  obtain ⟨iso⟩ := markedCotangentIsoOfEquiv hM p.hU q.hU p.π q.π (p.σ i) (q.σ i) φ hφ'
    (eπ ≪≫ (ρ_ (show p.U.toSchPseudofunctor ⟶
      (stableMapDMRealization Y n β).X.toSchPseudofunctor from p.π)).symm) eσ
  rw [stableMapPsiPowerCotangentModule_def, stableMapPsiPowerCotangentModule_def,
    stackSectionCotangentModule_eq, stackSectionCotangentModule_eq,
    dmModulePullback_def, dmModulePullback_def]
  exact ⟨(SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (stableMapDMRealization Y n β).X).inv).mapIso iso⟩

end HodgeAtoms.Stack
