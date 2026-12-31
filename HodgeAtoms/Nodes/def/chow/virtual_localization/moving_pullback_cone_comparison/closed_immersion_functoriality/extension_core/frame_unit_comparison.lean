module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_cut
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_of_values
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.frames
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option cleanup.letToHave false

/-- On the identity square the inverse cochain comparison restricts on
any chosen term to the inverse module identity comparison. -/
theorem coneSpecialization_frameUnitComparison (hX : IsDeligneMumford X)
    (K : CochainComplex Mod(X.toSchPseudofunctor) ℤ) (n : ℤ)
    {N : Mod(X.toSchPseudofunctor)} (l : K.X n ⟶ N) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
    let F := modulePullback R R φ
    letI := (modulePullback_preserves_kflat_and_quasi_iso R R φ).choose
    let a := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫ modulePullbackIdIso R
    let t := (ringedToposPullbackCochainComparison R R φ).app K
    ∃ (_ : IsIso t) (κ : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K),
      κ.f n ≫ F.map l = l ≫ a.inv.app N ∧
      (dmDerivedPullbackIdentityIso X hX).inv.app (DerivedCategory.Q.obj K) =
        DerivedCategory.Q.map κ ≫ inv t := by
  dsimp only
  let R := structureSheafCommRing X.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
  let a := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫ modulePullbackIdIso R
  let := (modulePullback_preserves_kflat_and_quasi_iso R R φ).choose
  let t := (ringedToposPullbackCochainComparison (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X.toSchPseudofunctor) φ).app K
  let f := modulePullback_preserves_kflat_and_quasi_iso R R φ
  let g := modulePullback_preserves_kflat_and_quasi_iso R R (RingedToposMorphism.id R)
  let := f.choose
  let := g.choose
  let := f.choose_spec.2
  let := g.choose_spec.2
  let c := ComplexShape.up ℤ
  let i := (NatIso.mapHomologicalComplex (modulePullbackTwoIso.{1}
    (etaleRingedToposIdentityIso X hX)) c).app K ≪≫
      (NatIso.mapHomologicalComplex (modulePullbackIdIso R) c).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ c).app K
  let j := (dmDerivedPullbackIdentityIso X hX).app (DerivedCategory.Q.obj K)
  have hj : j.hom = t ≫ DerivedCategory.Q.map i.hom := by
    have he := congrArg (fun u => u.hom.app (DerivedCategory.Q.obj K))
      (dmDerivedPullbackIdentityIso_eq hX)
    refine he.trans ((ringedToposPullbackCochainComparison_two_identity R φ
      (etaleRingedToposIdentityIso X hX) K).trans ?_)
    rw [← DerivedCategory.Q.map_comp]
    rfl
  have cancel {C : Type 2} [Category.{1} C] {A B D : C} (v : A ⟶ B) (e : B ≅ D) (u : A ≅ D)
      (h : u.hom = v ≫ e.hom) : ∃ _ : IsIso v, u.inv = e.inv ≫ inv v := by
    have hv : v = u.hom ≫ e.inv := by rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    subst v
    exact ⟨inferInstance, by simp⟩
  let q := DerivedCategory.Q.mapIso i
  refine (cancel (D := DerivedCategory.Q.obj K) t q j hj).elim fun ht hi => ⟨ht, i.inv, ?_, hi⟩
  · have h : i.inv.f n = a.inv.app (K.X n) := by
      change (𝟙 _ ≫ (modulePullbackIdIso R).inv.app (K.X n)) ≫ _ = _
      rw [Category.id_comp]
      rfl
    rw [h]
    exact (a.inv.naturality l).symm

end HodgeAtoms.Stack
