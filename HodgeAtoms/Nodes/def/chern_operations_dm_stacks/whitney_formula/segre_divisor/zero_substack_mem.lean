module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.monoidal_map_curry_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexVanishingDifferential
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A map `φ : A ⟶ B` of finite locally free modules gives a section of `Hom(A, B)`. A test
object lies in the zero substack of that section exactly when `φ` vanishes at the object. -/
theorem homSectionZeroSubstack_prop_iff {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) {A B : StackFiniteLocallyFreeModule Y.X} {a b : ℕ}
    (hA : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (A.pullback x).rank t = a)
    (hB : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = b)
    (φ : A.carrier ⟶ B.carrier) :
    let toComm := SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom
    ∀ (hHom : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
        ((ihom (toComm.obj (stackFiniteLocallyFree_toEtale A))).obj
          (toComm.obj (stackFiniteLocallyFree_toEtale B))))
      (T : Scheme.{u}) (x : Y.X.toSchPseudofunctor.obj ⟨op T⟩),
      (locallyFreeSectionZeroSubstack hY
          ((ihom (toComm.obj (stackFiniteLocallyFree_toEtale A))).obj
            (toComm.obj (stackFiniteLocallyFree_toEtale B))) hHom
          (MonoidalClosed.curry' (toComm.map (stackFiniteLocallyFree_toEtaleMap φ)))).objects.prop
            ⟨op T⟩ x ↔
        stackFiniteLocallyFree_pullbackHom φ ⟨T, x⟩ = 0 := by
  intro toComm hHom T x
  let y : Y.X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let L := Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint y) hY (schemeStack_isDeligneMumford T))
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y.X hY
  have hAcomm := etaleModuleHasRank_comm_isFiniteLocallyFree hY A a hA
  letI : L.Monoidal := Sheaf.modulePullbackMonoidal _ _
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint y) hY (schemeStack_isDeligneMumford T))
  haveI : IsIso (TauCeti.dualTensorIhom (toComm.obj (stackFiniteLocallyFree_toEtale A))) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree
      (structureSheafCommRing Y.X.toSchPseudofunctor) _ hAcomm
  obtain ⟨hdual⟩ := (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app
    (Y := toComm.obj (stackFiniteLocallyFree_toEtale A))).mpr inferInstance
  letI : HasLeftDual (toComm.obj (stackFiniteLocallyFree_toEtale A)) := hdual
  have h1 := locallyFreeSectionZeroSubstack_objects_prop hY
    ((ihom (toComm.obj (stackFiniteLocallyFree_toEtale A))).obj
      (toComm.obj (stackFiniteLocallyFree_toEtale B))) hHom
    (MonoidalClosed.curry' (toComm.map (stackFiniteLocallyFree_toEtaleMap φ))) T x
  have h2 := etalePullback_section_zero_iff_imageDual_zero hY
    ((ihom (toComm.obj (stackFiniteLocallyFree_toEtale A))).obj
      (toComm.obj (stackFiniteLocallyFree_toEtale B))) hHom
    (MonoidalClosed.curry' (toComm.map (stackFiniteLocallyFree_toEtaleMap φ))) T
    (projectiveBundlePoint y)
  have h3 := monoidal_map_curry_zero_iff L (toComm.map (stackFiniteLocallyFree_toEtaleMap φ))
  have h4 := etalePullback_toEtaleMap_eq_zero_iff Y hY hA hB φ y
  exact h1.trans (h2.symm.trans (h3.trans h4))

end HodgeAtoms.Stack
