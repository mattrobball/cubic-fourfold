module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq

/-!
# Reindexing a derived pull-back along the reflexive equality
-/

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

section comparison

variable {X Y : StackInGroupoids.{u}}

local instance (φ : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)) :
    (modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) φ).Additive :=
  flatKFlatCochainPullbackMuCommAdditiveAux (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor) φ

variable
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]

local instance (φ : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor) φ).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor) φ).choose_spec.2

/-- The comparison of derived pull-backs along a composite of cells is the composite of the
comparisons. -/
private theorem dmEtaleDerivedTwoMorphism_trans
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (a : f ≅ g) (b : g ≅ k) :
    dmEtaleDerivedTwoMorphism hX hY (a ≪≫ b) =
      dmEtaleDerivedTwoMorphism hX hY a ≪≫ dmEtaleDerivedTwoMorphism hX hY b :=
  (dmEtaleDerivedTwoMorphism_eq hX hY (a ≪≫ b)).trans
    ((congrArg (fun t => totalPullbackTwoMorphismComparison.{u + 1} t)
      (etaleRingedToposTwoCellIso_trans hX hY a b)).trans
      (totalPullbackTwoMorphismComparison_trans (etaleRingedToposTwoCellIso hX hY a)
        (etaleRingedToposTwoCellIso hX hY b)))

/-- The comparison of derived pull-backs along the identity cell of a morphism is the identity. -/
private theorem dmEtaleDerivedTwoMorphism_refl
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    dmEtaleDerivedTwoMorphism hX hY (Iso.refl f) = Iso.refl _ := by
  have h := dmEtaleDerivedTwoMorphism_trans hX hY (Iso.refl f) (Iso.refl f)
  rw [Iso.refl_trans] at h
  apply Iso.ext
  exact (cancel_epi (dmEtaleDerivedTwoMorphism hX hY (Iso.refl f)).hom).mp
    ((congrArg Iso.hom h).symm.trans (Category.comp_id _).symm)

end comparison

/-- Reindexing along the reflexive equality is the identity. -/
@[blueprint "derived_pullback_equality_iso_rfl"]
theorem dmStackDerivedPullbackEqualityAppIso_rfl {Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    (E : DerivedCategory (DifferentialStackModules Z)) :
    dmStackDerivedPullbackEqualityAppIso f f rfl hZ hY E = Iso.refl _ :=
  congrArg (fun t => Iso.app t E) (dmEtaleDerivedTwoMorphism_refl hZ hY f)

/-- Reindexing along the inverse equality is the inverse. -/
@[blueprint "derived_pullback_equality_iso_symm"]
theorem dmStackDerivedPullbackEqualityAppIso_symm {Y Z : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom Y Z} (h : f = g) (hZ : IsDeligneMumford Z)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    (E : DerivedCategory (DifferentialStackModules Z)) :
    dmStackDerivedPullbackEqualityAppIso g f h.symm hZ hY E =
      (dmStackDerivedPullbackEqualityAppIso f g h hZ hY E).symm := by
  subst h
  rw [dmStackDerivedPullbackEqualityAppIso_rfl]
  rfl

/-- Naturality of the equality comparison in the object argument. -/
theorem dmStackDerivedPullbackEqualityAppIso_naturality {Y Z : StackInGroupoids.{u}}
    (f g : StackInGroupoids.Hom Y Z) (h : f = g) (hZ : IsDeligneMumford Z)
    (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Z)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules Y)]
    {K₁ K₂ : DerivedCategory (DifferentialStackModules Z)} (k : K₁ ⟶ K₂) :
    (dmStackDerivedPullback f hZ hY).map k ≫
        (dmStackDerivedPullbackEqualityAppIso f g h hZ hY K₂).hom =
      (dmStackDerivedPullbackEqualityAppIso f g h hZ hY K₁).hom ≫
        (dmStackDerivedPullback g hZ hY).map k := by
  subst h
  simp only [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.comp_id,
    Category.id_comp]

end HodgeAtoms
