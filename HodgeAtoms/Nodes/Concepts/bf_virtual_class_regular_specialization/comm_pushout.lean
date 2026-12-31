module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.coefficients
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.MapOutOfAConstantComplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HomologicalComplex

namespace HodgeAtoms.Stack

universe u

/-- A right adjoint to a fully faithful functor preserves pushouts
whose four vertices have invertible counit. -/
theorem regularSpecialization_counitPushout {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) [IsIso adj.unit]
    {A B M N : D} {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N}
    (h : IsPushout δ u v d)
    [IsIso (adj.counit.app A)] [IsIso (adj.counit.app B)]
    [IsIso (adj.counit.app M)] [IsIso (adj.counit.app N)] :
    IsPushout (G.map δ) (G.map u) (G.map v) (G.map d) := by
  let _ : L.Full := adj.fullyFaithfulLOfIsIsoUnit.full
  let _ : L.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  apply IsPushout.of_map_of_faithful L
  apply h.of_iso (asIso (adj.counit.app A)).symm
    (asIso (adj.counit.app B)).symm (asIso (adj.counit.app M)).symm
    (asIso (adj.counit.app N)).symm
  all_goals
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  · exact (adj.counit.naturality δ).symm
  · exact (adj.counit.naturality u).symm
  · exact (adj.counit.naturality v).symm
  · exact (adj.counit.naturality d).symm

open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
/-- A strict two-term obstruction comparison on an affine chart gives a
pushout on sections over the identity object of the small étale site. -/
theorem regularSpecialization_commPushout {U : Scheme.{u}} [IsAffine U]
    {A B M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    (ha : A.IsQuasicoherent) (hb : B.IsQuasicoherent)
    (hm : M.IsQuasicoherent) (hn : N.IsQuasicoherent)
    {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N} (w : u ≫ d = δ ≫ v)
    (h₀ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) 0))
    (h₁ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) (-1))) :
    let G := SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))
      (op (schemeEtaleObj U (𝟙 U)))
    IsPushout (G.map δ) (G.map u) (G.map v) (G.map d) := by
  intro G
  let e := structureSheafComparison (schemeStack U)
  let F := SheafOfModules.restrictScalars.{u+1} e.inv
  have : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars_inv e
  let O := structureSheaf (schemeStack U).toSchPseudofunctor
  let L := associatedSheafFunctor O (schemeEtaleIdentity_isTerminal' U)
  let J := op (schemeEtaleObj U (𝟙 U))
  let G' := SheafOfModules.evaluation O J
  let adj : L ⊣ G' := associatedSheafAdjunction O (schemeEtaleIdentity_isTerminal' U)
  have : IsIso adj.unit := associatedSheaf_unit_isIso_of_affine
  have iso (Y : SheafOfModules.{u+1} (ringCatSheaf
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor))) (hY : Y.IsQuasicoherent) :
      IsIso (adj.counit.app (F.obj Y)) :=
    associatedSheaf_counit_isIso_of_qc_affine _ (isQuasicoherent_restrictScalars_of_iso e.symm hY)
  have := iso A ha
  have := iso B hb
  have := iso M hm
  have := iso N hn
  let r := (((sheafToPresheaf _ RingCat).mapIso e.symm).app J).ringCatIsoToRingEquiv
  apply IsPushout.of_map_of_faithful (ModuleCat.restrictScalars r.toRingHom)
  exact regularSpecialization_counitPushout adj ((regularSpecialization_pushout w h₀ h₁).map F)

end HodgeAtoms.Stack
