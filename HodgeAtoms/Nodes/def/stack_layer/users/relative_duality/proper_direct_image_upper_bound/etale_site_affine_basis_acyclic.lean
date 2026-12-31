module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
public import StacksFrontier.CategoryTheory.Sites.WeaklyContractible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- A sheaf of modules whose sections vanish over a class of objects covering the site is zero. -/
private theorem isZero_of_evaluation_isZero {C : Type (u + 1)} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{u + 1})
    {B : ObjectProperty C}
    (hB : Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B)
    (M : SheafOfModules.{u + 1} O)
    (h : ∀ U : C, B U →
      Limits.IsZero ((SheafOfModules.evaluation O (Opposite.op U)).obj M)) :
    Limits.IsZero M := by
  have hzero : ∀ (U : C) (x : M.val.obj (Opposite.op U)), x = 0 := by
    intro U x
    obtain ⟨I, Ui, f, hf, hBi⟩ := hB U
    have hsep : Presieve.IsSeparated J (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) := by
      apply Presieve.IsSheaf.isSeparated
      rw [← isSheaf_iff_isSheaf_of_type]
      exact ((sheafCompose J (forget AddCommGrpCat.{u + 1})).obj
        ⟨M.val.presheaf, M.isSheaf⟩).property
    refine (hsep _ hf).ext fun V g hg => ?_
    obtain ⟨W, a, _, ⟨i⟩, rfl⟩ := hg
    have hsub : Subsingleton (M.val.obj (Opposite.op (Ui i))) :=
      ModuleCat.subsingleton_of_isZero (h (Ui i) (hBi i))
    have hi : M.val.map (f i).op x = M.val.map (f i).op 0 := hsub.elim _ _
    change M.val.map (a ≫ f i).op x = M.val.map (a ≫ f i).op 0
    rw [op_comp, PresheafOfModules.map_comp_apply, PresheafOfModules.map_comp_apply, hi]
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U x
  exact (hzero U.unop _).trans (hzero U.unop _).symm

/-- The affine étale charts form an acyclic basis of the small étale site of a
Deligne–Mumford stack: they cover the site, quasi-coherent modules
have no higher cohomology over them, and sections over them detect zero modules. -/
@[blueprint "stack_etale_site_affine_basis_acyclic"]
theorem etaleSiteAffineBasisAcyclic {S : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    ∃ B : ObjectProperty (AlgebraicSpaceEtaleObject S.toSchPseudofunctor),
      Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects
        (etaleTopology S.toSchPseudofunctor) B ∧
      (∀ (U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor), B U →
        ∀ (M : SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))),
          SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) M →
          ∀ (p : ℕ), 0 < p → Limits.IsZero
            (((SheafOfModules.evaluation.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
              (Opposite.op U)).rightDerived p).obj M)) ∧
      (∀ (M : SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))),
        SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) M →
        (∀ (U : AlgebraicSpaceEtaleObject S.toSchPseudofunctor), B U →
          Limits.IsZero
            ((SheafOfModules.evaluation
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
              (Opposite.op U)).obj M)) →
        Limits.IsZero M) := by
  refine ⟨fun U => IsAffineEtaleObject U, etale_hasEnoughObjects, ?_, ?_⟩
  · intro U hU M hM p hp
    exact etale_vanishing hS U hU p hp M hM
  · intro M _ h
    exact isZero_of_evaluation_isZero _ etale_hasEnoughObjects M h

end HodgeAtoms.Stack
