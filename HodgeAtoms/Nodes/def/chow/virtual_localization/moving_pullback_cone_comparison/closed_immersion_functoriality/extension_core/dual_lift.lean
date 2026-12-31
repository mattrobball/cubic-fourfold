module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pre_exact
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_lift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import Mathlib.CategoryTheory.Abelian.ShortExact
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

private theorem coneSpecialization_liftExact {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (R : C ⥤ D) [R.IsEquivalence] [R.PreservesZeroMorphisms]
    (L : ShortComplex D) (hl : L.ShortExact) {U A Q : C}
    (u : R.obj U ≅ L.X₁) (a : R.obj A ≅ L.X₂) (q : R.obj Q ≅ L.X₃) :
    ∃ (j : U ⟶ A) (p : A ⟶ Q) (h : j ≫ p = 0),
      (ShortComplex.mk j p h).ShortExact ∧ R.map j ≫ a.hom = u.hom ≫ L.f ∧
        R.map p ≫ q.hom = a.hom ≫ L.g := by
  let j := R.preimage (u.hom ≫ L.f ≫ a.inv)
  let p := R.preimage (a.hom ≫ L.g ≫ q.inv)
  have hj : R.map j ≫ a.hom = u.hom ≫ L.f := by simp [j]
  have hp : R.map p ≫ q.hom = a.hom ≫ L.g := by simp [p]
  have h : j ≫ p = 0 := by
    apply R.map_injective
    rw [R.map_comp, R.map_zero, ← cancel_mono q.hom, Category.assoc, hp,
      reassoc_of% hj, L.zero, Limits.comp_zero, Limits.zero_comp]
  refine ⟨j,p,h,?_,hj,hp⟩
  apply (ShortExact.shortExact_map_iff R).mp
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := (ShortComplex.mk j p h).map R) (S₂ := L) u a q hj.symm hp.symm).symm hl

@[blueprint "HodgeAtoms.coneSpecialization_dualLift"]
theorem coneSpecialization_dualLift
    {k : Type} [Field k] {W : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (U A Q : StackFiniteLocallyFreeModule W.X)
    (L : ShortComplex (DifferentialStackModules W.X)) (hl : L.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) L.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) L.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor)) L.X₃) :
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison W.X).hom
    ∀ (u : R.obj (stackFiniteLocallyFree_toEtale U) ≅ L.X₃.dual)
      (a : R.obj (stackFiniteLocallyFree_toEtale A) ≅ L.X₂.dual)
      (q : R.obj (stackFiniteLocallyFree_toEtale Q) ≅ L.X₁.dual),
    ∃ (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier) (_ : j ≫ p = 0)
      (z : stackFiniteLocallyFree_toEtaleMap j ≫ stackFiniteLocallyFree_toEtaleMap p = 0),
      (ShortComplex.mk _ _ z).ShortExact ∧
      R.map (stackFiniteLocallyFree_toEtaleMap j) ≫ a.hom =
        u.hom ≫ (pre L.g).app (SheafOfModules.unit _) ∧
      R.map (stackFiniteLocallyFree_toEtaleMap p) ≫ q.hom =
        a.hom ≫ (pre L.f).app (SheafOfModules.unit _) := by
  intro R u a q
  obtain ⟨h,hs⟩ := coneSpecialization_preExact (structureSheafCommRing W.X.toSchPseudofunctor)
    L hl h₁ h₂ h₃
  obtain ⟨j,p,z,hz,hj,hp⟩ := coneSpecialization_liftExact R (ShortComplex.mk _ _ h) hs u a q
  obtain ⟨j,rfl⟩ := stackFiniteLocallyFree_toEtaleMap_surjective W hW.1 hW.2.2 U A j
  obtain ⟨p,rfl⟩ := stackFiniteLocallyFree_toEtaleMap_surjective W hW.1 hW.2.2 A Q p
  refine ⟨j,p,?_,z,hz,hj,hp⟩
  apply stackFiniteLocallyFree_toEtaleMap_injective hW.1 U Q
  rw [stackFiniteLocallyFree_toEtaleMap_comp, stackFiniteLocallyFree_toEtaleMap_zero, z]
end HodgeAtoms
