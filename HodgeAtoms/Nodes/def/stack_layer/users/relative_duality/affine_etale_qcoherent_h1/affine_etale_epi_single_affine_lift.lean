module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.slice_w_equals_locally_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_disjoint_assemble.finite_disjoint_union

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- On the slice of `X_et` over an affine étale object `U`, every epimorphism of modules admits a
lift of any global section over a single affine object covering the terminal of the slice. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_epi_single_affine_lift"]
theorem affineEtaleEpiSingleAffineLift (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (A : Scheme.{u}) (_hA : IsAffine A)
    (_e : U.V ≅ AlgSpace.ofScheme.obj A)
    {P Q : SheafOfModules.{u + 1} ((structureSheaf X).over U)} (p : P ⟶ Q) [Epi p]
    (s : Q.sections) :
    ∃ (V : Over U), IsAffineEtaleObject V.left ∧
      Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
        ((etaleTopology X).over U) (Over.mk (𝟙 U)) ∧
      ∃ tV : P.val.obj (op V), p.val.app (op V) tV = s.val (op V) := by
  classical
  let J' := (etaleTopology X).over U
  have hsheaf : ∀ M : SheafOfModules.{u + 1} ((structureSheaf X).over U),
      Presieve.IsSheaf J' (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) := fun M =>
    (isSheaf_iff_isSheaf_of_type J' _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J' M.val.presheaf
        (forget AddCommGrpCat.{u + 1})).1 M.isSheaf)
  letI := slice_w_equals_locally_bijective X U
  obtain ⟨S, hS, hlift⟩ :=
    SheafOfModules.exists_app_eq_of_epi p (Over.mk (𝟙 U)) (s.val (op (Over.mk (𝟙 U))))
  have hfinite : ∃ (n : ℕ) (W' : Fin n → Over U) (j' : ∀ k, W' k ⟶ Over.mk (𝟙 U)),
      Sieve.ofArrows W' j' ∈ J' (Over.mk (𝟙 U)) ∧
      (∀ k, IsAffineEtaleObject (W' k).left) ∧ ∀ k, S (j' k) := by
    letI : ∀ V : Over U, IsMulCommutative (((structureSheaf X).over U).obj.obj (op V)) :=
      fun V => by
        let i := (sheafToPresheaf _ _).mapIso (structureSheafComparison_gen X)
        let e : ((structureSheaf X).over U).obj.obj (op V) ≃+*
            (structureSheafCommRing X).obj.obj (op V.left) :=
          (i.app (op V.left)).symm.ringCatIsoToRingEquiv
        exact ⟨⟨fun a b => e.injective
          ((e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm))⟩⟩
    obtain ⟨n, W', j', hcov, haff, hmem, -⟩ :=
      assocSecS_finiteAffineSubcover_gen X U (Over.mk (𝟙 U)) ⟨A, _hA, ⟨_e⟩⟩ S hS
    exact ⟨n, W', j', hcov, haff, hmem⟩
  obtain ⟨n, W', j', hcov', haff', hS'⟩ := hfinite
  choose t ht using fun k => hlift (j' k) (hS' k)
  have hunion : ∃ (V : Over U) (ι : ∀ k, W' k ⟶ V), IsAffineEtaleObject V.left ∧
      Sieve.ofArrows W' ι ∈ J' V ∧ (∀ k, Mono (ι k)) ∧
      ∀ (k l : Fin n) {Z : Over U} (a : Z ⟶ W' k) (b : Z ⟶ W' l),
        a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ J' Z := by
    exact affineEtale_finiteDisjointUnion X U A _e n W' haff' 
  obtain ⟨V, ι, hVaff, hVcov, hmono, hdisj⟩ := hunion
  have hsep : ∀ (M : SheafOfModules.{u + 1} ((structureSheaf X).over U))
      (x y : M.val.obj (op V)), (∀ k, M.val.map (ι k).op x = M.val.map (ι k).op y) → x = y := by
    intro M x y hxy
    refine ((hsheaf M).isSheafFor (Presieve.ofArrows W' ι) hVcov).isSeparatedFor.ext ?_
    rintro Y f ⟨k⟩
    exact hxy k
  have hglue : Presieve.IsSheafFor (P.val.presheaf ⋙ forget AddCommGrpCat.{u + 1})
      (Presieve.ofArrows W' ι) :=
    (hsheaf P).isSheafFor (Presieve.ofArrows W' ι) hVcov
  obtain ⟨tV, htV, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hglue t (by
    intro k l Z a b hab
    by_cases hkl : k = l
    · subst hkl
      rw [cancel_mono] at hab
      rw [hab]
    · exact ((hsheaf P).isSheafFor (⊥ : Sieve Z).arrows (by
        rw [Sieve.generate_sieve]
        exact hdisj k l a b hab hkl)).isSeparatedFor.ext (fun _ _ hf => False.elim hf))
  have hs : ∀ {Y Z : Over U} (f : Y ⟶ Z), Q.val.map f.op (s.val (op Z)) = s.val (op Y) :=
    fun f => s.property f.op
  refine ⟨V, hVaff, ?_, tV, ?_⟩
  · refine J'.superset_covering ?_ hcov'
    rintro Y f ⟨Z, h, g, hg, rfl⟩
    obtain ⟨k⟩ := hg
    exact ⟨V, h ≫ ι k, _, Presieve.singleton_self _, Over.mkIdTerminal.hom_ext _ _⟩
  · refine hsep Q _ _ fun k => ?_
    refine (PresheafOfModules.naturality_apply p.val (ι k).op tV).symm.trans ?_
    have h1 : P.val.map (ι k).op tV = t k := htV k
    rw [h1]
    exact (ht k).trans ((hs (j' k)).trans (hs (ι k)).symm)

end HodgeAtoms.Stack
