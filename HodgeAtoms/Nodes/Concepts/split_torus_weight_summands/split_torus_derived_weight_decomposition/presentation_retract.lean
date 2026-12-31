module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.compat_square_retract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.split_idempotent_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.basic
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.flf_closed
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- An equivariant presentation by vector bundles restricts to an equivariant direct summand: if an
equivariant idempotent of the complex represents the projector of `K` onto an equivariant summand
`M`, then its image is an equivariant presentation of `M` by vector bundles. -/
theorem EquivariantVectorBundlePresentation.exists_retractPresentation
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K M : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple)
    (descM : EquivariantActionGroupoidDescent S G hX action M hProd hDerivedProd
      hTriple hDerivedTriple)
    (j : M ⟶ K) (hj : IsEquivariantDerivedHom hX action descM desc j)
    (ρ : K ⟶ M) (hjρ : j ≫ ρ = 𝟙 M)
    (V : EquivariantVectorBundlePresentation (hDerivedProd := hDerivedProd)
      (hDerivedTriple := hDerivedTriple) hX action hProd hTriple K desc)
    (E : V.complex ⟶ V.complex) (hE : E ≫ E = E)
    (hEq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (E.f n) ≫
          (V.lin n).lin.hom =
        (V.lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (E.f n))
    (hρ : (DerivedCategory.Q (C := DifferentialStackModules X)).map E ≫ V.iso.hom =
      V.iso.hom ≫ ρ ≫ j) :
    ∃ (W : EquivariantVectorBundlePresentation (hDerivedProd := hDerivedProd)
        (hDerivedTriple := hDerivedTriple) hX action hProd hTriple M descM)
      (i : W.complex ⟶ V.complex) (t : V.complex ⟶ W.complex),
      i ≫ t = 𝟙 W.complex ∧ t ≫ i = E ∧
      ∀ n : ℤ,
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (i.f n) ≫
            (V.lin n).lin.hom =
          (W.lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (i.f n) := by
  obtain ⟨C, i, t, hit, hti⟩ := IsIdempotentComplete.idempotents_split V.complex E hE
  have hitn : ∀ n : ℤ, i.f n ≫ t.f n = 𝟙 (C.X n) := fun n => by
    rw [← HomologicalComplex.comp_f, hit, HomologicalComplex.id_f]
  have htin : ∀ n : ℤ, t.f n ≫ i.f n = E.f n := fun n => by
    rw [← HomologicalComplex.comp_f, hti]
  have hcomm : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (t.f n ≫ i.f n) ≫
          (V.lin n).lin.hom =
        (V.lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (t.f n ≫ i.f n) := by
    intro n
    rw [htin n]
    exact hEq n
  have hmap : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (i.f n) ≫
          (V.lin n).lin.hom =
        (dmStackModuleLinearization_retract_lin S G hX action hProd hTriple (V.lin n) (i.f n)
          (t.f n) (hitn n) (hcomm n)).hom ≫
          (dmModulePullback action.smul hX hProd).map (i.f n) := fun n =>
    dmStackModuleLinearization_retract_lin_map S G hX action hProd hTriple (V.lin n) (i.f n)
      (t.f n) (hitn n) (hcomm n)
  have hlin : ∀ n : ℤ, ∃ l : DmStackModuleLinearization S G hX action hProd hTriple (C.X n),
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (i.f n) ≫
          (V.lin n).lin.hom =
        l.lin.hom ≫ (dmModulePullback action.smul hX hProd).map (i.f n) := fun n =>
    ⟨{ lin := dmStackModuleLinearization_retract_lin S G hX action hProd hTriple (V.lin n)
          (i.f n) (t.f n) (hitn n) (hcomm n)
       unit := dmStackModuleLinearization_retract_unit_aux S G hX action hProd hTriple (V.lin n)
          (i.f n) (t.f n) (hitn n) _ (hmap n)
       cocycle := dmStackModuleLinearization_retract_cocycle_aux S G hX action hProd hTriple
          (V.lin n) (i.f n) (t.f n) (hitn n) _ (hmap n) }, hmap n⟩
  choose lin hi using hlin
  have hdiff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map (C.d n (n + 1)) ≫
          (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (C.d n (n + 1)) := by
    intro n
    have : IsSplitMono (i.f (n + 1)) := ⟨⟨t.f (n + 1), hitn (n + 1)⟩⟩
    rw [← cancel_mono ((dmModulePullback action.smul hX hProd).map (i.f (n + 1))), Category.assoc,
      Category.assoc, ← hi (n + 1), ← CategoryTheory.Functor.map_comp_assoc,
      ← CategoryTheory.Functor.map_comp, ← i.comm n (n + 1),
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      V.diff_equivariant n, reassoc_of% (hi n)]
  have hlf : ∀ n : ℤ, SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X n) := fun n =>
    isFiniteLocallyFree_of_retract_dm hX ⟨i.f n, t.f n, hitn n⟩ (V.locallyFree n)
  have hqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X n) := by
    intro n
    have : (C.X n).IsFinitePresentation := (hlf n).2
    exact (inferInstance : (C.X n).IsQuasicoherent)
  have hsq : (DerivedCategory.Q (C := DifferentialStackModules X)).map i ≫
      (DerivedCategory.Q (C := DifferentialStackModules X)).map t = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hit, CategoryTheory.Functor.map_id]
  have hsq' : ((DerivedCategory.Q (C := DifferentialStackModules X)).map t ≫
      (DerivedCategory.Q (C := DifferentialStackModules X)).map i) ≫ V.iso.hom =
      V.iso.hom ≫ ρ ≫ j := by
    rw [← CategoryTheory.Functor.map_comp, hti, hρ]
  obtain ⟨ψ, hψ⟩ := exists_iso_of_splitIdempotents V.iso _ _ hsq j ρ hjρ hsq'
  exact ⟨⟨C, hlf, hqc, lin, hdiff, ψ, cochainPresentationCompatSquare_of_retract hX action hProd
    hTriple desc descM j hj lin hdiff V.lin V.diff_equivariant i t hit hi ψ V.iso hψ
    V.compatible⟩, i, t, hit, hti, hi⟩

end HodgeAtoms
