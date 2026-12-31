module

import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_criterion
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import StacksFrontier.Homology.Perfect.FiniteFlatCoverDescent
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.RingHom.Flat

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public import Mathlib.RingTheory.Spectrum.Prime.RingHom

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Stacks.StacksDraft.Perfect
open scoped IsMulCommutative
namespace HodgeAtoms.Stack
universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
/-- Bounded models with finite projective sections descend on an affine
étale slice along a finite flat family covering the spectrum of its ring. -/
theorem affineEtaleSlice_bounded_model_descent
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    {ι : Type u} [Finite ι] (V : ι → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (f : ∀ i, V i ⟶ U) (hV : ∀ i, IsAffineEtaleObject (V i))
    [IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op U))]
    [∀ i, IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op (V i)))]
    (hf : ∀ i, ((structureSheaf X.toSchPseudofunctor).obj.map (f i).op).hom.Flat)
    (hc : ∀ p : PrimeSpectrum ((structureSheaf X.toSchPseudofunctor).obj.obj (op U)),
      ∃ i, ∃ q : PrimeSpectrum ((structureSheaf X.toSchPseudofunctor).obj.obj (op (V i))),
        PrimeSpectrum.comap ((structureSheaf X.toSchPseudofunctor).obj.map (f i).op).hom q = p)
    (I : CochainComplex (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ n : ℤ, (I.homology n).IsQuasicoherent) :
    let O := structureSheaf X.toSchPseudofunctor
    let model := fun W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      let R := O.obj.obj (op W)
      let K := ((SheafOfModules.overFunctor O W).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
      ∃ (E : CochainComplex (SheafOfModules.{u+1} (O.over W)) ℤ) (a b : ℤ),
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        (∀ n, (E.X n).IsQuasicoherent) ∧
        (∀ n, Module.Finite R ((E.X n).val.obj (op (Over.mk (𝟙 W))))) ∧
        (∀ n, Module.Projective R ((E.X n).val.obj (op (Over.mk (𝟙 W))))) ∧
        Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E)
    (∀ i, model (V i)) → model U := by
  intro O model h
  let R : Type (u+1) := O.obj.obj (op U)
  let S : ULift.{u+1} ι → Type (u+1) := fun i => O.obj.obj (op (V i.down))
  letI : ∀ i, CommRing (S i) := fun i => inferInstanceAs (CommRing (O.obj.obj (op (V i.down))))
  let φ : ∀ i, R →+* S i := fun i => (O.obj.map (f i.down).op).hom
  let G := SheafOfModules.evaluation.{u+1} O (op U)
  let P := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  apply (affineEtaleSlice_perfect_iff X hX U hU I hI hqc).mp
  refine isPerfect_of_extendScalars_of_flat_of_comap_surjective
    (A := R) (S := S) φ (fun i => hf i.down) ?_ P ?_
  · intro p
    obtain ⟨i, q, hq⟩ := hc p
    exact ⟨ULift.up i, q, hq⟩
  · intro i
    obtain ⟨g, hg⟩ := affineEtaleEvaluation_flat_baseChange X hX (f i.down) hU
      (hV i.down) (hf i.down) I hI hqc
    have : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
    exact isPerfect_of_iso (asIso (DerivedCategory.Q.map g))
      ((affineEtaleSlice_perfect_iff X hX _ (hV i.down) I hI hqc).mpr (h i.down))

end HodgeAtoms.Stack
