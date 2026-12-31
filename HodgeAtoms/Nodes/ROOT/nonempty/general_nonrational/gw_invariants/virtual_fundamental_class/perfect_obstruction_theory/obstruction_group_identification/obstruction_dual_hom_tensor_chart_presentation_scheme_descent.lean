module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_chart_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_finite_descent
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Slice.RestrictionOfComplexes

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped IsMulCommutative
namespace HodgeAtoms.Stack

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
theorem schemeEtaleChart_bounded_model_descent
    (T : Scheme.{0}) (hX : IsDeligneMumford (schemeStack T))
    (I : CochainComplex (SheafOfModules.{1}
      (structureSheaf (schemeStack T).toSchPseudofunctor)) ℤ) (hI : I.IsKInjective) :
    let X := schemeStack T
    let A := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let C := ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I
    let model := fun U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      let L := ((SheafOfModules.overFunctor A U).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
      ∃ (a b : ℤ) (E : CochainComplex (SheafOfModules.{1} (A.over U)) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b → SheafOfModules.isFiniteLocallyFree (A.over U) (E.X n)) ∧
        Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj E)
    (∀ (B : Scheme.{0}) [IsAffine B] (e : B ⟶ T) [Etale e],
      ∃ (ι : Type) (_ : Finite ι) (W : ι → Scheme.{0}) (r : ∀ i, W i ⟶ B),
        (∀ i, IsAffine (W i)) ∧ (∀ i, Etale (r i)) ∧
        (∀ x : B, ∃ i, ∃ y : W i, r i y = x) ∧
        ∀ i, ∃ h : Etale (r i ≫ e), letI := h
          model (schemeEtaleObj T (r i ≫ e))) →
    ∀ (B : Scheme.{0}) [IsAffine B] (e : B ⟶ T) [Etale e], model (schemeEtaleObj T e) := by
  intro X A C model h
  let O := structureSheaf X.toSchPseudofunctor
  haveI comm (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      IsMulCommutative (O.obj.obj (op U)) :=
    assocSec_sectionsCommutative X.toSchPseudofunctor (Over.mk (𝟙 U))
  have hqc (n : ℤ) : (I.homology n).IsQuasicoherent := by
    apply qcoh_of_schemeEtaleChart_refinements T
    intro B hB e he
    obtain ⟨ι, hι, W, r, ha, hr, hc, hm⟩ := h B e
    choose et ht using hm
    let V := fun i => schemeEtaleObj T (r i ≫ e)
    obtain ⟨f, hf, -, -⟩ := schemeEtaleChart_flat_cover_sections e W r hc
    refine ⟨ι, V, f, hf, fun i => ?_⟩
    have hv : IsAffineEtaleObject (V i) := ⟨W i, ha i, ⟨Iso.refl _⟩⟩
    obtain ⟨E, _, _, _, _, hE, _, _, ⟨j⟩⟩ :=
      (affineSlice_bounded_model_iff X hX (V i) hv I).mp (ht i)
    exact affineSlice_qcoh_of_derived_model X hX (V i) hv I E hE j n
  intro B hB e he
  obtain ⟨ι, hι, W, r, ha, hr, hc, hm⟩ := h B e
  choose et ht using hm
  let U := schemeEtaleObj T e
  let V := fun i => schemeEtaleObj T (r i ≫ e)
  obtain ⟨f, -, hf, hs⟩ := schemeEtaleChart_flat_cover_sections e W r hc
  have hu : IsAffineEtaleObject U := ⟨B, hB, ⟨Iso.refl _⟩⟩
  have hv (i : ι) : IsAffineEtaleObject (V i) := ⟨W i, ha i, ⟨Iso.refl _⟩⟩
  exact (affineSlice_bounded_model_iff X hX U hu I).mpr
    (affineEtaleSlice_bounded_model_descent X hX U hu V f hv hf hs I hI hqc
      (fun i => (affineSlice_bounded_model_iff X hX (V i) (hv i) I).mp (ht i)))

end HodgeAtoms.Stack
