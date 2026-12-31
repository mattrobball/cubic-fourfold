module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_helpers
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
import HodgeAtoms.Nodes.def.iritani.seidel_section_factor_shift_comparison.eulerFactorComparison
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.normalFactorValues
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.dual_first_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exceptional_line_twist_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
import HodgeAtoms.Nodes.def.algebraic_bundle_chern_class
import HodgeAtoms.Nodes.def.singular_chern_character.api
import HodgeAtoms.Nodes.def.topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.def.algebraic_bundle_chern_class.line_complex_class

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- The Euler value of a line bundle `L` at `t` is `t` minus the raw first Chern class of `L`. -/
theorem seidelEulerVal_line (XtF : SmoothProjectiveComplexVariety)
    (L : InvertibleSheaf XtF.over.left) (t : ℂ) :
    seidelEulerVal XtF ((InvertibleSheaf.toFiniteLocallyFree XtF.over.left).obj L) t = t • 1 -
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern XtF.over L) := by
  set VXtsheaf : FiniteLocallyFreeSheaf XtF.scheme :=
    (InvertibleSheaf.toFiniteLocallyFree XtF.over.left).obj L with hVXtsheafdef
  have hrank : VXtsheaf.rank (genericPoint XtF.scheme) = 1 := by
    rw [hVXtsheafdef]
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.rank_toFiniteLocallyFree_apply _ _
  have hE1obj : ((InvertibleSheaf.toFixedRankOne XtF.scheme).obj
      L).obj = VXtsheaf := by
    rw [hVXtsheafdef]
    exact InvertibleSheaf.toFixedRankOne_obj_obj XtF.scheme _
  have hrankgen : ∀ (r : ℕ) (hr : r = 1)
      (Er : FiniteLocallyFreeSheaf.FixedRank XtF.over.left r),
      Er.obj = ((InvertibleSheaf.toFixedRankOne XtF.scheme).obj
        L).obj →
      algebraicBundleSingularChernCharacter XtF.over r Er ℂ =
        algebraicBundleSingularChernCharacter XtF.over 1
          ((InvertibleSheaf.toFixedRankOne XtF.scheme).obj
            L) ℂ := by
    intro r hr Er hEr
    subst hr
    have hEr' : Er = (InvertibleSheaf.toFixedRankOne XtF.scheme).obj
        L :=
      CategoryTheory.ObjectProperty.FullSubcategory.ext hEr
    rw [hEr']
  have hch1of : DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      ((algebraicBundleSingularChernCharacter XtF.over
        (VXtsheaf.rank (genericPoint XtF.scheme))
        ⟨VXtsheaf, isConstantRank_rank_genericPoint VXtsheaf⟩ ℂ).1 1) =
      -(DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (algebraicLineBundleComplexFirstChern XtF.over
          L)) := by
    set E1 : FiniteLocallyFreeSheaf.FixedRank XtF.over.left 1 :=
      (InvertibleSheaf.toFixedRankOne XtF.scheme).obj
        L with hE1def
    obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension XtF.over.hom
    letI : SmoothOfRelativeDimension d XtF.over.hom := hd
    haveI : SecondCountableTopology (ComplexPoint XtF.over) :=
      ComplexPoint.secondCountableTopology (X := XtF.over)
    obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas XtF.over 1 E1
    have hdetOneIso : (FiniteLocallyFreeSheaf.determinant XtF.over.left 1).obj E1 ≅
        L := by
      let hdet := (Scheme.Modules.isFiniteLocallyFree XtF.over.left).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso XtF.over.left).app E1)
      have hcod : ((FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree
          XtF.over.left 1).obj E1).obj =
          L.obj := by
        have h := InvertibleSheaf.fixedRankOneEquiv_functor_obj_obj XtF.over.left
          L
        rw [InvertibleSheaf.fixedRankOneEquiv_functor XtF.over.left] at h
        exact h
      let edetMod : ((FiniteLocallyFreeSheaf.determinant XtF.over.left 1).obj E1).obj ≅
          L.obj :=
        hdet.trans (eqToIso hcod)
      exact (SheafOfModules.isInvertible XtF.over.left).isoMk edetMod
    have hsing1 : DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        ((singularChernCharacter (ComplexPoint XtF.over) (Fin 1 → ℂ)
          (topologicalVectorBundleOnPoints XtF.over 1 E1 a).Fiber ℂ).1 1) =
        DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (-(algebraicLineBundleComplexFirstChern XtF.over
            L)) := by
      have hfst := singularChernCharacter_fst_of_le (ComplexPoint XtF.over) (Fin 1 → ℂ)
        (topologicalVectorBundleOnPoints XtF.over 1 E1 a).Fiber ℂ ⟨1, by simp⟩
      have hfst' : DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint XtF.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          ((singularChernCharacter (ComplexPoint XtF.over) (Fin 1 → ℂ)
            (topologicalVectorBundleOnPoints XtF.over 1 E1 a).Fiber ℂ).1 1) =
          masterNormalChernClass (ComplexPoint XtF.over) (Fin 1 → ℂ)
            (topologicalVectorBundleOnPoints XtF.over 1 E1 a).Fiber ℂ ⟨1, by simp⟩ := by
        simpa using hfst
      rw [hfst', ← algebraicBundleChernClass_eq XtF.over 1 E1 a ℂ]
      have hone := algebraicBundleChernClass_one XtF.over d 1 E1 ⟨1, by simp⟩ rfl
      rw [hone, algebraicVectorBundleFirstChernClass_eq_determinant XtF.over d 1 E1,
        algebraicLineBundleFirstChernClass_eq_of_iso XtF.over d hdetOneIso,
        complexIntegralClass_algebraicLineBundleFirstChernClass XtF.over d
          L]
    have halg : algebraicBundleSingularChernCharacter XtF.over 1 E1 ℂ =
        singularChernCharacter (ComplexPoint XtF.over) (Fin 1 → ℂ)
          (topologicalVectorBundleOnPoints XtF.over 1 E1 a).Fiber ℂ :=
      algebraicBundleSingularChernCharacter_eq XtF.over 1 E1 a ℂ
    rw [hrankgen _ hrank _ hE1obj.symm, halg, hsing1]
    exact map_neg _ _
  rw [seidelEulerVal_rank_one XtF VXtsheaf hrank t, hch1of, sub_eq_add_neg]

/-- The exceptional divisor class is the raw first Chern class of the exceptional Cartier line. -/
theorem seidelExceptionalDivisorClass_eq (Xt : SmoothProjectiveComplexVariety)
    (X : Over (Spec (CommRingCat.of ℂ))) (I : X.left.IdealSheafData)
    (h : Xt.over = Over.mk (I.blowUpπ ≫ X.hom))
    {model : Σ G : Grp (Over (Spec (CommRingCat.of ℂ))),
      ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))}
    (g : degenerationGeometry X I model) :
    masterExceptionalDivisorClass X I g =
      algebraicLineBundleComplexFirstChern (Over.mk (I.blowUpπ ≫ X.hom))
        g.ordinaryCartier.toInvertibleSheaf := by
  have key : ∀ (Y : Over (Spec (CommRingCat.of ℂ))) (_ : Xt.over = Y) (L : InvertibleSheaf Y.left),
      -algebraicLineBundleComplexFirstChern Y L.dual = algebraicLineBundleComplexFirstChern Y L := by
    rintro _ rfl L
    obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Xt.over.hom
    letI : SmoothOfRelativeDimension d Xt.over.hom := hd
    haveI : SecondCountableTopology (ComplexPoint Xt.over) :=
      ComplexPoint.secondCountableTopology (X := Xt.over)
    haveI : CompactSpace (ComplexPoint Xt.over) := IsProjective.complexPoint_compactSpace
    rw [algebraicLineBundleComplexFirstChern_dual_of_iso Xt.over d L L (Iso.refl _), neg_neg]
  rw [masterExceptionalDivisorClass_eq]
  exact key _ h _

end HodgeAtoms
