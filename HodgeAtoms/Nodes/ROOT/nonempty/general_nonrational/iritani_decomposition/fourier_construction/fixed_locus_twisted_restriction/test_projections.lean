module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.term_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_cone_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_pull
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The two projections on the direct sum of stack modules remain a product on the small étale site. -/
theorem bigJFixed_test_projections
    {X : StackInGroupoids.{0}} (M N : StackFiniteLocallyFreeModule X) :
    let U := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    IsIso (biprod.lift (U.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)))
      (U.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N)))) := by
  show IsIso (biprod.lift
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)))
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N))))
  set U := SheafOfModules.restrictScalars (structureSheafComparison X).hom with hUdef
  have : U.Additive := by rw [hUdef]; infer_instance
  obtain ⟨i, s, hisnd, hsfst, hifst, htot⟩ := stackFiniteLocallyFree_biprod_splitting M N
  have hsnd0 : s ≫ stackFiniteLocallyFree_biprod_snd M N = 0 := by
    have h := congrArg (fun q => s ≫ q) htot
    rw [Preadditive.comp_add, Category.comp_id] at h
    have hs1' : s ≫ stackFiniteLocallyFree_biprod_fst M N ≫ s = s := by
      rw [← Category.assoc, hsfst, Category.id_comp]
    rw [hs1'] at h
    have hpre : s ≫ stackFiniteLocallyFree_biprod_snd M N ≫ i = 0 := by
      calc s ≫ stackFiniteLocallyFree_biprod_snd M N ≫ i
          = (s ≫ stackFiniteLocallyFree_biprod_snd M N ≫ i + s) -
              s := (add_sub_cancel_right _ _).symm
        _ = s - s := by rw [h]
        _ = 0 := sub_self _
    have h2 := congrArg (· ≫ stackFiniteLocallyFree_biprod_snd M N) hpre
    rw [zero_comp] at h2
    have e : (s ≫ stackFiniteLocallyFree_biprod_snd M N ≫ i) ≫
        stackFiniteLocallyFree_biprod_snd M N =
        s ≫ stackFiniteLocallyFree_biprod_snd M N := by
      rw [← Category.assoc s (stackFiniteLocallyFree_biprod_snd M N) i,
        Category.assoc (s ≫ stackFiniteLocallyFree_biprod_snd M N) i
          (stackFiniteLocallyFree_biprod_snd M N), hisnd, Category.comp_id]
    exact e.symm.trans h2
  have e1 : U.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_biprod_fst M N)) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap s) =
      U.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_biprod_fst M N ≫ s)) := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp]
  have e2 : U.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_biprod_snd M N)) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap i) =
      U.map (stackFiniteLocallyFree_toEtaleMap
        (stackFiniteLocallyFree_biprod_snd M N ≫ i)) := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp]
  have e3 : U.map (stackFiniteLocallyFree_toEtaleMap s) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_biprod_fst M N)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp, hsfst,
      stackFiniteLocallyFree_toEtaleMap_id, CategoryTheory.Functor.map_id]
  have e4 : U.map (stackFiniteLocallyFree_toEtaleMap i) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_biprod_snd M N)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp, hisnd,
      stackFiniteLocallyFree_toEtaleMap_id, CategoryTheory.Functor.map_id]
  have e5 : U.map (stackFiniteLocallyFree_toEtaleMap s) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_biprod_snd M N)) = 0 := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp, hsnd0,
      stackFiniteLocallyFree_toEtaleMap_zero, Functor.map_zero]
  have e6 : U.map (stackFiniteLocallyFree_toEtaleMap i) ≫
        U.map (stackFiniteLocallyFree_toEtaleMap
          (stackFiniteLocallyFree_biprod_fst M N)) = 0 := by
    rw [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp, hifst,
      stackFiniteLocallyFree_toEtaleMap_zero, Functor.map_zero]
  refine ⟨⟨biprod.desc (U.map (stackFiniteLocallyFree_toEtaleMap s))
    (U.map (stackFiniteLocallyFree_toEtaleMap i)), ?_, ?_⟩⟩
  · rw [biprod.lift_desc, e1, e2, ← Functor.map_add,
      ← stackFiniteLocallyFree_toEtaleMap_add,
      add_comm (stackFiniteLocallyFree_biprod_fst M N ≫ s)
        (stackFiniteLocallyFree_biprod_snd M N ≫ i), htot,
      stackFiniteLocallyFree_toEtaleMap_id, CategoryTheory.Functor.map_id]
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [Category.assoc, Category.comp_id,
          biprod.inl_desc_assoc, biprod.lift_fst, e3, biprod.inl_fst]
      · simp only [Category.assoc, Category.comp_id,
          biprod.inl_desc_assoc, biprod.lift_snd, e5, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [Category.assoc, Category.comp_id,
          biprod.inr_desc_assoc, biprod.lift_fst, e6, biprod.inr_fst]
      · simp only [Category.assoc, Category.comp_id,
          biprod.inr_desc_assoc, biprod.lift_snd, e4, biprod.inr_snd]

end HodgeAtoms
