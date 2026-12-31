module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
import Mathlib.Algebra.Category.ModuleCat.Sheaf
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- A map of direct sums commuting with both projections has the product of the two images on sections. -/
theorem bigJFixed_test_image
    {X : StackInGroupoids.{0}} {M N A B : StackFiniteLocallyFreeModule X}
    (a : A.carrier ⟶ M.carrier) (b : B.carrier ⟶ N.carrier)
    (δ : (stackFiniteLocallyFree_biprod A B).carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier)
    (ha : δ ≫ stackFiniteLocallyFree_biprod_fst M N = stackFiniteLocallyFree_biprod_fst A B ≫ a)
    (hb : δ ≫ stackFiniteLocallyFree_biprod_snd M N = stackFiniteLocallyFree_biprod_snd A B ≫ b)
    (z : X.toSchPseudofunctor.CoGrothendieck)
    (m : (stackFiniteLocallyFree_biprod M N).carrier.val.obj (op z)) :
    (∃ d, δ.val.app (op z) d = m) ↔
      (∃ d, a.val.app (op z) d = (stackFiniteLocallyFree_biprod_fst M N).val.app (op z) m) ∧
      (∃ d, b.val.app (op z) d = (stackFiniteLocallyFree_biprod_snd M N).val.app (op z) m) := by
  obtain ⟨eAB, hfAB, hsAB, -, -⟩ := stackFiniteLocallyFree_biprod_sections_equiv A B
  obtain ⟨eMN, hfMN, hsMN, -, -⟩ := stackFiniteLocallyFree_biprod_sections_equiv M N
  have ha' : ∀ d : (stackFiniteLocallyFree_biprod A B).carrier.val.obj (op z),
      (stackFiniteLocallyFree_biprod_fst M N).val.app (op z) (δ.val.app (op z) d) =
        a.val.app (op z) ((stackFiniteLocallyFree_biprod_fst A B).val.app (op z) d) := by
    intro d
    have h := congrArg (fun f => f.val.app (op z) d) ha
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, ModuleCat.comp_apply, LinearMap.comp_apply] using h
  have hb' : ∀ d : (stackFiniteLocallyFree_biprod A B).carrier.val.obj (op z),
      (stackFiniteLocallyFree_biprod_snd M N).val.app (op z) (δ.val.app (op z) d) =
        b.val.app (op z) ((stackFiniteLocallyFree_biprod_snd A B).val.app (op z) d) := by
    intro d
    have h := congrArg (fun f => f.val.app (op z) d) hb
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, ModuleCat.comp_apply, LinearMap.comp_apply] using h
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨⟨(stackFiniteLocallyFree_biprod_fst A B).val.app (op z) d, ?_⟩,
      ⟨(stackFiniteLocallyFree_biprod_snd A B).val.app (op z) d, ?_⟩⟩
    · exact (ha' d).symm.trans
        (congrArg (fun x => (stackFiniteLocallyFree_biprod_fst M N).val.app (op z) x) hd)
    · exact (hb' d).symm.trans
        (congrArg (fun x => (stackFiniteLocallyFree_biprod_snd M N).val.app (op z) x) hd)
  · rintro ⟨⟨da, hda⟩, ⟨db, hdb⟩⟩
    have hd_fst : (stackFiniteLocallyFree_biprod_fst A B).val.app (op z)
        ((eAB (op z)).symm (da, db)) = da := by
      rw [← hfAB]
      simp
    have hd_snd : (stackFiniteLocallyFree_biprod_snd A B).val.app (op z)
        ((eAB (op z)).symm (da, db)) = db := by
      rw [← hsAB]
      simp
    refine ⟨(eAB (op z)).symm (da, db), ?_⟩
    apply (eMN (op z)).injective
    apply Prod.ext
    · simp only [hfMN]
      rw [ha', hd_fst]
      exact hda
    · simp only [hsMN]
      rw [hb', hd_snd]
      exact hdb

end HodgeAtoms
