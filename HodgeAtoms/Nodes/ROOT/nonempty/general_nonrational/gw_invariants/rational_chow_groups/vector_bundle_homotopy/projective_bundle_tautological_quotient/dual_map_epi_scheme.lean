module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Abstract scheme-level lemma: the dual of `inclf` from `schemeTautologicalIncl_flf` is an
epimorphism after pulling back along any scheme morphism `s : X ⟶ T` and composing with an
isomorphism. -/
theorem dual_map_epi_of_scheme_factor {X Z T : Scheme.{u}} (s : X ⟶ Z) (π : Z ⟶ T)
    (E : FiniteLocallyFreeSheaf T)
    {L₀ : FiniteLocallyFreeSheaf Z}
    (inclf : L₀ ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    {O1 : FiniteLocallyFreeSheaf Z}
    (Qf : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O1)
    (codIso : FiniteLocallyFreeSheaf.dual L₀ ≅ O1)
    (hQf_epi : Epi Qf.hom)
    (hdual : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ codIso.hom = Qf)
    {E' : FiniteLocallyFreeSheaf X}
    (compIso : (FiniteLocallyFreeSheaf.pullback s).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅ E') :
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback s).map inclf ≫ compIso.hom).op).hom := by
  let E₀ := (FiniteLocallyFreeSheaf.pullback π).obj E
  have hdual_inclf_epi : Epi (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom := by
    have h1 : Epi ((FiniteLocallyFreeSheaf.pullbackDualIso π E).hom.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom ≫ codIso.hom.hom) := by
      have h2 : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom.hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom ≫ codIso.hom.hom = Qf.hom :=
        congrArg (fun f => f.hom) hdual
      rw [h2]; exact hQf_epi
    have h3 : Epi ((FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom ≫ codIso.hom.hom) :=
      epi_of_epi (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom.hom _
    have hc : codIso.hom.hom ≫ codIso.inv.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) codIso.hom_inv_id
    have h4 : (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom =
        ((FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom ≫ codIso.hom.hom) ≫
          codIso.inv.hom :=
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _))).symm
    rw [h4]
    have hinv : IsIso codIso.inv.hom :=
      ⟨codIso.hom.hom, congrArg (fun f => f.hom) codIso.inv_hom_id, hc⟩
    exact epi_comp' h3 hinv.epi_of_iso
  have hmap : FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback s).map inclf ≫ compIso.hom).op =
      FiniteLocallyFreeSheaf.dualFunctor.map compIso.hom.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map inclf).op := by
    rw [op_comp, Functor.map_comp]
  have hcompDualIso : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map compIso.hom.op).hom := by
    let invHom := FiniteLocallyFreeSheaf.dualFunctor.map compIso.inv.op
    have h1 : compIso.hom ≫ compIso.inv = 𝟙 _ := compIso.hom_inv_id
    have h2 : compIso.inv ≫ compIso.hom = 𝟙 _ := compIso.inv_hom_id
    refine ⟨invHom.hom, ?_, ?_⟩
    · change (FiniteLocallyFreeSheaf.dualFunctor.map compIso.hom.op ≫ invHom).hom = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, h2, op_id, CategoryTheory.Functor.map_id]
      rfl
    · change (invHom ≫ FiniteLocallyFreeSheaf.dualFunctor.map compIso.hom.op).hom = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, h1, op_id, CategoryTheory.Functor.map_id]
      rfl
  have hpullDualEpi : Epi ((FiniteLocallyFreeSheaf.pullback s).map
      (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op)).hom := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    have hmodEpi : Epi ((Scheme.Modules.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op).hom) := by
      have := hdual_inclf_epi
      exact schemeModulesPullback_map_epi _ _
    exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' hmodEpi (IsIso.epi_of_iso _))
  have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality s inclf
  have hrightEpi : Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      ((FiniteLocallyFreeSheaf.pullback s).map inclf).op).hom := by
    have h1 : (FiniteLocallyFreeSheaf.pullbackDualIso s E₀).hom.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map inclf).op).hom =
        ((FiniteLocallyFreeSheaf.pullback s).map
          (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s L₀).hom.hom :=
      congrArg (fun f => f.hom) hnat.symm
    have hIsoR : IsIso (FiniteLocallyFreeSheaf.pullbackDualIso s L₀).hom.hom :=
      ⟨(FiniteLocallyFreeSheaf.pullbackDualIso s L₀).inv.hom,
        congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.pullbackDualIso s L₀).hom_inv_id,
        congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.pullbackDualIso s L₀).inv_hom_id⟩
    have hRHS : Epi (((FiniteLocallyFreeSheaf.pullback s).map
        (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso s L₀).hom.hom) :=
      epi_comp' hpullDualEpi hIsoR.epi_of_iso
    rw [← h1] at hRHS
    have : Epi ((FiniteLocallyFreeSheaf.pullbackDualIso s E₀).hom.hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map
          ((FiniteLocallyFreeSheaf.pullback s).map inclf).op).hom) := hRHS
    exact epi_of_epi (FiniteLocallyFreeSheaf.pullbackDualIso s E₀).hom.hom _
  rw [hmap]
  exact epi_comp' hcompDualIso.epi_of_iso hrightEpi

/-- Abstract scheme-level factorization of a pulled-back `tautologicalInclAtPoint`-shaped
morphism through `FiniteLocallyFreeSheaf.pullback`. -/
theorem flf_pullback_factor_hom {X Z T : Scheme.{u}} (s : X ⟶ Z) (π : Z ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (L₀ : FiniteLocallyFreeSheaf Z)
    (inclf : L₀ ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (incl : L₀.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (hincl : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = incl)
    {E' : X.Modules}
    (tail : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback π).obj E.obj) ≅ E')
    (compIsoMod : ((FiniteLocallyFreeSheaf.pullback s).obj
      ((FiniteLocallyFreeSheaf.pullback π).obj E)).obj ≅ E')
    (hcomp : compIsoMod.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s _) ≫
        (Scheme.Modules.pullback s).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) ≫
        tail.hom) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s L₀) ≫
      (Scheme.Modules.pullback s).map incl ≫ tail.hom =
    ((FiniteLocallyFreeSheaf.pullback s).map inclf).hom ≫ compIsoMod.hom := by
  rw [FiniteLocallyFreeSheaf.pullback_map_hom s inclf, hcomp]
  rw [Category.assoc, Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, hincl]

end HodgeAtoms.Stack
