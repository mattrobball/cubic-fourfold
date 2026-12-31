module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_compat_core

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- Abstract base-change compatibility for a composition `incl ≫ fst.hom` between Cartesian
finite locally free modules. -/
theorem comp_fst_baseChange_abstract {Z : StackInGroupoids.{u}}
    {L B M : StackFiniteLocallyFreeModule Z}
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
    (incl_y : (L.pullback y).obj ⟶ (B.pullback y).obj)
    (incl_y' : (L.pullback y').obj ⟶ (B.pullback y').obj)
    (fst_y : B.pullback y ⟶ M.pullback y)
    (fst_y' : B.pullback y' ⟶ M.pullback y')
    (hbc : (stackFiniteLocallyFree_trans L f).hom.hom ≫ incl_y' =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)) ≫
        (Scheme.Modules.pullback f.base).map incl_y ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (B.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans B f).hom.hom)
    (hfst : (stackFiniteLocallyFree_trans B f).hom ≫ fst_y' =
      (FiniteLocallyFreeSheaf.pullback f.base).map fst_y ≫
        (stackFiniteLocallyFree_trans M f).hom) :
    (stackFiniteLocallyFree_trans L f).hom.hom ≫ (incl_y' ≫ fst_y'.hom) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)) ≫
        (Scheme.Modules.pullback f.base).map (incl_y ≫ fst_y.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans M f).hom.hom := by
  have hfst_hom : (stackFiniteLocallyFree_trans B f).hom.hom ≫ fst_y'.hom =
      ((FiniteLocallyFreeSheaf.pullback f.base).map fst_y).hom ≫
        (stackFiniteLocallyFree_trans M f).hom.hom :=
    congrArg (fun φ => φ.hom) hfst
  have hnat :
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (B.pullback y)).symm ≫
        ((FiniteLocallyFreeSheaf.pullback f.base).map fst_y).hom =
      (Scheme.Modules.pullback f.base).map fst_y.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M.pullback y)).symm := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, hbc]
  simp only [Category.assoc]
  rw [hfst_hom]
  rw [← Category.assoc (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (B.pullback y)).symm),
    hnat]
  simp only [Category.assoc, Functor.map_comp]

/-- On `P = P_X(E ⊕ 𝒪_X)`, the coordinate `b_y : L_y ⟶ q^*E_y` commutes with the test-point
transition isomorphisms along any morphism `f : y' ⟶ y` in `CoGrothendieck P.X`. -/
theorem projectiveCompletion_coordBAtPoint_baseChange_eq
    {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    {y' y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    (stackFiniteLocallyFree_trans (projectiveCompletionTaut X hX E hE).line f).hom.hom ≫
        projectiveCompletionCoordBAtPoint X hX E hE y' =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((projectiveCompletionTaut X hX E hE).line.pullback y)) ≫
        (Scheme.Modules.pullback f.base).map (projectiveCompletionCoordBAtPoint X hX E hE y) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E).pullback y)).symm ≫
        (stackFiniteLocallyFree_trans
          (stackFiniteLocallyFree_pullback (projectiveCompletionProjPair X hX E hE).2.left E) f).hom.hom := by
  let q := (projectiveCompletionProjPair X hX E hE).2
  let taut := projectiveCompletionTaut X hX E hE
  let qMap := Pseudofunctor.CoGrothendieck.map q.left
  let M_P := stackFiniteLocallyFree_pullback q.left E
  let B_P := stackFiniteLocallyFree_pullback q.left (projectiveCompletionBundle X E)
  let G := stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)
  let hG := stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
    (stackFiniteLocallyFree_biprod_unit_rank E hE)
  have hL_tr : stackFiniteLocallyFree_trans taut.line f =
      tautologicalLineTrans X hX G hG f :=
    stackFiniteLocallyFree_trans_tautologicalLineModule X hX G hG f
  have hB_tr : stackFiniteLocallyFree_trans B_P f =
      stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) (qMap.map f) :=
    stackFiniteLocallyFree_trans_pullback q.left (projectiveCompletionBundle X E) f
  have hM_tr : stackFiniteLocallyFree_trans M_P f =
      stackFiniteLocallyFree_trans E (qMap.map f) :=
    stackFiniteLocallyFree_trans_pullback q.left E f
  have hbc : (stackFiniteLocallyFree_trans taut.line f).hom.hom ≫
      tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE) y' =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (taut.line.pullback y)) ≫
        (Scheme.Modules.pullback f.base).map
          (tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
            (stackFiniteLocallyFree_biprod_unit_rank E hE) y) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (B_P.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans B_P f).hom.hom := by
    rw [hL_tr, hB_tr]
    exact tautologicalInclAtPoint_baseChange
      (Y := X) (hY := hX) (F := projectiveCompletionBundle X E)
      (ρ := r + 1) (hF := stackFiniteLocallyFree_biprod_unit_rank E hE) f
  have hfst : (stackFiniteLocallyFree_trans B_P f).hom ≫
      (biprod.fst : (projectiveCompletionBundle X E).pullback (qMap.obj y') ⟶
        E.pullback (qMap.obj y')) =
      (FiniteLocallyFreeSheaf.pullback f.base).map
        (biprod.fst : (projectiveCompletionBundle X E).pullback (qMap.obj y) ⟶
          E.pullback (qMap.obj y)) ≫
        (stackFiniteLocallyFree_trans M_P f).hom := by
    rw [hB_tr, hM_tr]
    exact projectiveCompletionBundle_trans_fst X E (qMap.map f)
  simp only [projectiveCompletionCoordBAtPoint_eq]
  exact comp_fst_baseChange_abstract (L := taut.line) (B := B_P) (M := M_P) f
    (tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y)
    (tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
      (stackFiniteLocallyFree_biprod_unit_rank E hE) y')
    (biprod.fst : (projectiveCompletionBundle X E).pullback (qMap.obj y) ⟶
      E.pullback (qMap.obj y))
    (biprod.fst : (projectiveCompletionBundle X E).pullback (qMap.obj y') ⟶
      E.pullback (qMap.obj y'))
    hbc hfst

end HodgeAtoms.Stack
