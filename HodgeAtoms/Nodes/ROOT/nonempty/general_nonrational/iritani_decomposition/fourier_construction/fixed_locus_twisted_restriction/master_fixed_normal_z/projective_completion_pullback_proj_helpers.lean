module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_a
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

lemma isIso_of_isIso_dualFunctor_map {X : Scheme.{0}}
    {A B : FiniteLocallyFreeSheaf X} (f : A ⟶ B)
    (hf : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map f.op)) : IsIso f := by
  have hnat := FiniteLocallyFreeSheaf.evalIso_naturality f
  have hd : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map
      (FiniteLocallyFreeSheaf.dualFunctor.map f.op).op) :=
    Functor.map_isIso FiniteLocallyFreeSheaf.dualFunctor (FiniteLocallyFreeSheaf.dualFunctor.map f.op).op
  have hcomp : IsIso (f ≫ B.evalIso.hom) := by
    rw [hnat]
    exact (A.evalIso ≪≫ @asIso _ _ _ _ _ hd).isIso_hom
  exact IsIso.of_isIso_comp_right f B.evalIso.hom


lemma isIso_pullback_comp_of_dual_eq {Z P : Scheme.{0}}
    (p : P ⟶ Z) (s : Z ⟶ P) (E L : FiniteLocallyFreeSheaf Z) (q : E ⟶ L)
    {O A : FiniteLocallyFreeSheaf P} (j : O ⟶ (FiniteLocallyFreeSheaf.pullback p).obj E)
    (Q : (FiniteLocallyFreeSheaf.pullback p).obj E.dual ⟶ A) (c : O.dual ≅ A)
    (i : O.obj ⟶ (pback p).obj E.obj)
    (hi : j.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E) = i)
    (d : (pback p).obj E.dual.obj ⟶ A.obj)
    (hd : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E.dual).symm ≫ Q.hom = d)
    (hdual : (FiniteLocallyFreeSheaf.pullbackDualIso p E).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map j.op ≫ c.hom = Q)
    (h : IsIso ((pback s).map ((pback p).map
        (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫ d))) :
    IsIso ((pback s).map (i ≫ (pback p).map q.hom)) := by
  have hpb {B C : FiniteLocallyFreeSheaf P} (f : B ⟶ C) :
      IsIso ((FiniteLocallyFreeSheaf.pullback s).map f) ↔ IsIso ((pback s).map f.hom) := by
    have hh : IsIso ((FiniteLocallyFreeSheaf.pullback s).map f).hom ↔
        IsIso ((pback s).map f.hom) := by
      rw [FiniteLocallyFreeSheaf.pullback_map_hom, isIso_comp_left_iff, isIso_comp_right_iff]
    refine Iff.trans ?_ hh
    constructor
    · intro h1
      exact (ObjectProperty.ι _).map_isIso ((FiniteLocallyFreeSheaf.pullback s).map f)
    · intro h1
      have : IsIso ((ObjectProperty.ι _).map ((FiniteLocallyFreeSheaf.pullback s).map f)) := h1
      exact CategoryTheory.isIso_of_reflects_iso _ (ObjectProperty.ι _)
  let f := j ≫ (FiniteLocallyFreeSheaf.pullback p).map q
  have hf : i ≫ (pback p).map q.hom =
      f.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p L) := by
    dsimp only [f]
    rw [← hi, ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hf, Functor.map_comp, isIso_comp_right_iff, ← hpb]
  apply isIso_of_isIso_dualFunctor_map
  have hn := FiniteLocallyFreeSheaf.pullbackDualIso_naturality s f
  erw [← isIso_comp_left_iff (FiniteLocallyFreeSheaf.pullbackDualIso s ((FiniteLocallyFreeSheaf.pullback p).obj L)).hom, ← hn]
  refine IsIso.comp_isIso' ?_ (Iso.isIso_hom (FiniteLocallyFreeSheaf.pullbackDualIso s O))
  let a : L.dual ⟶ E.dual := FiniteLocallyFreeSheaf.dualFunctor.map q.op
  have hb : (FiniteLocallyFreeSheaf.pullback p).map a ≫ Q =
      (FiniteLocallyFreeSheaf.pullbackDualIso p L).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map f.op ≫ c.hom := by
    dsimp only [a, f]
    erw [← hdual, ← Category.assoc, FiniteLocallyFreeSheaf.pullbackDualIso_naturality p q,
      op_comp, Functor.map_comp, Category.assoc]
  have ha : ((FiniteLocallyFreeSheaf.pullback p).map a ≫ Q).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p L.dual) ≫ (pback p).map a.hom ≫ d := by
    rw [ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
      Category.assoc, Category.assoc, hd]
  have hq : IsIso ((FiniteLocallyFreeSheaf.pullback s).map
      ((FiniteLocallyFreeSheaf.pullback p).map a ≫ Q)) := by
    rw [hpb, ha, Functor.map_comp, isIso_comp_left_iff]
    exact h
  erw [hb, Functor.map_comp, isIso_comp_left_iff, Functor.map_comp] at hq
  exact (isIso_comp_right_iff _ ((FiniteLocallyFreeSheaf.pullback s).map c.hom)).mp hq

lemma pullback_tautologicalIncl_comp_isIso_of_degreeOne {Z : Scheme.{0}}
    (E Q : FiniteLocallyFreeSheaf Z) (q : E ⟶ Q)
    (sG : Z ⟶ Scheme.Modules.projectiveBundle ((Stack.dualQuasicoherent E).obj : Z.Modules))
    (hcomp_Q_iso : IsIso ((pback sG).map
      ((pback (Scheme.Modules.projectiveBundleπ ((Stack.dualQuasicoherent E).obj : Z.Modules))).map
          (FiniteLocallyFreeSheaf.dualFunctor.map q.op).hom ≫
        Stack.schemeDegreeOneQuotient E))) :
    IsIso ((pback sG).map
      (Stack.schemeTautologicalIncl E ≫
        (pback (Scheme.Modules.projectiveBundleπ ((Stack.dualQuasicoherent E).obj : Z.Modules))).map q.hom)) := by
  obtain ⟨j, Qf, c, hi, hd, hdual⟩ := Stack.schemeTautologicalIncl_flf E
  refine isIso_pullback_comp_of_dual_eq _ sG E Q q j Qf c _ hi _ hd ?_ hcomp_Q_iso
  with_reducible exact hdual

end HodgeAtoms
