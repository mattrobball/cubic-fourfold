module
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open scoped ZeroObject
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "R[" X "]" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- A bundle in degree minus one and the zero object have two-term
models with ranks respectively (r,0) and (0,0). -/
theorem bigJFixed_single_rank {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (A : DifferentialStackModules X) (r : ℕ)
    (hf : SheafOfModules.isFiniteLocallyFree R[X] A)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison X).inv).obj A) r) :
    let P := fun (E : CochainComplex (DifferentialStackModules X) ℤ) (n : ℕ) =>
      E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree R[X] (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree R[X] (E.X 0) ∧
      EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison X).inv).obj (E.X (-1))) n ∧
      EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison X).inv).obj (E.X 0)) 0
    ∃ E Z, P E r ∧ P Z 0 ∧
      Nonempty (DerivedCategory.Q.obj E ≅ (DerivedCategory.singleFunctor _ (-1)).obj A) ∧
      IsZero (DerivedCategory.Q.obj Z) := by
  intro P
  let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv
  have hz (B : DifferentialStackModules X) (h : IsZero B) :
      EtaleModuleHasRank (F.obj B) 0 := by
    have h₀ : IsZero (⨁ fun _ : Fin 0 => SheafOfModules.unit R[X]) :=
      TauCeti.isZero_biproduct_of_isEmpty _
    exact etaleModuleHasRank_of_iso (F.mapIso (h₀.iso h)) (pot_rank_free_biprod X hX 0)
  let S := CochainComplex.singleFunctor (DifferentialStackModules X) (-1)
  have z (B : DifferentialStackModules X) : IsZero ((S.obj B).X 0) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) B 0 (by decide)
  have b (B : DifferentialStackModules X) (n : ℕ)
      (hb : SheafOfModules.isFiniteLocallyFree R[X] B)
      (hn : EtaleModuleHasRank (F.obj B) n) : P (S.obj B) n := by
    let e : (S.obj B).X (-1) ≅ B := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) B
    exact ⟨by unfold S; infer_instance, (S.obj B).isStrictlyLE_of_le (-1) 0 (by decide),
      ⟨(SheafOfModules.isLocallyFree R[X]).prop_of_iso e.symm hb.1,
       (SheafOfModules.isFinitePresentation R[X]).prop_of_iso e.symm hb.2⟩,
      isFiniteLocallyFree_of_isZero.{1,1,1} (z B), etaleModuleHasRank_of_iso (F.mapIso e.symm) hn, hz _ (z B)⟩
  exact ⟨S.obj A,S.obj 0,b A r hf hr,b 0 0 (isFiniteLocallyFree_of_isZero.{1,1,1} (isZero_zero _))
    (hz _ (isZero_zero _)),⟨Iso.refl _⟩,
    DerivedCategory.Q.map_isZero (S.map_isZero (isZero_zero _))⟩

end HodgeAtoms.Stack
