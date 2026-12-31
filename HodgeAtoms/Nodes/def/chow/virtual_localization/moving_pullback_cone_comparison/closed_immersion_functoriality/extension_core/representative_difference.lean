module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Algebra.Homology.DoubleProjectionSign
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemTriangles
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public section
namespace HodgeAtoms.Stack
open CategoryTheory HomologicalComplex Stacks.CochainComplex
open Stacks.ComplexShape (upIntRelNegOneZero)

/-- Two conormal representatives of one derived arrow differ by a map through the differential.
No projectivity assumption on either term is needed. -/
theorem coneSpecialization_representativeDifference {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {X Y M : C} (d : X ⟶ Y)
    (f g : double d upIntRelNegOneZero ⟶ (CochainComplex.singleFunctor C (-1)).obj M)
    (e : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    ∃ t : Y ⟶ M, (doubleXIso₀ d upIntRelNegOneZero).inv ≫ (f.f (-1) - g.f (-1)) ≫
      (singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom = d ≫ t := by
  let p := (doubleXIso₀ d upIntRelNegOneZero).inv ≫ (f.f (-1) - g.f (-1)) ≫
      (singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom
  have hp : doubleToSingleNegOne d p = f - g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    by_cases hn : n = -1
    · subst n
      simp only [doubleToSingleNegOne, mkHomToSingle_f, p, Category.assoc,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, sub_f_apply]
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) M n hn).eq_of_tgt _ _
  have h := Q_map_doubleToSingleNegOne_comp_shiftIso_inv d p
  rw [hp, Functor.map_sub, e, sub_self, Limits.zero_comp, eq_comm, neg_eq_zero] at h
  let S := DerivedCategory.singleFunctor C 0
  obtain ⟨b, hb⟩ := Stacks.CategoryTheory.yoneda_exact₁_of_distTriang
    (doubleTriangleQ_distinguished d upIntRelNegOneZero) (S.map p) h
  refine ⟨S.preimage b, S.map_injective ?_⟩
  change S.map p = S.map (d ≫ S.preimage b)
  rw [S.map_comp d, S.map_preimage]
  exact hb

end HodgeAtoms.Stack
