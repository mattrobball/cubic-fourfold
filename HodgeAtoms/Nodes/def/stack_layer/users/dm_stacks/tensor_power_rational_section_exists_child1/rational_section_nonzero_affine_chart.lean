module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsEssentialImage

/-!
# A nonzero rational section is nonzero on an affine chart

If a representative of a nonzero rational section had zero value on every affine
étale object over its dense domain, sheaf separatedness over the affine cover
would make every value zero, and the germ would be the zero rational section.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a Deligne--Mumford stack, `M` an `O_X`-module on its small étale
site and `r` a representative of a rational section of `M`. If the germ of `r`
is nonzero, then some affine étale object lying over the dense domain of `r`
has nonzero value of `r`. -/
@[blueprint "rational_section_nonzero_affine_chart"]
theorem exists_affine_value_ne_zero_of_mk_ne_zero
    {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X M)
    (h : rationalSection.mk r ≠ zeroRationalSection X M) :
    ∃ W : denseOpenEtaleSubcategory X r.denseOpen,
      IsAffineEtaleObject W.obj ∧
        r.sectionData.val (op W) ≠
          (0 : M.val.presheaf.obj (Opposite.op W.obj)) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ V : denseOpenEtaleSubcategory X r.denseOpen,
      r.sectionData.val (op V) =
        (0 : M.val.presheaf.obj (Opposite.op V.obj)) := by
    intro V
    have hcov := affineEtale_coversByProperty X.toSchPseudofunctor V.obj
    refine Stacks.SheafOfModules.ChangeOfRings.sections_ext M hcov
      (t := r.sectionData.val (op V))
      (t' := (0 : M.val.obj (Opposite.op V.obj))) ?_
    intro Y g hg
    obtain ⟨Z, k, g₀, hZ, rfl⟩ := hg
    let Zsub : denseOpenEtaleSubcategory X r.denseOpen :=
      ⟨Z, denseOpenEtale_mem_of_hom r.denseOpen.val g₀ V.property⟩
    have hcompat :
        Stacks.SheafOfModules.ChangeOfRings.sectionRestrict M
            (r.sectionData.val (op V)) g₀ =
          r.sectionData.val (op Zsub) := by
      have hsec := Functor.sections_property r.sectionData
        (j := op V) (j' := op Zsub) (ObjectProperty.homMk g₀).op
      have h1 : (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map g₀.op
          (r.sectionData.val (op V)) = r.sectionData.val (op Zsub) := hsec
      rw [← Stacks.SheafOfModules.ChangeOfRings.coe_map_sectionRestrict M
        (r.sectionData.val (op V)) g₀]
      exact h1
    have hZzero : r.sectionData.val (op Zsub) =
        (0 : M.val.obj (Opposite.op Z)) := hcon Zsub hZ
    rw [← Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_sectionRestrict
        (X := Opposite.op V.obj) M (r.sectionData.val (op V)) g₀ k,
      hcompat, hZzero,
      Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_zero
        (X := Opposite.op Z) M k,
      Stacks.SheafOfModules.ChangeOfRings.sectionRestrict_zero
        (X := Opposite.op V.obj) M (k ≫ g₀)]
  have hrel : rationalSectionGermRelation X M r
      ⟨⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
        @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩,
        ⟨fun W => (0 : M.val.presheaf.obj (Opposite.op W.unop.1)),
          fun _ => map_zero (M.val.presheaf.map _).hom⟩⟩ :=
    ⟨r.denseOpen, Set.subset_inter subset_rfl (Set.subset_univ _),
      fun V => hall V.unop⟩
  exact h (rationalSection.sound hrel)

end HodgeAtoms.Stack
