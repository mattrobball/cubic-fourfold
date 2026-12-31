module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Transport along an isomorphism of sheaves of modules preserves nonzero rational
sections. -/
@[blueprint "rational_section_map_iso_ne_zero"]
theorem rationalSectionMapIso_ne_zero
    {X : StackInGroupoids.{u}}
    {F G : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    (φ : F ≅ G) (s : rationalSection X F) (hs : s ≠ zeroRationalSection X F) :
    rationalSectionMapIso φ s ≠ zeroRationalSection X G := by
  have hcomp : ∀ {A B : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
      (ψ : A ≅ B) (E : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (x : A.val.presheaf.obj (Opposite.op E)),
      (ψ.inv.val.app (op E)).hom ((ψ.hom.val.app (op E)).hom x) = x := by
    intro A B ψ E x
    have h := ConcreteCategory.congr_hom
      (Iso.hom_inv_id ((SheafOfModules.evaluation
        (structureSheaf X.toSchPseudofunctor) (op E)).mapIso ψ)) x
    exact h
  have hzero : ∀ {A B : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
      (ψ : A ≅ B),
      rationalSectionMapIso ψ (zeroRationalSection X A) = zeroRationalSection X B := by
    intro A B ψ
    rw [zeroRationalSection_eq_mk, zeroRationalSection_eq_mk, rationalSectionMapIso_mk]
    refine rationalSection.sound ⟨⟨Set.univ,
      @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology X),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology X)⟩,
      Set.subset_inter subset_rfl subset_rfl, fun V => ?_⟩
    exact map_zero (ψ.hom.val.app (op V.unop.1)).hom
  have hinv : ∀ {A B : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
      (ψ : A ≅ B) (t : rationalSection X A),
      rationalSectionMapIso ψ.symm (rationalSectionMapIso ψ t) = t := by
    intro A B ψ t
    refine rationalSection.inductionOn t (fun r => ?_)
    rw [rationalSectionMapIso_mk ψ r, rationalSectionMapIso_mk ψ.symm]
    refine rationalSection.sound ⟨r.1, Set.subset_inter subset_rfl subset_rfl, fun V => ?_⟩
    exact hcomp ψ V.unop.1 _
  intro h
  have h2 := congrArg (rationalSectionMapIso φ.symm) h
  rw [hinv φ s, hzero φ.symm] at h2
  exact hs h2

end HodgeAtoms.Stack
