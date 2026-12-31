module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.instAdditiveSheafAddCommGrpCatΓ_hodgeAtoms_1
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms

universe w v u

set_option quotPrecheck false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

variable [HasFiniteProducts (WithTerminal C)] {ι : Type w}

attribute [local instance] _root_.HodgeAtoms.instTensorSignsNatUp_hodgeAtoms


attribute [local instance] siteCechTotalComplexShape

local instance : (siteCechPresheaf (J := J) (D := AddCommGrpCat)).PreservesZeroMorphisms := by
  refine ⟨fun F G => ?_⟩
  apply NatTrans.ext
  funext U
  obtain ⟨U | _⟩ := U
  · rfl
  · exact Functor.map_zero (Sheaf.Γ J AddCommGrpCat.{w}) F G




end HodgeAtoms
