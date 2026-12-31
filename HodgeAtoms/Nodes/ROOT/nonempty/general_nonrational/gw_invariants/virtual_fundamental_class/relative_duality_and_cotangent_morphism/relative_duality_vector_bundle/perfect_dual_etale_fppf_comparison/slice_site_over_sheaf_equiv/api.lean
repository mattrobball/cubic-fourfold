module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- The first projection of the underlying diagonal section is the terminal
slice object's structure map. -/
theorem chartDiagonalSection_fst [HasSheafify J (Type w)] (U : C) :
    let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
    (chartDiagonalSection U).left ≫ CartesianMonoidalCategory.fst Uhat Uhat =
      (⊤_ (Over Uhat)).hom := by
  let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  dsimp only [chartDiagonalSection, Over.comp_left]
  rw [Over.mkIdTerminal_from_left]
  change ((⊤_ (Over Uhat)).hom ≫ CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)) ≫
    CartesianMonoidalCategory.fst _ _ = (⊤_ (Over Uhat)).hom
  simp

end HodgeAtoms.Stack
