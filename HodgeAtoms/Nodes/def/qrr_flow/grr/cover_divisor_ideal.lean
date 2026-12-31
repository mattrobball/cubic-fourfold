module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.canonicalSection_zero_iff
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_zero_locus
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.RestrictedSection
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- If pullbacks of a map from an invertible sheaf to the structure sheaf vanish exactly on tests factoring through an effective Cartier subscheme, its source is isomorphic to the ideal line. -/
theorem qrrCover_divisorIdeal {C : Scheme.{0}} (M : InvertibleSheaf C)
    (f : M.obj ⟶ SheafOfModules.unit C.ringCatSheaf)
    {I : C.IdealSheafData} (hI : I.IsEffectiveCartier)
    (h : ∀ (Z : Scheme.{0}) (z : Z ⟶ C), (Scheme.Modules.pullback z).map f = 0 ↔ I ≤ z.ker) :
    Nonempty (M.obj ≅ hI.toInvertibleSheaf.obj) := by
  have htest (Z : Scheme.{0}) (z : Z ⟶ C) : f.imageIdealSheaf ≤ z.ker ↔ I ≤ z.ker := by
    have e := Stacks.Chow.ker_le_ker_iff_exists_comp_eq f.imageIdealSheaf.subschemeι z
    rw [Scheme.IdealSheafData.ker_subschemeι] at e
    exact e.trans ((exists_fac_subschemeι_imageIdealSheaf_iff M.obj f z).trans (h Z z))
  have eq : I = f.imageIdealSheaf := by
    apply le_antisymm
    · have e := htest _ f.imageIdealSheaf.subschemeι
      rw [Scheme.IdealSheafData.ker_subschemeι] at e
      exact e.mp le_rfl
    · have e := htest _ I.subschemeι
      rw [Scheme.IdealSheafData.ker_subschemeι] at e
      exact e.mpr le_rfl
  subst I
  rw [hI.toInvertibleSheaf_obj]
  have := hI.isInvertible_sheaf
  have := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible f.toImageIdealSheaf
  exact ⟨asIso f.toImageIdealSheaf⟩

end HodgeAtoms
