module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_groupoid
import StacksFrontier.AlgebraicGeometry.Groupoids.OpenIdentityUnramifiedSource

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack
universe u

/-- The two projections of the 2-fibre product of a chart with itself differ by an automorphism
of the product. -/
theorem exists_iso_swap_of_isTwoCartesian {S : Scheme.{u}} {U R : Over S} (a b : R ⟶ U)
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack U.left) Q)
    (sq : IsTwoCartesian (schemeStackMap a.left) (schemeStackMap b.left) c c) :
    ∃ i : R ⟶ R, IsIso i ∧ i ≫ b = a := by
  obtain ⟨G, ho, ha, hs, ht⟩ := exists_groupoidScheme_of_isTwoCartesian a b c sq
  subst ho ha
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hs ht
  subst hs ht
  exact ⟨G.inverse, G.isIso_inverse, G.target_inverse⟩

/-- If the second projection of the 2-fibre product of a chart with itself is smooth and
quasi-compact, then so is the first. -/
theorem smooth_quasiCompact_fst_of_isTwoCartesian {S : Scheme.{u}} {U R : Over S} (a b : R ⟶ U)
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack U.left) Q)
    (sq : IsTwoCartesian (schemeStackMap a.left) (schemeStackMap b.left) c c)
    (hb : Smooth b.left) (hq : QuasiCompact b.left) :
    Smooth a.left ∧ QuasiCompact a.left := by
  obtain ⟨i, hi, rfl⟩ := exists_iso_swap_of_isTwoCartesian a b c sq
  have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget S).map i))
  rw [Over.comp_left]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
