module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth

/-!
# Smooth charts of a base change of a smooth morphism of schemes
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {Z X : StackInGroupoids.{u}} {G S : Scheme.{u}} {g : StackInGroupoids.Hom Z X}
  {fst : StackInGroupoids.Hom Z (schemeStack G)} {toBase : StackInGroupoids.Hom X (schemeStack S)}
  {h : G ⟶ S}

/-- Let `g` be the base change of a smooth morphism of schemes. A smooth map to the source of `g`,
followed by `g`, is smooth. -/
theorem smooth_comp_of_isTwoCartesian (sq : IsTwoCartesian g fst toBase (schemeStackMap h))
    (hh : Smooth h) (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) :
    IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g) :=
  compositionRepresentableSmooth t g ht
    (isRepresentableWith_fst_of_isTwoCartesian sq (schemeStackMap_of_stableUnderBaseChange _ h hh))

/-- Let `g : Z ⟶ X` be the base change of a morphism of schemes. Every test point `y` of `Z` with an
arrow from its image to a smooth chart `r` of `X` maps to a smooth chart of `Z` over `r`. -/
theorem exists_chart_of_isTwoCartesian (sq : IsTwoCartesian g fst toBase (schemeStackMap h))
    (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) X)
    (hr : IsRepresentableWith (HoldsViaSome @Smooth) r)
    (y : Z.toSchPseudofunctor.CoGrothendieck)
    (v : (Pseudofunctor.CoGrothendieck.map g).obj y ⟶ schemePointObject r) :
    ∃ (T' : Scheme.{u}) (r' : StackInGroupoids.Hom (schemeStack T') Z)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) r') (v₁ : y ⟶ schemePointObject r')
      (v₂ : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject r') ⟶ schemePointObject r),
      (Pseudofunctor.CoGrothendieck.map g).map v₁ ≫ v₂ = v := by
  obtain ⟨r₀, ⟨er⟩⟩ := exists_schemeStackMap_iso (r.vcomp toBase)
  have hr₀ : schemeStackMap r₀ = r.vcomp toBase := (hom_schemeStack_eq_of_iso er).symm
  have hpb := IsPullback.of_hasPullback h r₀
  obtain ⟨cell, hcell⟩ := exists_twoCartesianCell sq
  obtain ⟨c₀, -⟩ := exists_twoCartesianCell (schemePullbackIsTwoCartesian hpb.flip)
  obtain ⟨r', α, β, -⟩ := exists_lift_of_withCell hcell
    (schemeStackMap (Limits.pullback.snd h r₀) ≫ r) (schemeStackMap (Limits.pullback.fst h r₀))
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (eqToIso hr₀.symm) ≪≫ c₀)
  have hcart : IsTwoCartesian r' (schemeStackMap (Limits.pullback.snd h r₀)) g r :=
    isTwoCartesian_paste_cancel_scheme S (hom_schemeStack_eq_of_iso β).symm hr₀
      (isTwoCartesian_swap sq) (schemePullbackIsTwoCartesian hpb) α
  obtain ⟨v₂, -, hv₂⟩ := hcart.exists_terminal_arrow
  obtain ⟨v₁, hv₁, -⟩ := (terminal_arrow_iff v₂).1 hv₂ y v
  exact ⟨_, r', isRepresentableWith_fst_of_isTwoCartesian hcart hr, v₁, v₂, hv₁⟩

end HodgeAtoms.Stack
