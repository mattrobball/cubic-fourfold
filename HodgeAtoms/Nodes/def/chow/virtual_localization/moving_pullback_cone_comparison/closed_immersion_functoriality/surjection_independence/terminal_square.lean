module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.cartesian

/-!
# Terminal arrows give 2-Cartesian squares
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `t : T ⟶ Z` be a map from a scheme, `d` a test point of `D` over the scheme `P`, and `c` an arrow
from the image of `d` to the object of `t`, terminal among the arrows from images of test points of `D`.
Then `P` is the fibre product of `D` and `T` over `Z`. -/
theorem exists_isTwoCartesian_of_isTerminal {T : Scheme.{0}} {D Z : StackInGroupoids.{0}}
    {ν : StackInGroupoids.Hom D Z} (t : StackInGroupoids.Hom (schemeStack T) Z)
    (d : D.toSchPseudofunctor.CoGrothendieck)
    (c : (Pseudofunctor.CoGrothendieck.map ν).obj d ⟶ schemePointObject t)
    (hc : Nonempty (IsTerminal (CostructuredArrow.mk c))) :
    ∃ j : StackInGroupoids.Hom (schemeStack d.base) D,
      IsTwoCartesian j (schemeStackMap (show d.base ⟶ T from c.base)) ν t := by
  -- the point of `t` gives back `t`
  obtain ⟨α⟩ : Nonempty (@Iso ((schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (projectiveBundlePoint (schemePointObject t)) t) := by
    let F := Z.toSchPseudofunctor
    let x := schemePointObject t
    let e := (Pseudofunctor.yonedaCounitIso.{1} F T).app x.fiber
    let m : schemePointObject (projectiveBundlePoint x) ⟶ schemePointObject t :=
      (Pseudofunctor.CoGrothendieck.ι F T).map e.hom
    obtain ⟨α⟩ := nonempty_iso_of_schemePointObject_arrow (projectiveBundlePoint x) t m (𝟙 T) rfl
    let β : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((schemeStackMap (𝟙 T)).vcomp t) t :=
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack T).toSchPseudofunctor
          (schemeStack T).toSchPseudofunctor Z.toSchPseudofunctor (schemeStackMap (𝟙 T))
          (𝟙 (schemeStack T).toSchPseudofunctor)
          (@eqToIso ((schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory _ _ (schemeStackMap_id_eq T)) t ≪≫
        Bicategory.leftUnitor (show (schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from t)
    exact ⟨α.symm ≪≫ β⟩
  exact ⟨projectiveBundlePoint d, isTwoCartesian_of_iso_bottom α
    (isTwoCartesian_of_unique_arrow ν (z := schemePointObject t) c ((terminal_arrow_iff c).1 hc)
      c.base rfl)⟩

end HodgeAtoms.Stack
