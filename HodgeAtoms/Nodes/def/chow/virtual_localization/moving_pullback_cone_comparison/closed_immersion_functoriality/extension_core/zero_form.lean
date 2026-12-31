module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_class_detects
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.PushforwardAffine
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)
local notation "value" j:arg T:arg u:arg x:arg =>
  normalConeSectionValue j T u (Scheme.Modules.Hom.app (Scheme.Hom.conormalObjIsoPullbackKer j).inv ⊤
    (Scheme.Hom.pullbackSections j (Scheme.Hom.ker j).sheaf ⊤
      ((Scheme.Hom.ker j).sectionMk (Subtype.val x)
        ((Scheme.IdealSheafData.sections_eq_ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩).ge
          ((pow_one (IT j)).le (Subtype.property x))))))
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility on global ideal classes determines the comparison of the
two conormal functionals in an affine square. -/
theorem coneSpecialization_zeroForm {Z W Q P : Scheme.{0}} [IsAffine Q] [IsAffine P]
    [IsAffine Z] {i : Z ⟶ Q} {a : W ⟶ P}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion a]
    {g : W ⟶ Z} {r : P ⟶ Q} (sq : a ≫ r = g ≫ i)
    (T : Over W) [IsAffine T.left]
    (c : (Over.map g).obj T ⟶ Over.mk i.normalConeToBase) (d : T ⟶ Over.mk a.normalConeToBase)
    (h : ∀ (x : ↥((IT i) ^ 1)) (y : ↥((IT a) ^ 1)), y.val = r.appTop x.val →
        value a T d y = value i ((Over.map g).obj T) c x) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj T)
        (c ≫ (MorphismProperty.Over.forget _ _ Z).map i.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalSquareMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv a.conormal T
            (d ≫ (MorphismProperty.Over.forget _ _ W).map a.normalConeToNormalSheafOver) := by
  let f := T.hom ≫ g
  let : i.conormal.obj.IsQuasicoherent := i.conormal.property
  let := Stacks.Modules.isQuasicoherent_pushforward_of_isAffine f
    (𝟙_ T.left.Modules) (by infer_instance)
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_top
  intro t
  obtain ⟨u,rfl⟩ := affine_conormal_lift i t
  let x : ↥((IT i) ^ 1) := ⟨i.ker.sheafι.app ⊤ u, (pow_one (IT i)).ge
    ((Scheme.IdealSheafData.sections_eq_ideal i.ker ⟨⊤, isAffineOpen_top _⟩).le
      (i.ker.sheafι_app_mem ⊤ u))⟩
  have mem : r.appTop x.val ∈ (IT a) ^ 1 := by
    have hx := (pow_one (IT i)).le x.property
    have hx0 := RingHom.mem_ker.mp ((Scheme.Hom.ker_appTop_eq_ideal_ker i).ge hx)
    rw [pow_one, ← Scheme.Hom.ker_appTop_eq_ideal_ker, RingHom.mem_ker]
    change (a ≫ r).appTop x.val = 0
    rw [sq]
    exact (congrArg g.appTop hx0).trans (map_zero g.appTop.hom)
  let y : ↥((IT a) ^ 1) := ⟨_,mem⟩
  have H := (h x y rfl).symm
  dsimp only [x] at H
  rw [Scheme.IdealSheafData.sectionMk_sheafι_app] at H
  simp only [normalConeSectionValue_def, conePointSectionValue_eq] at H
  rw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  unfold f
  rw [Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections]
  refine H.trans ?_
  let u' := a.ker.sectionMk y.val ((Scheme.IdealSheafData.sections_eq_ideal a.ker
    ⟨⊤,isAffineOpen_top _⟩).ge ((pow_one (IT a)).le y.property))
  have eq := conormalSquareMap_app_class sq ⊤ ⊤ le_top u u'
    (by
      have er : r.appLE ⊤ ⊤ le_top = r.appTop := r.appLE_eq_app
      rw [er]
      exact a.ker.sheafι_app_sectionMk (U := ⊤) y.val ((Scheme.IdealSheafData.sections_eq_ideal a.ker
        ⟨⊤,isAffineOpen_top _⟩).ge ((pow_one (IT a)).le y.property))) le_top
  erw [eq, Scheme.Hom.pullbackSectionsLE_top]
  rfl
end HodgeAtoms.Stack
