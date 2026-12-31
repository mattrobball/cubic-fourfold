module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.label_vertical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Cones
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open CategoryTheory.Limits
open Pseudofunctor.CoGrothendieck (map)
variable {W C : Scheme.{0}} {D : Type 1} [Category.{1} D]
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}

/-- The arrow to the terminal scheme test recovers the test's given structure morphism. -/
theorem chartLabelTerminalTest
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck))
    (w : (schemeStack W).toSchPseudofunctor.CoGrothendieck) :
    ((Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)).obj w =
      Over.mk w.fiber.down.as := by
  have h : w.fiber.down.as = (hz.from w).base ≫ 𝟙 W := (hz.from w).fiber.eq
  exact congrArg Over.mk ((Category.comp_id (hz.from w).base).symm.trans h.symm)

/-- Transport of an arrow in the total category transports the underlying arrow. -/
theorem chartLabelBaseChange {y z y' z' : P.CoGrothendieck}
    (hy : y = y') (hz : z = z') {f : y ⟶ z} {g : y' ⟶ z'} (hf : HEq f g) :
    HEq f.base g.base := by
  subst y z
  obtain rfl := eq_of_heq hf
  rfl

/-- An arrow identified with a fibre arrow has an equality arrow on the base. -/
theorem chartLabelOverIdentity {y z : P.CoGrothendieck} {B : D} {a b : P.obj ⟨op B⟩}
    (hy : y = ⟨B,a⟩) (hz : z = ⟨B,b⟩) (f : y ⟶ z) (g : a ⟶ b)
    (hf : HEq f ((ι P B).map g)) : ∃ h, f.base = eqToHom h := by
  subst y z
  obtain rfl := eq_of_heq hf
  exact ⟨rfl,rfl⟩

/-- A base comparison defined by transport and a natural isomorphism respects vertical tests. -/
theorem chartLabelVerticalBase {X : StackInGroupoids.{0}}
    (u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (B : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ D)
    (β : map u ⋙ E ≅ B)
    {A : Scheme.{0}} {x y : (schemeStack W).toSchPseudofunctor.obj ⟨op A⟩}
    (k : x ⟶ y) {d d' : D} (h : d = B.obj ⟨A,x⟩) (h' : d' = B.obj ⟨A,y⟩)
    (f : d ⟶ d') (hf : ∃ e, f = eqToHom e) :
    f ≫ (eqToIso h' ≪≫ β.symm.app ⟨A,y⟩).hom =
      (eqToIso h ≪≫ β.symm.app ⟨A,x⟩).hom ≫
        E.map ((ι X.toSchPseudofunctor A).map ((u.app ⟨op A⟩).toFunctor.map k)) := by
  obtain ⟨e, rfl⟩ := hf
  have hxy : x = y := ULift.ext (Discrete.ext (Discrete.eq_of_hom (X := x.down) (Y := y.down) k))
  subst y d' d
  have h1 : k = 𝟙 x := Discrete.hom_eq (X := x.down) (Y := x.down)
  erw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id, eqToHom_refl, Category.id_comp]

/-- With equality identifications of the marked objects, the marked triangle reduces to
cancelling the two components of the base isomorphism. -/
theorem chartLabelMarkTest {J : Type*} [Category* J] {Y : D}
    (d : J ⥤ Over W) (θ : Over W ⥤ Over Y) (E : J ⥤ D)
    (β : E ≅ d ⋙ θ ⋙ Over.forget Y) {v w : J} (hi : v = w) {t : Over W} (hl : t = d.obj w)
    (a : P.obj ⟨op (θ.obj t).left⟩) {z : P.CoGrothendieck}
    (hk : (⟨(θ.obj t).left, a⟩ : P.CoGrothendieck) = z) (hz : z.base = (θ.obj (d.obj v)).left) :
    (eqToIso hk).hom.base ≫ (eqToIso hz ≪≫ β.symm.app v).hom ≫
      β.hom.app v ≫ (d ⋙ θ ⋙ Over.forget Y).map (eqToIso hi).hom =
      (Over.forget Y).map (θ.map (eqToIso hl).hom) := by
  subst w t z
  let y : P.CoGrothendieck := ⟨(θ.obj (d.obj v)).left, a⟩
  have hb : (eqToIso (rfl : y = y)).hom.base = 𝟙 y.base := rfl
  erw [hb, Category.id_comp, Iso.trans_hom, Category.assoc]
  change eqToHom hz ≫ β.inv.app v ≫ β.hom.app v ≫ _ = _
  erw [β.inv_hom_id_app_assoc]
  simp

end HodgeAtoms.Stack
