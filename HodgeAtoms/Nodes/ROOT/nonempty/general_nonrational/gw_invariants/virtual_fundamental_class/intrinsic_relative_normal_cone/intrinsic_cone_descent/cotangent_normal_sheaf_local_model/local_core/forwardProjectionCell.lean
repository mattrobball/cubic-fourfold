module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardProjection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

open Pseudofunctor.CoGrothendieck (forget)
variable {X Y N Z : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {ρ : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (φ : Z.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} π u)
    (σ : φ ≫ snd.{1,0} π u ≅ ρ)
    {C D : Type*} [Category* C] [Category* D]
    {Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (e : C ⥤ D) (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (B : D ⥤ Scheme.{0}) (θ : (E ⋙ e) ⋙ B ≅ forget X.toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardProjectionOfCell {I : Type*} [Category* I]
    (m : N.toSchPseudofunctor.CoGrothendieck ⥤ I)
    (l : I ⥤ (e.op.toPseudofunctor.comp Q).CoGrothendieck)
    (t : Y.toSchPseudofunctor.CoGrothendieck) {T : D}
    (j : (E ⋙ e).obj ((map u).obj t) ⟶ T) :
    let b := E ⋙ e
    let L := map (fst.{1,0} π u)
    let R := map (snd.{1,0} π u)
    let Ψ := coGrothendieckPrecomp e Q
    let n := m ⋙ l
    let q := φ ≫ fst.{1,0} π u
    let o := chartForwardScalarOver (X := X) (N := N) (Y := Y) (Z := Z)
      (π := π) (u := u) (q := ρ) φ σ
    ∀ (hn : n ⋙ forget _ = map π ⋙ E)
      (V : Z.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
      (v : ∀ x, (V.obj x).base ⟶ T)
      (r : ∀ x, B.obj (V.obj x).base ⟶ x.base)
      (hh : (m ⋙ l ⋙ Ψ) ⋙ forget Q = map π ⋙ b)
      (α : map φ ⋙ L ⋙ m ⋙ l ⋙ Ψ ≅ V),
      (∀ x, let y := (map φ).obj x
        (∀ f : R.obj y ⟶ t, (α.hom.app x).base ≫ v x =
          (eqToIso hh).hom.app (L.obj y) ≫ b.map
            ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫
              (map u).map f) ≫ j) ∧
        B.map (α.inv.app x).base ≫ B.map ((eqToIso hh).hom.app (L.obj y)) ≫
          θ.hom.app ((map π).obj (L.obj y)) = r x) →
      ∀ x, let β := (forget Q).mapIso (α.app x).symm ≪≫ e.mapIso (chartForwardBaseIso
        (X := X) (Z := N) (Y := Y) (W := Z) (π := π) (ρ := ρ) q n E u o hn x)
      (∀ f : (map ρ).obj x ⟶ t, β.hom ≫ b.map ((map u).map f) ≫ j = v x) ∧
      B.map β.hom ≫ θ.hom.app ((map u).obj ((map ρ).obj x)) = r x := by
  intro b L R Ψ n q o hn V v r hh α hα x
  have hh' : (n ⋙ forget _) ⋙ e = map π ⋙ b := by rw [hn]; rfl
  have hE (z : N.toSchPseudofunctor.CoGrothendieck) :
      (eqToIso hh').hom.app z = (eqToIso hh).hom.app z := by
    simp only [eqToIso.hom, eqToHom_app]
  refine chartForwardSliceProjection (X := X) (Y := Y) (N := N) (Z := Z)
    (π := π) (ρ := ρ) (u := u) φ σ n E hn e B θ x t j (v x) (r x)
    ((forget Q).mapIso (α.app x)) hh' ?_ ?_
  · intro f
    rw [hE]
    exact (hα x).1 f
  · rw [hE]
    exact (hα x).2

end CotangentLocal
end HodgeAtoms.Stack
