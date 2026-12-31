module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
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
    {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (hn : n ⋙ forget P = map π ⋙ E)

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarBase (x : Z.toSchPseudofunctor.CoGrothendieck) :
    let y := (map φ).obj x
    let q := φ ≫ fst.{1,0} π u
    let o := chartForwardScalarOver (X := X) (N := N) (Y := Y) (Z := Z)
      (π := π) (u := u) (q := ρ) φ σ
    (chartForwardBaseIso (X := X) (Z := N) (Y := Y) (W := Z) (π := π) (ρ := ρ) q n E u o hn x).hom =
      (eqToIso hn).hom.app ((map q).obj x) ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map y.fiber.iso.hom ≫
          (map u).map ((Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor x.base).map
            ((σ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber))) := by
  intro y q o
  rw [chartForwardBaseIso_hom, coGrothendieck_map_ι_map, ← CategoryTheory.Functor.map_comp]
  change _ ≫ E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map
    (𝟙 _ ≫ y.fiber.iso.hom ≫ 𝟙 _ ≫ (u.app ⟨op x.base⟩).toFunctor.map
      ((σ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber))) = _
  rw [Category.id_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSliceProjection (e : C ⥤ D) (B : D ⥤ Scheme.{0})
    (θ : (E ⋙ e) ⋙ B ≅ forget X.toSchPseudofunctor)
    (x : Z.toSchPseudofunctor.CoGrothendieck)
    (t : Y.toSchPseudofunctor.CoGrothendieck) {A T : D}
    (j : (E ⋙ e).obj ((map u).obj t) ⟶ T) (p : A ⟶ T)
    (r : B.obj A ⟶ x.base) :
    let y := (map φ).obj x
    let q := φ ≫ fst.{1,0} π u
    let z := (map q).obj x
    let o := chartForwardScalarOver (X := X) (N := N) (Y := Y) (Z := Z)
      (π := π) (u := u) (q := ρ) φ σ
    let b := E ⋙ e
    ∀ (i : e.obj (n.obj z).base ≅ A)
      (hh : (n ⋙ forget P) ⋙ e = map π ⋙ b),
      (∀ f : (map (snd.{1,0} π u)).obj y ⟶ t,
        i.hom ≫ p = (eqToIso hh).hom.app z ≫ b.map
          ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫
            (map u).map f) ≫ j) →
      B.map i.inv ≫ B.map ((eqToIso hh).hom.app z) ≫ θ.hom.app ((map π).obj z) = r →
      let β := i.symm ≪≫ e.mapIso (chartForwardBaseIso (X := X) (Z := N)
        (Y := Y) (W := Z) (π := π) (ρ := ρ) q n E u o hn x)
      (∀ f : (map ρ).obj x ⟶ t, β.hom ≫ b.map ((map u).map f) ≫ j = p) ∧
      B.map β.hom ≫ θ.hom.app ((map u).obj ((map ρ).obj x)) = r := by
  intro y q z o b i hh hi hr β
  have he : e.map ((eqToIso hn).hom.app z) = (eqToIso hh).hom.app z := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map]
  let k := (Pseudofunctor.CoGrothendieck.ι Y.toSchPseudofunctor x.base).map
    ((σ.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
  let g := (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map y.fiber.iso.hom ≫
    (map u).map k
  have hb : β.hom = i.inv ≫ (eqToIso hh).hom.app z ≫ b.map g := by
    dsimp only [β, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [chartForwardScalarBase, e.map_comp, he]
    rfl
  constructor
  · intro f
    rw [hb, ← i.inv_hom_id_assoc p, hi (k ≫ f)]
    simp only [g, Functor.map_comp, Category.assoc]
    rfl
  · rw [hb, B.map_comp, B.map_comp, Category.assoc, Category.assoc, ← hr]
    have hθ := θ.hom.naturality g
    change B.map (b.map g) ≫ _ = _ ≫ 𝟙 _ at hθ
    erw [hθ, Category.comp_id]
    rfl

end CotangentLocal
end HodgeAtoms.Stack
