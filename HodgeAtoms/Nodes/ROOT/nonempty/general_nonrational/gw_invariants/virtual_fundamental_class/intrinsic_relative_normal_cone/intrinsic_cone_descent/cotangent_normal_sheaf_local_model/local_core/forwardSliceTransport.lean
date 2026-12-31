module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransferComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardProjectionCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardRingValue.api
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

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSliceTransport {Base : Scheme.{0}} {X : StackInGroupoids.{0}}
    {C₀ D₀ : Type*} [Category* C₀] [Category* D₀] {J : GrothendieckTopology D₀}
    {O : Sheaf J CommRingCat.{1}} (Q : LocallyDiscrete D₀ᵒᵖ ⥤ᵖ Cat)
    (e : C₀ ⥤ D₀) (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C₀)
    (B : D₀ ⥤ Scheme.{0}) (C : X.toSchPseudofunctor.CoGrothendieck ⥤ D₀)
    (j : E ⋙ e ≅ C) (θ : (E ⋙ e) ⋙ B ≅ Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
  let P := e.op.toPseudofunctor.comp Q
  let Ψ := coGrothendieckPrecomp e Q
  ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type*} [Category* I] (m : N.toSchPseudofunctor.CoGrothendieck ⥤ I)
    (l : I ⥤ P.CoGrothendieck) (M : StructureSheafLinearPicardStack J O Q),
  let n := m ⋙ l
  ∀ R' : D₀ ⥤ Q.CoGrothendieck, IsPicardUnitSection M R' →
  ∀ {U : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack U) X)
    {Z : StackInGroupoids.{0}} {ρ : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (D : PointedContractingA1Action (schemeStack U) Z ρ p)
    (φ : StackInGroupoids.Hom Z (twoFibreProductStack π u))
    (σ : φ ≫ snd.{1,0} π u ≅ ρ),
    let q := φ ≫ fst.{1,0} π u
    ∀ (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
      (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
        O.obj.obj (op (e.obj (n.obj z).base))),
    let b := E ⋙ e
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let W := Z.toSchPseudofunctor.CoGrothendieck
    let L := map (fst.{1,0} π u)
    let R := map (snd.{1,0} π u)
    ∀ (V : W ⥤ Q.CoGrothendieck)
      (v : ∀ x : W, (V.obj x).base ⟶ C.obj w)
      (r₀ : ∀ x : W, B.obj (V.obj x).base ⟶ x.base)
      (hh : (m ⋙ l ⋙ Ψ) ⋙ Pseudofunctor.CoGrothendieck.forget Q = map π ⋙ b)
      (α : map φ ⋙ L ⋙ m ⋙ l ⋙ Ψ ≅ V),
      ∀ (value : ∀ A : Over (C.obj w), O.obj.obj (op A.left) → Γ(B.obj A.left, ⊤)),
      (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (A : Over (C.obj w))
        (a : A.left ⟶ e.obj (n.obj z).base) (g : B.obj A.left ⟶ z.base),
        B.map a ≫ B.map ((eqToIso hh).hom.app z) ≫ θ.hom.app ((map π).obj z) = g →
        ∀ t, value A (O.obj.map a.op (s z t)) = g.appTop t) →
      (∀ x, let y := (map φ).obj x
        (∀ f : R.obj y ⟶ idU, (α.hom.app x).base ≫ v x =
          (eqToIso hh).hom.app (L.obj y) ≫ b.map
            ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫
              (map u).map f) ≫ j.hom.app w) ∧
        B.map (α.inv.app x).base ≫ B.map ((eqToIso hh).hom.app (L.obj y)) ≫
          θ.hom.app ((map π).obj (L.obj y)) = r₀ x) →
      (∀ (β : ∀ x : W, (V.obj x).base ≅ b.obj ((map u).obj ((map ρ).obj x)))
        (r : ∀ x : W, Γ(x.base, ⊤) → O.obj.obj (op (V.obj x).base)),
        (∀ (x : W) (f : (map ρ).obj x ⟶ idU),
          (β x).hom ≫ b.map ((map u).map f) ≫ j.hom.app w = v x) →
        (∀ x : W, B.map (β x).hom ≫ θ.hom.app ((map u).obj ((map ρ).obj x)) = r₀ x) →
        (∀ (x : W) (t : Γ(x.base, ⊤)),
          value (Over.mk (v x)) (r x t) = (r₀ x).appTop t) →
        ChartForwardScalarSource (X := X) (W := Z) (Y := schemeStack U) (P := Q)
          D M b u R' V β r) →
      ChartForwardScalarSource (X := X) (W := Z) (Y := schemeStack U) (P := Q) D M (E ⋙ e) u R'
        ((map q ⋙ n) ⋙ coGrothendieckPrecomp e Q)
        (fun w => e.mapIso (chartForwardBaseIso (X := X) (Z := N) (Y := schemeStack U) (W := Z) (π := π) (ρ := ρ) q n E u (chartForwardScalarOver (X := X) (N := N) (Y := schemeStack U) (Z := Z) (π := π) (u := u) (q := ρ) φ σ) hn w))
        (fun w => s ((map q).obj w)) := by
  intro P Ψ N π I _ m l M n R' hR' U u Z ρ p D φ σ q hn s
    b idU w W L R V v r₀ hh α value hs hα H
  refine chartForwardTransferComp (X := X) (Y := schemeStack U) (W := Z)
    D M u b R' φ (fst.{1,0} π u) m l Ψ V α _ _ hR' ?_
  have hp := chartForwardProjectionOfCell (X := X) (Y := schemeStack U) (N := N)
    (Z := Z) (π := π) (ρ := ρ) (u := u) (Q := Q) φ σ e E B θ m l idU (j.hom.app w)
    hn V v r₀ hh α hα
  refine H _ _ ?_ ?_ ?_
  · exact fun x => (hp x).1
  · exact fun x => (hp x).2
  · intro x t
    let z := L.obj ((map φ).obj x)
    exact hs z (Over.mk (v x)) (α.inv.app x).base (r₀ x) (hα x).2 t

end CotangentLocal
end HodgeAtoms.Stack
