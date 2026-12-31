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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSliceTransport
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
theorem chartForwardComparisonTransfer {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    (Q : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1,2}) :
  let X := (StackOver.ofSlice F hF hStk).X
  let O := site.structureSheafAsSmall.{0,1,1}
  let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  let e := cotangentBigFlatSiteEquivalence F
  let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
  let P := e.functor.op.toPseudofunctor.comp Q
  let Ψ := coGrothendieckPrecomp e.functor Q
  ∀ (N : StackInGroupoids.{0}) (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {I : Type*} [Category* I] (m : N.toSchPseudofunctor.CoGrothendieck ⥤ I)
    (l : I ⥤ P.CoGrothendieck) (M : StructureSheafLinearPicardStack J O Q),
  let n := m ⋙ l
  ∀ R' : AsSmall.{1} F.CoGrothendieck ⥤ Q.CoGrothendieck, IsPicardUnitSection M R' →
  ∀ {U : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack U) X)
    {Z : StackInGroupoids.{0}} {ρ : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (D : PointedContractingA1Action (schemeStack U) Z ρ p)
    (φ : StackInGroupoids.Hom Z (twoFibreProductStack π u))
    (σ : φ ≫ snd.{1,0} π u ≅ ρ),
    let q := φ ≫ fst.{1,0} π u
    ∀ (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
      (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
        (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj.obj
          (op (n.obj z).base.base)),
      (∀ z r, HEq (s z r).down r) →
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let b := E ⋙ e.functor
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
    let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
    let idU : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let w := (map u).obj idU
    let W := Z.toSchPseudofunctor.CoGrothendieck
    let real := flatSlice_vectorModuleRealization F site (C.obj w)
    let L := map (fst.{1,0} π u)
    let R := map (snd.{1,0} π u)
    ∀ (V : W ⥤ Q.CoGrothendieck)
      (v : ∀ x : W, (V.obj x).base ⟶ C.obj w)
      (r₀ : ∀ x : W, B.obj (V.obj x).base ⟶ x.base)
      (hh : (m ⋙ l ⋙ Ψ) ⋙ Pseudofunctor.CoGrothendieck.forget Q = map π ⋙ b)
      (α : map φ ⋙ L ⋙ m ⋙ l ⋙ Ψ ≅ V),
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
          (real.choose.hom.app (op (Over.mk (v x))) (r x t)).down = (r₀ x).appTop t) →
        ChartForwardScalarSource (X := X) (W := Z) (Y := schemeStack U) (P := Q)
          D M b u R' V β r) →
      ChartForwardScalarSource (X := X) (W := Z) (Y := schemeStack U) (P := Q) D M (E ⋙ e.functor) u R'
        ((map q ⋙ n) ⋙ coGrothendieckPrecomp e.functor Q)
        (fun w => e.functor.mapIso (chartForwardBaseIso (X := X) (Z := N) (Y := schemeStack U) (W := Z) (π := π) (ρ := ρ) q n E u (chartForwardScalarOver (X := X) (N := N) (Y := schemeStack U) (Z := Z) (π := π) (u := u) (q := ρ) φ σ) hn w))
        (fun w t => (cotangentBigFlatSiteEquivalence_ringIso F site).hom.app
          (op ((map q ⋙ n).obj w).base) (s ((map q).obj w) t)) := by
  refine fun N π {I} inst m l M R' hR' {U} u {Z ρ p} D φ σ hn s hs V v r₀ hh α hα H => ?_
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  refine chartForwardSliceTransport (X := (StackOver.ofSlice F hF hStk).X)
    (O := site.structureSheafAsSmall.{0,1,1}) Q
    (cotangentBigFlatSiteEquivalence F).functor
    (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ (cotangentBigFlatSiteEquivalence F).inverse)
    ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F)
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})
    (Functor.isoWhiskerLeft (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})
      (cotangentBigFlatSiteEquivalence F).counitIso)
    (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1})
        (cotangentBigFlatSiteEquivalence F).counitIso)
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F)
      ≪≫ sliceExtensionTotalComparisonProjection F)
    N π m l M R' hR' u (Z := Z) (ρ := ρ) (p := p) D φ σ hn
    (fun z t => (cotangentBigFlatSiteEquivalence_ringIso F site).hom.app (op ((m ⋙ l).obj z).base)
      (s z t)) V v r₀ hh α
    (fun A t => ((flatSlice_vectorModuleRealization F site
      ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj
        ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)))).choose.hom.app
        (op A) t).down) ?_ ?_ ?_
  · intro z A a g hv t
    rw [eqToIso.hom, eqToHom_app] at hv
    exact chartForwardScalarValue F site
      ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj
        ((map u).obj (⟨U, ⟨⟨𝟙 U⟩⟩⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)))
      A ((m ⋙ l).obj z).base a
      ((map π).obj z) _ g hv (s z t) t (hs z t)
  · intro x
    refine ⟨fun f => ?_, ?_⟩
    · convert (hα x).1 f using 2
    · convert (hα x).2 using 2
  · intro β r h₁ h₂ h₃
    refine H β r ?_ ?_ (fun x t => h₃ x t)
    · exact h₁
    · exact h₂

end CotangentLocal
end HodgeAtoms.Stack
