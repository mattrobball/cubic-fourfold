module
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.atlas_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_at_point
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked.fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cell_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget
  stackActionQuotientAtlasMap sliceExtensionTotalComparison
/-- A projection to the classifying stack takes a fibre automorphism corresponding to an inverse translation to positive translation after inversion. -/
theorem fixedLabelProjection {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (hc : ∀ (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)), g * h = h * g)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation G F A
    let q : sliceExtension P.1 ⟶ sliceExtension H := (stackActionQuotientForget G F A).left
    let J := map q ⋙ sliceExtensionTotalComparison H
    ∀ (V : Scheme.{0}) (a : (totalProj P.1).Fiber V) (B : Over S)
      (l : (trivialTorsorFunctor G).obj B ≅ J.obj ⟨V,a⟩)
      (_ : ∃ h, l.hom.base.left = eqToHom h)
      (y : P.1.CoGrothendieck)
      (j : a.val ≅ y) (_ : ∃ h, j.hom.base = eqToHom h)
      (U : Over S) (hy : (P.2.val.functor.obj y).base.base = U)
      (g : U ⟶ G.X) (τ : y ⟶ y),
      let R := (P.2.val.functor.obj y).base
      ∀ (s : R.base ⟶ R.fiber.E) (hs : s ≫ R.fiber.π = 𝟙 _),
      (P.2.val.functor.map τ).base = verticalBaseAt G R.fiber
        (pointedTorsorTranslation G R.fiber s hs (eqToHom hy ≫ g⁻¹)) →
      ∀ (u : a ≅ a), u.hom.val ≫ j.hom = j.hom ≫ τ →
      ∃ p : B = U, l.hom ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension P.1) V).map u.inv) ≫ l.inv =
        trivialTorsorRightTranslation G (eqToHom p ≫ g) := by
  intro H P q J V a B l hl y j hj U hy g τ R s hs hτ u hu
  let W := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  have eqs := stackActionQuotientForgetTorsorMarking G F A
  let eQ := eqs.choose
  have hd := eqToHom_map_of_iso (eqToIso P.2.property)
      (fun o => ⟨_, eqToHom_app P.2.property o⟩) j.hom hj
  have h₀ : (W.map j.hom).base = eqToHom hd.choose := hd.choose_spec
  have hh : ∃ h, (W.map j.hom).base.left = eqToHom h :=
    ⟨_, (congrArg (fun a => a.left) h₀).trans (over_eqToHom_left_congr _)⟩
  have H₀ := @fixedLabelFibre S G _ _ _ hc P.1 W J eQ V a y
  have H₁ := H₀ j (B := B) l
  have heQ₁ : ∃ h, (eQ.hom.app ⟨V,a⟩).base.left = eqToHom h := by
    exact map_eqToHom_of_isHomLift _ (Over.forget S) _ (eqs.choose_spec ⟨V,a⟩)
  have H₂ := H₁ hl heQ₁ hh
  have H₃ := H₂ s hs U hy g τ hτ
  exact H₃ u hu
end HodgeAtoms.Stack
