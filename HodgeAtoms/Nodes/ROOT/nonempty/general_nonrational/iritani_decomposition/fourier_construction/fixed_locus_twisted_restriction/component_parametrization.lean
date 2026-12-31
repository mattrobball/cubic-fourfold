module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_preimage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.image_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_image

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A component of a fixed stack whose first evaluation is a closed immersion with the points of a
subscheme `F` as image is parametrized by `F`; the two evaluations of the parametrization are the two
given maps from `F`. -/
theorem bigJFixed_component_parametrization {S : Scheme.{0}} {F Y : Over S} {Z R M : StackOver S}
    (i₀ i₁ : F ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i₀.left]
    (comp : StackOver.Hom Z R) (orig : StackOver.Hom R M) (inc : StackOver.Hom Z M)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.X.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor)) inc.left (comp.left.vcomp orig.left))
    (ev₀ ev₁ : StackOver.Hom M ⟨schemeStack Y.left, schemeStackMap Y.hom⟩)
    (hcl : HodgeAtoms.Stack.IsClosedImmersion (comp.left.vcomp (orig.left.vcomp ev₀.left)))
    (him : ∀ (U : Scheme.{0}) (h : U ⟶ Y.left),
      (∃ v, (((comp.left.vcomp (orig.left.vcomp ev₀.left)).app ⟨op U⟩).toFunctor.obj v).down.as = h) ↔
        ∃ l : U ⟶ F.left, l ≫ i₀.left = h)
    (hpt : ∀ (U : Scheme.{0}) (v), ∃ l : U ⟶ F.left,
      (((comp.left.vcomp (orig.left.vcomp ev₀.left)).app ⟨op U⟩).toFunctor.obj v).down.as =
        l ≫ i₀.left ∧
      (((comp.left.vcomp (orig.left.vcomp ev₁.left)).app ⟨op U⟩).toFunctor.obj v).down.as =
        l ≫ i₁.left) :
    ∃ w : StackOver.Hom ⟨schemeStack F.left, schemeStackMap F.hom⟩ Z,
      w.left.IsFiberwiseEquiv ∧
      (∀ (U : Scheme.{0}) (l : U ⟶ F.left),
        (((w.left.vcomp (comp.left.vcomp (orig.left.vcomp ev₀.left))).app ⟨op U⟩).toFunctor.obj
          ⟨⟨l⟩⟩).down.as = l ≫ i₀.left) ∧
      w.left.vcomp (inc.left.vcomp ev₀.left) = schemeStackMap i₀.left ∧
      w.left.vcomp (inc.left.vcomp ev₁.left) = schemeStackMap i₁.left := by
  let D : StackOver S := ⟨schemeStack Y.left, schemeStackMap Y.hom⟩
  let fg : StackOver.Hom Z D := @CategoryStruct.comp (Over (schemeStack S)) _
    Z.toOver R.toOver D.toOver comp
    (@CategoryStruct.comp (Over (schemeStack S)) _ R.toOver M.toOver D.toOver orig ev₀)
  obtain ⟨w, hw, hwi⟩ := bigJFixed_image_equiv (G := Z) i₀ fg hcl him
  have hwi₁ : ∀ (U : Scheme.{0}) (l : U ⟶ F.left),
      (((w.left.vcomp (comp.left.vcomp (orig.left.vcomp ev₁.left))).app ⟨op U⟩).toFunctor.obj
        ⟨⟨l⟩⟩).down.as = l ≫ i₁.left := by
    intro U l
    obtain ⟨l', h0', h1'⟩ := hpt U ((w.left.app ⟨op U⟩).toFunctor.obj ⟨⟨l⟩⟩)
    have hl : l' = l := by
      rw [← cancel_mono i₀.left]
      exact h0'.symm.trans (hwi U l)
    exact h1'.trans (by rw [hl])
  exact ⟨w, hw, hwi,
    bigJFixed_point_image i₀.left w.left inc.left (comp.left.vcomp orig.left) e ev₀.left
      (comp.left.vcomp (orig.left.vcomp ev₀.left)) (fun _ _ => rfl) hwi,
    bigJFixed_point_image i₁.left w.left inc.left (comp.left.vcomp orig.left) e ev₁.left
      (comp.left.vcomp (orig.left.vcomp ev₁.left)) (fun _ _ => rfl) hwi₁⟩

end HodgeAtoms
