module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_section_iso
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_natural
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_cover_product
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
/-- The marked pointwise comparison with the given stable-map family
on the principal cover promotes to a marked natural isomorphism. -/
theorem principalSectionTotalIso
    (Y : SmoothProjectiveComplexVariety) (H₀ : Grp (Over S)) [ModObj H₀.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver H₀) {r₀ : ℕ} (ρ₀ : GT(r₀) ⟶ H₀)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r₀ v d) :
    let M := stableMapEquivariantChowStack Y H₀ hT n β ρ₀
    let q := stackActionQuotientForget GT(r₀) M.stack M.action
    let D := (a.principalCover q).X.toSchPseudofunctor
    let F := M.stack.val
    ∀ (W : D.CoGrothendieck ⥤ F.CoGrothendieck)
      (p : W ⋙ totalProj F ≅ Pseudofunctor.CoGrothendieck.forget D)
      (g : D ⟶ sliceExtension F),
      let R := map g ⋙ sliceExtensionTotalComparison F
      ∀ (h : ∀ x, (R.obj x).base.left = x.base),
      (∀ x, ∃ e : W.obj x ≅ R.obj x,
        e.hom.base.left = p.hom.app x ≫ eqToHom (h x).symm) →
      ∃ e : W ≅ R, ∀ x, (e.hom.app x).base.left = p.hom.app x ≫ eqToHom (h x).symm := by
  intro M q D F W p g R h hp
  have hG := fun U : Scheme.{0}ᵒᵖ => sliceExtension_isGroupoid M.stack.property.1 U.unop
  have hn := sectionTotalMarkedIso (F := D) (G := F) hG W p g
  have hn' : ∀ f : D ⟶ sliceExtension F,
      (∀ x, ∃ e : (map f ⋙ sliceExtensionTotalComparison F).obj x ≅ R.obj x,
        (totalProj F).map e.hom ≫ eqToHom (h x) =
          eqToHom ((map f).obj x).fiber.property) → Nonempty (f ≅ g) := by
    intro f hf
    obtain ⟨b,i,hsq⟩ := principalCover_stableMap_product_square_of_action Y H₀ n β hT ρ₀ a
    refine mixedPrincipalNatural Y n β a.pair.torsorObject.E b _ i hsq f g
      (fun x => ((map f).obj x).fiber.property) h ?_
    intro x
    obtain ⟨e,he⟩ := hf x
    refine ⟨e,?_⟩
    change (totalProj F).map e.hom = _
    rw [← cancel_mono (eqToHom (h x)), he, eqToHom_trans]
  obtain ⟨e,he⟩ := hn hn' (by
    intro x
    obtain ⟨e,he⟩ := hp x
    refine ⟨e,?_⟩
    change e.hom.base.left ≫ eqToHom (h x) = _
    rw [he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  refine ⟨e,fun x => ?_⟩
  have hx : (e.hom.app x).base.left ≫ eqToHom (h x) = p.hom.app x := he x
  rw [← hx, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end HodgeAtoms
