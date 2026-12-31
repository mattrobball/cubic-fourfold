module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The test-scheme lift data determine the translation and its vertical component. -/
theorem mixedWitnessMarkedTranslation {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (R : K.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ σ : R ⟶ (Functor.const _).obj t)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget K)
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (b : ∀ x : K.CoGrothendieck, x.base ⟶ t.base.left)
    (hF : ∀ x : K.CoGrothendieck,
      SliceExtension.g ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber) = b x ≫ t.base.hom) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (∀ x, (totalProj H).IsHomLift (b x) (ρ.app x)) →
    (∀ x, (totalProj H).IsHomLift (b x) (σ.app x)) →
    (∀ x, ∃ h : (R.obj x).base.left = x.base, χ.hom.app x = eqToHom h) →
    letI := t.fiber.act
    ∃ e : F ≅ F, ∀ x : K.CoGrothendieck,
      let a : (totalProj H).Fiber x.base := (F.app ⟨op x.base⟩).toFunctor.obj x.fiber
      ∃ (u : a.1.base ⟶ G.X) (g : (R.obj x).base ⟶ G.X)
        (h : (R.obj x).base.left = x.base),
        (sliceExtensionTotalComparison H).map
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) x.base).map
            ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) =
          (Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u).hom ∧
        eqToHom h.symm ≫ g.left = eqToHom a.2.symm ≫ u.left ∧
        ((R.obj x).fiber.π ≫ g) •
          (show (R.obj x).fiber.E ⟶ t.fiber.E from ((torsorTotalSpace G).map (ρ.app x)).hom) =
          ((torsorTotalSpace G).map (σ.app x)).hom := by
  intro H hρ hσ hχ
  have base (r : R ⟶ (Functor.const _).obj t)
      (hr : ∀ x, (totalProj H).IsHomLift (b x) (r.app x)) (x : K.CoGrothendieck) :
      (r.app x).base.left = χ.hom.app x ≫ b x := by
    obtain ⟨h, hh⟩ := hχ x
    have := hr x
    change (totalProj H).map (r.app x) = _
    rw [IsHomLift.fac' (totalProj H) (b x) (r.app x), hh]
    change eqToHom h ≫ b x ≫ eqToHom (rfl : t.base.left = t.base.left) = _
    rw [eqToHom_refl, Category.comp_id]
  have hb (x) : (ρ.app x).base = (σ.app x).base :=
    Over.OverMorphism.ext ((base ρ hρ x).trans (base σ hσ x).symm)
  have ho (x : K.CoGrothendieck) :
      χ.hom.app x ≫ SliceExtension.g ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber) =
        (R.obj x).base.hom := by
    rw [hF, ← Category.assoc, ← base ρ hρ x]
    exact Over.w (ρ.app x).base
  obtain ⟨e, he⟩ := mixedWitnessTranslation G R t ρ σ hb χ F ho
  refine ⟨e, fun x => ?_⟩
  obtain ⟨u, g, hv, hu, hg⟩ := he x
  obtain ⟨h, hh⟩ := hχ x
  have hi : χ.inv.app x = eqToHom h.symm := by
    apply (cancel_epi (χ.hom.app x)).mp
    rw [Iso.hom_inv_id_app, hh, eqToHom_trans, eqToHom_refl]
  refine ⟨u, g, h, ?_, hi ▸ hu, hg⟩
  exact (sliceExtensionTotalComparison_map_vertical H
    ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).trans hv

end HodgeAtoms.Stack
