module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.witness_ratio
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

/-- Translate a quotient-valued map by the ratio of marked torsor maps. -/
theorem mixedWitnessTranslation {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (R : K.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ σ : R ⟶ (Functor.const _).obj t)
    (hb : ∀ x, (ρ.app x).base = (σ.app x).base)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget K)
    (F : K ⟶ sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (hF : ∀ x : K.CoGrothendieck,
      χ.hom.app x ≫ SliceExtension.g ((F.app ⟨op x.base⟩).toFunctor.obj x.fiber) =
        (R.obj x).base.hom) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    letI := t.fiber.act
    ∃ e : F ≅ F, ∀ x : K.CoGrothendieck,
      let a : (totalProj H).Fiber x.base := (F.app ⟨op x.base⟩).toFunctor.obj x.fiber
      ∃ (u : a.1.base ⟶ G.X) (g : (R.obj x).base ⟶ G.X),
        (((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber).1 =
          (Pseudofunctor.CoGrothendieck.ι H a.1.base).map (torsorTranslationIso G a.1.fiber u).hom) ∧
        χ.inv.app x ≫ g.left = eqToHom a.2.symm ≫ u.left ∧
        ((R.obj x).fiber.π ≫ g) • (show (R.obj x).fiber.E ⟶ t.fiber.E from E.map (ρ.app x)) =
          E.map (σ.app x) := by
  intro H E
  obtain ⟨h, g, hh, hp, hr⟩ := mixedWitnessRatio G R t ρ σ hb χ
  have ho (V : Scheme.{u}) (y : K.obj ⟨op V⟩) :
      h V y ≫ G.X.hom = SliceExtension.g ((F.app ⟨op V⟩).toFunctor.obj y) := by
    let x : K.CoGrothendieck := ⟨V, y⟩
    apply (cancel_epi (χ.hom.app x)).mp
    rw [← Category.assoc, (hr x).1, Over.w, hF x]
  refine ⟨sliceQuotientTranslationIso G F h hh hp ho, fun x => ?_⟩
  let a : (totalProj H).Fiber x.base := (F.app ⟨op x.base⟩).toFunctor.obj x.fiber
  let u : a.1.base ⟶ G.X := Over.homMk (eqToHom a.2 ≫ h x.base x.fiber) (by
    change (eqToHom a.2 ≫ h x.base x.fiber) ≫ G.X.hom = a.1.base.hom
    rw [Category.assoc, ho, eqToHom_comp_sliceExtension_g a])
  refine ⟨u, g x, sliceQuotientTranslationIso_app_hom G F h hh hp ho x.base x.fiber,
    ?_, (hr x).2⟩
  change χ.inv.app x ≫ (g x).left = eqToHom a.2.symm ≫ eqToHom a.2 ≫ h x.base x.fiber
  rw [← (hr x).1, ← Category.assoc, Iso.inv_hom_id_app, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.id_comp]

end HodgeAtoms.Stack
