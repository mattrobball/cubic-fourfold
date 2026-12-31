module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)
local notation "atP(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.app f T).toFunctor.obj m
local notation "ev(" f "," T "," m ")" => (Pseudofunctor.StrongTrans.Hom.as f |>.app T).toNatTrans.app m
local notation "ov(" W ")" => (whiskerRightIso (B := SchPseudofunctor.{0})
  (eqToIso (HodgeAtoms.schemeStackMap_def (RelativeConeEmbeddingChart.i W)))
  (RelativeConeEmbeddingChart.toTarget W) ≪≫ (RelativeConeEmbeddingChart.overTarget W))
variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- The unitors in a square over identity maps contribute only identities
to the comparison on each fibre. -/
theorem coneSpecialization_chartUnits {U V P Q X S : SchPseudofunctor.{0}}
    (p : X ⟶ S) (i : U ⟶ P) (j : V ⟶ Q) (h : V ⟶ U) (r : Q ⟶ P)
    (x : U ⟶ X) (y : V ⟶ X) (f : P ⟶ S) (g : Q ⟶ S)
    (w : i ≫ f ≅ x ≫ p) (z : j ≫ g ≅ y ≫ p)
    (a : y ≅ h ≫ x) (b : g ≅ r ≫ f) (d : j ≫ r ≅ h ≫ i)
    (he : ∀ T (m : V.obj T),
      ev(z.hom,T,m) = ev(b.hom,T,atP(j,T,m)) ≫
        (f.app T).toFunctor.map (ev(d.hom,T,m)) ≫ ev(w.hom,T,atP(h,T,m)) ≫
          (p.app T).toFunctor.map (ev(a.inv,T,m))) :
    whiskerRightIso z (𝟙 S) ≪≫ α_ y p (𝟙 S) ≪≫
        whiskerLeftIso y (λ_ p ≪≫ (ρ_ p).symm).symm ≪≫ (α_ y (𝟙 X) p).symm =
    α_ j g (𝟙 S) ≪≫ whiskerLeftIso j (ρ_ g ≪≫ b) ≪≫ (α_ j r f).symm ≪≫
      whiskerRightIso d f ≪≫ α_ h i f ≪≫ whiskerLeftIso h w ≪≫
        (α_ h x p).symm ≪≫ whiskerRightIso (ρ_ y ≪≫ a).symm p := by
  apply Iso.ext
  ext T m
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_inv_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app,
    Cat.rightUnitor_inv_app, Cat.leftUnitor_inv_app, Cat.rightUnitor_hom_app]
  dsimp
  simp only [Category.assoc]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact he T m

set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise criterion for an embedding chart morphism over the identity square. -/
theorem coneSpecialization_chartPasting (W W' : RelativeConeEmbeddingChart p)
    (h : W'.U ⟶ W.U) (r : W'.P ⟶ W.P) (comm : W'.i ≫ r = h ≫ W.i)
    (a : (show (schemeStack W'.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from W'.toSource) ≅ sm(h) ≫ W.toSource) (b : (show (schemeStack W'.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from W'.toTarget) ≅ sm(r) ≫ W.toTarget)
    (he : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (m : (schemeStack W'.U).toSchPseudofunctor.obj T)
      (gap : atP(sm(r),T,atP(sm(W'.i),T,m)) ⟶ atP(sm(W.i),T,atP(sm(h),T,m))),
      ev(ov(W').hom,T,m) = ev(b.hom,T,atP(sm(W'.i),T,m)) ≫
        (W.toTarget.app T).toFunctor.map gap ≫ ev(ov(W).hom,T,atP(sm(h),T,m)) ≫
          (p.app T).toFunctor.map (ev(a.inv,T,m))) :
    chartPastingIsoA (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (λ_ p ≪≫ (ρ_ p).symm) W W' =
    chartPastingIsoComm (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      W W' h r comm (ρ_ (show (schemeStack W'.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from W'.toSource) ≪≫ a) (ρ_ (show (schemeStack W'.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from W'.toTarget) ≪≫ b) := by
  rw [chartPastingIsoA_def, chartPastingIsoComm_def]
  exact coneSpecialization_chartUnits p sm(W.i) sm(W'.i) sm(h) sm(r)
    W.toSource W'.toSource W.toTarget W'.toTarget ov(W) ov(W') a b
    (eqToIso (schemeStackMap_comp_eq W'.i r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap comm) ≪≫ eqToIso (schemeStackMap_comp_eq h W.i))
    (fun T m => he T m _)
end HodgeAtoms.Stack
