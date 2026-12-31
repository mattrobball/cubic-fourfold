module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  {B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false

/-- Factoring the structure map as restriction of scalars followed by direct
image with the identity structure map acts identically on underlying sections. -/
theorem moduleDirectImageFactor (g : RingedToposMorphism B R) :
    let P := (ringedInverseImage g.geometric).obj B
    let a : RingedToposMorphism B P := ⟨g.geometric, 𝟙 _⟩
    let b := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map g.structureMap
    let F := SheafOfModules.restrictScalars.{w} b ⋙ moduleDirectImage a
    ∃ e : F ⟶ moduleDirectImage g, ∀ M V x, (e.app M).val.app V x = x := by
  intro P a b F
  let A := SheafOfModules.restrictScalars.{w} b
  let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  have hs (M : SheafOfModules.{w} (ringCatSheaf R)) (V : Cᵒᵖ)
      (r : (ringCatSheaf B).obj.obj V) (x : (F.obj M).val.obj V) :
      (show ((moduleDirectImage g).obj M).val.obj V from r • x) =
        r • (show ((moduleDirectImage g).obj M).val.obj V from x) := by
    apply evaluateDirectImageSection_ext g.geometric (F := U.obj M) (V := V.unop)
    intro W p
    have h₁ := (evaluateDirectImageSection_linear a (A.obj M) p).2 r x
    have h₂ := (evaluateDirectImageSection_linear g M p).2 r x
    have h := cotangentPulledBackRingSections_comp g.geometric (𝟙 P) g.structureMap V.unop W p r
    rw [Category.id_comp] at h
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [h]
    rfl
  let e : F ⟶ moduleDirectImage g := {
    app M := { val := {
      app V := ModuleCat.ofHom (X := (F.obj M).val.obj V)
        (Y := ((moduleDirectImage g).obj M).val.obj V) {
          toFun := fun x => x
          map_add' := by intros; rfl
          map_smul' := hs M V }
      naturality := by intros; ext; rfl } }
    naturality := by intros; ext; rfl }
  exact ⟨e, fun _ _ _ => rfl⟩

end HodgeAtoms.Stack
