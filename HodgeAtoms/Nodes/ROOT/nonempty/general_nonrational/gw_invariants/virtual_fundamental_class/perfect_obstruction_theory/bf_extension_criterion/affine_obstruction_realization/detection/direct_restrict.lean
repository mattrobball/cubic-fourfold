module

import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality

public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
private theorem affineObstruction_direct_smul
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (g : RingedToposMorphism B T) :
    let P := (ringedInverseImage g.geometric).obj B
    let f : RingedToposMorphism B P := ⟨g.geometric, 𝟙 P⟩
    let L := squareRestrict.{w,w,w} K g.structureMap
    let R := moduleDirectImage g
    let S := L ⋙ moduleDirectImage f
    ∀ (M : SheafOfModules.{w} (ringCatSheaf T)) (V : Cᵒᵖ)
      (r : (ringCatSheaf B).obj.obj V) (x : (R.obj M).val.obj V),
      r • x = (r • (show (S.obj M).val.obj V from x) : (S.obj M).val.obj V) := by
    intro P f L R S M V r x
    obtain ⟨V⟩ := V
    let H := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    apply evaluateDirectImageSection_ext g.geometric (F := H.obj M) (V := V)
    intro U p
    refine ((evaluateDirectImageSection_linear g M p).2 r x).trans ?_
    refine Eq.trans ?_ ((evaluateDirectImageSection_linear f (L.obj M) p).2 r x).symm
    have h := cotangentPulledBackRingSections_square g.geometric (𝟙 B) g.structureMap
      (𝟙 P) g.structureMap (by rw [CategoryTheory.Functor.map_id]) p
    have hr : cotangentPulledBackRingSections g.geometric g.structureMap p r =
        g.structureMap.hom.app (op U) (cotangentPulledBackRingSections g.geometric (𝟙 P) p r) :=
      (RingHom.congr_fun h r).symm
    change (show (ringCatSheaf T).obj.obj (op U) from
        cotangentPulledBackRingSections g.geometric g.structureMap p r) •
        (show M.val.obj (op U) from evaluateDirectImageSection g.geometric (F := H.obj M) p x) = _
    rw [hr]
    exact (ModuleCat.restrictScalars.smul_def
      (RingCat.Hom.hom ((squareTargetRing.{w,w,w} K g.structureMap).hom.app (op U)))
      (cotangentPulledBackRingSections g.geometric (𝟙 P) p r)
      (evaluateDirectImageSection g.geometric (F := H.obj M) p x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Factoring the structure map out of direct image leaves sections unchanged. -/
theorem affineObstruction_direct_restrict
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (g : RingedToposMorphism B T) :
    let P := (ringedInverseImage g.geometric).obj B
    let f : RingedToposMorphism B P := ⟨g.geometric, 𝟙 P⟩
    ∃ e : moduleDirectImage g ≅ squareRestrict.{w,w,w} K g.structureMap ⋙ moduleDirectImage f,
      ∀ M V (x : ((moduleDirectImage g).obj M).val.obj V),
        (e.hom.app M).val.app V x = x := by
  intro P f
  let L := squareRestrict.{w,w,w} K g.structureMap
  let R := moduleDirectImage g
  let S := L ⋙ moduleDirectImage f
  have hs := affineObstruction_direct_smul g
  let i (M : SheafOfModules.{w} (ringCatSheaf T)) : R.obj M ⟶ S.obj M :=
          { val :=
              { app V := ModuleCat.ofHom (X := (R.obj M).val.obj V) (Y := (S.obj M).val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => rfl
                    map_smul' := fun r x => hs M V r x }
                naturality := fun {V W} g => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl } }
  have hi (M) : IsIso (i M) := Stacks.SheafOfModules.isIso_of_bijective_val_app _
    (fun _ => Function.bijective_id)
  refine ⟨NatIso.ofComponents (fun M => asIso (i M)) ?_, fun _ _ _ => rfl⟩
  intro M N l
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

end HodgeAtoms.Stack
