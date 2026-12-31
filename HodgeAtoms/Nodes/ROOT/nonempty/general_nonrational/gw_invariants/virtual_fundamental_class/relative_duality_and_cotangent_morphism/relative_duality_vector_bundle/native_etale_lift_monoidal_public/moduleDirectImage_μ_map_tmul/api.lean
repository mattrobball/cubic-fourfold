module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Pointwise formula for a pairing of sheaves of modules on the lifted Zariski site composed
with the lax tensor map of the module direct image: on a pure tensor of sections `m` and `n`
over `V`, postcomposing the direct-image tensor map with the direct image of the pairing
`c : M ⊗ N ⟶ Z` is the pairing `c` applied at the inverse-image open of `V` to the
forgetful tensor comparison of the two sections over the inverse-image open. -/
theorem moduleDirectImage_μ_map_tmul {X S : Scheme.{u}} (f : X ⟶ S)
    {M N Z : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)} (c : M ⊗ N ⟶ Z)
    (V : (AsSmall.{u + 1} S.Opens)ᵒᵖ) :
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
    ∀ (m : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj V)
      (n : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj N).val.obj V),
    (((Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) M N).val.app V ≫
        ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map c).val.app V))
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) _ _).app V
          (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} S).1.obj.obj V] n)) =
      c.val.app
        (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
          (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) M N).app
          (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
            (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)
          (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} X).1.obj.obj
            (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
              (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)] n)) := by
  letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal.{u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  intro m n
  have h : ∀ (m : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj V)
      (n : ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj N).val.obj V),
      (Functor.LaxMonoidal.μ (CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) M N).val.app V
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) _ _).app V
            (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} S).1.obj.obj V] n)) =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) M N).app
          (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
            (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)
          (m ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} X).1.obj.obj
            (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
              (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj V)] n) :=
    moduleDirectImage_μ_tmul f M N V
  have h' := congrArg (((CategoryTheory.Sheaf.moduleDirectImage
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).map c).val.app V) (h m n)
  refine h'.trans ?_
  exact rfl

end HodgeAtoms.SchemeEtaleZariski
