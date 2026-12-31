module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.CategoryTheory.Sites.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Module inverse image along a geometric morphism preserves finite limits and finite colimits. -/
@[blueprint "module_inverse_image_exact"]
theorem moduleInverseImage_exact
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) :
    PreservesFiniteLimits (moduleInverseImage f R) ∧
      PreservesFiniteColimits (moduleInverseImage f R) := by
  have _ := ‹HasWeakSheafify J AddCommGrpCat.{w}›
  have _ := ‹J.WEqualsLocallyBijective AddCommGrpCat.{w}›
  have _ := ‹HasWeakSheafify K AddCommGrpCat.{w}›
  have _ := ‹K.WEqualsLocallyBijective AddCommGrpCat.{w}›
  constructor
  · let U_R : SheafOfModules.{w} (ringCatSheaf R) ⥤ Sheaf J (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let U_S : SheafOfModules.{w} (ringCatSheaf ((ringedInverseImage f).obj R)) ⥤
        Sheaf K (Type w) :=
      SheafOfModules.toSheaf (ringCatSheaf ((ringedInverseImage f).obj R)) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})
    have hIso : U_R ⋙ f.L ≅ moduleInverseImage f R ⋙ U_S :=
      NatIso.ofComponents
        (fun M =>
          { hom := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }⟩
            inv := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }⟩
            hom_inv_id := rfl
            inv_hom_id := rfl })
        (fun _ => rfl)
    have : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    have : PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w})) :=
      ⟨fun _ _ _ => inferInstance⟩
    have : PreservesFiniteLimits (sheafCompose K (forget AddCommGrpCat.{w})) :=
      ⟨fun _ _ _ => inferInstance⟩
    have : (sheafCompose K (forget AddCommGrpCat.{w})).ReflectsIsomorphisms := by
      constructor
      intro X Y g hg
      have hg' : IsIso (((Functor.whiskeringRight Dᵒᵖ AddCommGrpCat.{w} (Type w)).obj
          (forget AddCommGrpCat.{w})).map ((sheafToPresheaf K AddCommGrpCat.{w}).map g)) :=
        inferInstanceAs (IsIso ((sheafToPresheaf K (Type w)).map
          ((sheafCompose K (forget AddCommGrpCat.{w})).map g)))
      have hApp : ∀ V, IsIso (((sheafToPresheaf K AddCommGrpCat.{w}).map g).app V) := fun V => by
        have hV : IsIso ((forget AddCommGrpCat.{w}).map
            (((sheafToPresheaf K AddCommGrpCat.{w}).map g).app V)) :=
          NatIso.isIso_app_of_isIso
            (((Functor.whiskeringRight Dᵒᵖ AddCommGrpCat.{w} (Type w)).obj
              (forget AddCommGrpCat.{w})).map ((sheafToPresheaf K AddCommGrpCat.{w}).map g)) V
        exact isIso_of_reflects_iso _ (forget AddCommGrpCat.{w})
      have hNat : IsIso ((sheafToPresheaf K AddCommGrpCat.{w}).map g) :=
        NatIso.isIso_of_isIso_app _
      exact isIso_of_reflects_iso g (sheafToPresheaf K AddCommGrpCat.{w})
    have : U_S.ReflectsIsomorphisms := inferInstance
    have : PreservesFiniteLimits U_R := inferInstance
    have : PreservesFiniteLimits U_S := inferInstance
    have : PreservesFiniteLimits (moduleInverseImage f R ⋙ U_S) :=
      preservesFiniteLimits_of_natIso hIso
    constructor
    intro I _ _
    have : ReflectsLimitsOfShape I U_S :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    exact preservesLimitsOfShape_of_reflects_of_preserves (moduleInverseImage f R) U_S
  · let φ : RingedToposMorphism R ((ringedInverseImage f).obj R) := ⟨f, 𝟙 _⟩
    have : (moduleInverseImage f R).IsLeftAdjoint :=
      (moduleInverseImageDirectImageAdjunction φ).isLeftAdjoint
    infer_instance

end CategoryTheory.Sheaf
