module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.unit_section
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_of_universal_loop

/-!
# Objects isomorphic to their translates by a split torus
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

/-- An object fixed by a group `H` acting through `ρ` is fixed by every group mapping to `H`. -/
theorem HomotopyFixedFiber.essImage_restrict {C : Type u} [Category.{v} C]
    {G H K : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C)
    (x : F.obj ⟨op U⟩) (hx : (HomotopyFixedFiber.evaluateToFiber ρ A U).essImage x) :
    (HomotopyFixedFiber.evaluateToFiber τ A U).essImage x := by
  obtain ⟨y, ⟨e⟩⟩ := hx
  refine ⟨(HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U)).obj y, ⟨eqToIso ?_ ≪≫ e⟩⟩
  apply actionFiberInclusion_obj_injective A U
  exact (Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec τ A U) _).trans
    ((Functor.congr_obj (HomotopyFixedFiber.restrict_comp_evaluate ρ σ τ h A U) y).trans
      (Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec ρ A U) y).symm)

/-- Let a split torus `H` act on a Deligne–Mumford stack with separated isomorphism spaces. An object
over `T` which has, over `H × T`, an arrow to itself whose label is the universal point of `H` is
isomorphic to the value of a homotopy fixed object. -/
theorem splitTorus_essImage_of_loop {S : Scheme.{u}} {H : Grp (Over S)} (hH : IsSplitTorusOver H)
    (Y : FppfSliceStack S)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice Y.val Y.property.1 Y.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val) (T : Over S)
    (y : Y.val.obj ⟨op T⟩)
    (n : (actionFiberInclusion B (H.X ⊗ T)).obj
          ((Y.val.map (snd H.X T).op.toLoc).toFunctor.obj y) ⟶
        (actionFiberInclusion B (H.X ⊗ T)).obj
          ((Y.val.map (snd H.X T).op.toLoc).toFunctor.obj y))
    (hn : n.base = eqToHom (actionFiberInclusion_obj_base B (H.X ⊗ T) _) ≫
      Stack.singleObjSectionLabel (P := yonedaGrp.obj H) (op (H.X ⊗ T)) (fst H.X T) ≫
        eqToHom (actionFiberInclusion_obj_base B (H.X ⊗ T) _).symm) :
    (HomotopyFixedFiber.evaluateToFiber (𝟙 (yonedaGrp.obj H)) B T).essImage y := by
  let e : T ⟶ H.X ⊗ T := lift (toUnit T ≫ η[H.X]) (𝟙 T)
  let g : (yonedaGrp.obj H).obj (op (H.X ⊗ T)) := fst H.X T
  have he : e ≫ snd H.X T = 𝟙 T := lift_snd _ _
  have hg : ((yonedaGrp.obj H).map e.op).hom g = 1 := by
    change e ≫ fst H.X T = toUnit T ≫ η[H.X]
    exact lift_fst _ _
  refine HomotopyFixedFiber.essImage_of_universal_loop (𝟙 (yonedaGrp.obj H)) B Y.property.1
    (snd H.X T) e he g hg ?_ ?_ y n hn
  · intro V f k
    let k' : V ⟶ H.X := k
    refine ⟨lift k' f, ⟨lift_snd _ _, ?_⟩, ?_⟩
    · change lift k' f ≫ fst H.X T = k'
      exact lift_fst _ _
    · rintro t ⟨h1, h2⟩
      change t ≫ fst H.X T = k' at h2
      exact CartesianMonoidalCategory.hom_ext _ _ (h2.trans (lift_fst _ _).symm)
        (h1.trans (lift_snd _ _).symm)
  · intro V
    obtain ⟨W', π', e', g', h1, h2, h3, h4⟩ := splitTorus_faithful_unit_test Y hDM hSep hH V
    exact ⟨W', π', e', g', h1, h2, fun k => h3 V (𝟙 V) k, h4⟩

end HodgeAtoms
