module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.finite_type_of_quasi_compact_atlas

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Local finite type passes along a representable locally finite type morphism.
Finite type of the source is then equivalent to the existence of a smooth atlas
whose structure morphism to the base is quasi-compact. -/
@[blueprint "stack_div_anchor_model_retarget_finite_type"]
theorem stackDivAnchorModelRetargetFiniteType {B : Scheme.{u}} (𝒮 𝒯 : StackOver B)
    (f : StackOver.Hom 𝒮 𝒯)
    (hf : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @LocallyOfFiniteType q) f.left)
    (h𝒯 : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒯) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒮 ∧
      (dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒮 ↔
        ∃ A : SmoothAtlas 𝒮.X.toSchPseudofunctor, QuasiCompact (𝒮.atlasStr A)) := by
  have hL : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒮 := by
    obtain ⟨_, A, _, hA⟩ := h𝒯
    obtain ⟨R, hR⟩ := hf.2.2 A.U A.map
    -- The presheaf property on R → h_A already gives a scheme over A.U.
    obtain ⟨W, g, i, sq⟩ := hR.1 (𝟙 (yoneda.obj A.U))
    have hg : LocallyOfFiniteType g := hR.2 _ _ _ sq
    have hi : IsIso i := sq.isIso_fst_of_isIso
    let e := Pseudofunctor.ofPresheafMap.{u + 1} i
    have he (b : LocallyDiscrete Scheme.{u}ᵒᵖ) : (e.app b).toFunctor.IsEquivalence := by
      let E := ((asIso i).app b.as).toEquiv
      refine { faithful := Pseudofunctor.faithful_ofPresheafMap_app i b
               full := (Pseudofunctor.full_ofPresheafMap_app_iff i b).mpr E.injective
               essSurj := ⟨fun y => ?_⟩ }
      obtain ⟨x, hx⟩ := E.surjective y.down.as
      exact ⟨⟨⟨x⟩⟩, ⟨Pseudofunctor.ofPresheaf.isoMk (P := R.space) (X := b.as) hx⟩⟩
    -- The first projection inherits smoothness and surjectivity from the atlas.
    let p := R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left A.map)
    let C : SmoothAtlas 𝒮.X.toSchPseudofunctor :=
      { U := W
        map := e.vcomp p
        isSmooth := IsRepresentableWith.comp_equivalence e.equivalenceOfIsEquivalence
          (R.firstProjection_isRepresentableWith hf.1 A.isSmooth)
        isSurjective := IsRepresentableWith.comp_equivalence e.equivalenceOfIsEquivalence
          (R.firstProjection_isRepresentableWith hf.1 A.isSurjective) }
    refine ⟨SmoothAtlas.isAlgebraicStack 𝒮.X C, C, ?_⟩
    -- Evaluate the pullback square at the identity of W.
    let r := (e.app ⟨op W⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)
    let c := (R.bicategoricalEquivalence.hom.app ⟨op W⟩).toFunctor.obj r
    have hcomm : i ≫ R.toBase = yoneda.map g := sq.w.trans (Category.comp_id _)
    have hsnd : c.snd = (show ULift.{u + 1} (Discrete (W ⟶ A.U)) from ⟨⟨g⟩⟩) := by
      have h := (R.bicategoricalEquivalenceToBase.hom.as.app ⟨op W⟩).toNatTrans.app r
      apply (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj A.U) (op W)).injective
      refine (Pseudofunctor.ofPresheaf.eq_of_hom.{u + 1} (P := yoneda.obj A.U) (X := op W) h).trans ?_
      have h' := congrArg (fun k : yoneda.obj W ⟶ yoneda.obj A.U => k.app (op W) (𝟙 W)) hcomm
      exact h'.trans (Category.id_comp g)
    have hstr : 𝒮.atlasStr C = g ≫ 𝒯.atlasStr A := by
      refine (StackOver.Hom.str_app f W c.fst).symm.trans ?_
      refine (StacksBridge.str_eq_of_hom 𝒯 c.iso.hom).trans ?_
      rw [hsnd]
      exact StacksBridge.str_atlasMap 𝒯 A W g
    rw [hstr]
    have : LocallyOfFiniteType (𝒯.atlasStr A) := hA
    infer_instance
  refine ⟨hL, ?_, ?_⟩
  · rintro ⟨_, A, hqc, _⟩
    exact ⟨A, hqc⟩
  · rintro ⟨A, hqc⟩
    exact StacksBridge.isFiniteType_of_quasiCompact_atlas 𝒮 hL.1 hL A hqc

end HodgeAtoms.Stack
