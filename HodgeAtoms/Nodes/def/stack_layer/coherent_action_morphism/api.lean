module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.point_lift_comp
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.label_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)

theorem coherentActionMorphism_trivial_obj (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
    let total := sliceExtensionTotalComparison F.val
    let y := total.obj (inc.obj
      (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
    total.obj (inc.obj
      ((((coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left.app
        ⟨op V⟩).toFunctor.obj z)))
      = (CoGrothendieck.ι F.val y.base).obj
          (((F.val.map (𝟙 ⟨op y.base⟩)).toFunctor).obj y.fiber) := by
  have aux : ∀ (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
      (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩))
      (hS : X.IsStack (Scheme.fppfTopology.over S))
      (B : LocallyDiscrete
        (Grothendieck ((yonedaGrp.obj G) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
      (hB : (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B = X)
      (hact : ∀ (hG' : ∀ U : (Over S)ᵒᵖ, IsGroupoid
          (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).obj ⟨U⟩))
        (hS' : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).IsStack
          (Scheme.fppfTopology.over S))
        (V' : Scheme.{u})
        (z' : (groupSchemeActionProduct G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG' hS')).X.toSchPseudofunctor.obj
            ⟨op V'⟩),
        let projz' := ((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B) hG' hS')).app
            ⟨op V'⟩).toFunctor.obj z'
        ((B.map ((coherentActionPointLabel G).app
            (op (Over.mk (sliceExtensionActionGroupPoint hG' hS' V' z')))).toLoc).toFunctor.obj
            projz'.1.fiber)
          = ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp B).map
              (𝟙 ⟨op projz'.1.base⟩)).toFunctor.obj projz'.1.fiber))
      (V : Scheme.{u})
      (z : (groupSchemeActionProduct G.X (StackOver.ofSlice X hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice X hG hS).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison X
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hG hS)).app
          ⟨op V⟩).toFunctor.obj z))
      total.obj (inc.obj ((coherentActionSliceApp hG hS ⟨B, hB⟩ ⟨op V⟩).obj z))
        = (CoGrothendieck.ι X y.base).obj
            (((X.map (𝟙 ⟨op y.base⟩)).toFunctor).obj y.fiber) := by
    intro X hG hS B hB hact V z
    subst hB
    dsimp only [coherentActionSliceApp]
    ext
    · rfl
    · exact heq_of_eq (hact hG hS V z)
  refine aux F.val F.property.1 F.property.2 _ (trivialCoherentAction (yonedaGrp.obj G) F.val).restrict ?_ V z
  intro hG' hS' V' z' projz'
  show ((F.val.map (𝟙 (⟨op projz'.1.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj
      projz'.1.fiber) =
    ((F.val.map (𝟙 (⟨op projz'.1.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj
      projz'.1.fiber)
  rfl

/-- The underlying total object of the coherent action applied to a product object is the
translate of the fibre object by the label group point. -/
theorem coherentActionSliceApp_total_obj {S : Scheme.{u}} {G : Grp (Over S)}
    {Bact : LocallyDiscrete
        (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).IsStack
      (Scheme.fppfTopology.over S)) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (z : (groupSchemeActionProduct G.X
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
        hG hS)).X.toSchPseudofunctor.obj V) :
    ∃ b : Bact.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj
        (op ((sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
            hG hS).X.toSchPseudofunctor V.as.unop).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
              hG hS)).app V).toFunctor.obj z))).base)⟩,
      HEq b ((sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
            hG hS).X.toSchPseudofunctor V.as.unop).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
              hG hS)).app V).toFunctor.obj z))).fiber ∧
      (sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
            hG hS).X.toSchPseudofunctor V.as.unop).obj
            ((coherentActionSliceApp hG hS ⟨Bact, rfl⟩ V).obj z)) =
        ⟨((sliceExtensionTotalComparison
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj
          ((CoGrothendieck.ι (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
            hG hS).X.toSchPseudofunctor V.as.unop).obj
            (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
              hG hS)).app V).toFunctor.obj z))).base,
          (Bact.map ⟨(⟨𝟙 _, sliceExtensionActionGroupPoint hG hS V.as.unop z⟩ : (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z))).base) ⟶ (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z))).base))⟩).toFunctor.obj b⟩ := by
  refine ⟨_, HEq.rfl, ?_⟩
  rfl

/-- The label square for a product morphism: translating by the source point and then
restricting equals restricting and then translating by the target point. -/
theorem coherentActionLabelSquare {S : Scheme.{u}} {G : Grp (Over S)}
    {Bact : LocallyDiscrete
        (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).IsStack (Scheme.fppfTopology.over S))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {z z' : (groupSchemeActionProduct G.X
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
        hG hS)).X.toSchPseudofunctor.obj V} (φ : z ⟶ z') :
    let zF := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z)))
    let zF' := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z')))
    let t := sliceExtensionActionGroupPoint hG hS V.as.unop z
    let t' := sliceExtensionActionGroupPoint hG hS V.as.unop z'
    let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zF.base)
    let q' := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zF'.base)
    let hφ := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).map (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.map φ))).base
    let gz : q ⟶ q := ⟨𝟙 _, t⟩
    let gzp : q' ⟶ q' := ⟨𝟙 _, t'⟩
    let arr : q' ⟶ q := ⟨hφ.op, (1 : (yonedaGrp.obj G).obj (op zF.base))⟩
    arr ≫ gz = gzp ≫ arr := by
  have hφeq : ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).map (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.map φ))).base = φ.snd.1.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (sliceExtensionTotalComparison_map_vertical _ (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.map φ))
  apply CategoryTheory.Grothendieck.ext
  · have h1 := sliceExtensionActionGroupPoint_comp hG hS V.as.unop φ
    rw [← hφeq] at h1
    have heq : ∀ {x y : SingleObj ((yonedaGrp.obj G).obj (op ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z))).base))} (h : x = y),
        (eqToHom h : x ⟶ y) = (1 : (yonedaGrp.obj G).obj (op ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z))).base)) := by
      intro x y h
      cases h
      rfl
    rw [← Functor.singleObjFiber_def, ← Functor.singleObjFiber_def,
      Functor.singleObjFiber_comp, Functor.singleObjFiber_comp,
      Functor.singleObjFiber_mk, Functor.singleObjFiber_mk]
    simp [heq]
    exact h1.symm
  · simp

/-- The underlying total morphism of the coherent action on a product morphism is the
translate of the projection morphism by the label points and the label square. -/
theorem coherentActionSliceApp_total_map {S : Scheme.{u}} {G : Grp (Over S)}
    {Bact : LocallyDiscrete
        (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).obj ⟨U⟩))
    (hS : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).IsStack (Scheme.fppfTopology.over S))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {z z' : (groupSchemeActionProduct G.X
      (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)
        hG hS)).X.toSchPseudofunctor.obj V} (φ : z ⟶ z') :
    let zF := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z)))
    let zF' := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).obj ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).obj (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.obj z')))
    let t := sliceExtensionActionGroupPoint hG hS V.as.unop z
    let t' := sliceExtensionActionGroupPoint hG hS V.as.unop z'
    let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zF.base)
    let q' := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zF'.base)
    let hφ := ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).map (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.map φ))).base
    let gz : q ⟶ q := ⟨𝟙 _, t⟩
    let gzp : q' ⟶ q' := ⟨𝟙 _, t'⟩
    let arr : q' ⟶ q := ⟨hφ.op, (1 : (yonedaGrp.obj G).obj (op zF.base))⟩
    HEq ((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).map ((coherentActionSliceApp hG hS ⟨Bact, rfl⟩ V).map φ)))
      (⟨hφ, (Bact.map ⟨gz⟩).toFunctor.map (((sliceExtensionTotalComparison ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor V.as.unop).map (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor.map φ))).fiber : (zF.fiber : Bact.obj ⟨q⟩) ⟶ (Bact.map ⟨arr⟩).toFunctor.obj (zF'.fiber : Bact.obj ⟨q'⟩)) ≫ (Bact.mapComp' ⟨arr⟩ ⟨gz⟩ ⟨arr ≫ gz⟩ rfl).symm.hom.toNatTrans.app (zF'.fiber : Bact.obj ⟨q'⟩) ≫ (Bact.mapComp' ⟨gzp⟩ ⟨arr⟩ ⟨arr ≫ gz⟩ (by exact congrArg _ (coherentActionLabelSquare hG hS V φ).symm)).hom.toNatTrans.app (zF'.fiber : Bact.obj ⟨q'⟩)⟩ :
          (⟨zF.base, (Bact.map ⟨gz⟩).toFunctor.obj (zF.fiber : Bact.obj ⟨q⟩)⟩ : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact).CoGrothendieck) ⟶
            ⟨zF'.base, (Bact.map ⟨gzp⟩).toFunctor.obj (zF'.fiber : Bact.obj ⟨q'⟩)⟩) := by
  have hψ : ∀ {x y : (StackOver.ofSlice
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor.obj
        ⟨op V.as.unop⟩} (ψ : x ⟶ y),
      (sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map
        ((CoGrothendieck.ι (StackOver.ofSlice
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS).X.toSchPseudofunctor
          V.as.unop).map ψ) = ψ.1 := by
    intro x y ψ
    change (sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).map
        ((CoGrothendieck.ι (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)) V.as.unop).map ψ) = ψ.1
    have hι : (CoGrothendieck.ι (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)) V.as.unop).map ψ =
        ⟨𝟙 V.as.unop, ψ ≫ ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact)).mapId
          ⟨op V.as.unop⟩).inv.toNatTrans.app y⟩ := by
      apply Pseudofunctor.CoGrothendieck.Hom.ext
      · simp [CoGrothendieck.ι_map_base]
      · simp [CoGrothendieck.ι_map_fiber]
    rw [hι]
    exact sliceExtensionTotalComparison_map_vertical _ ψ
  simp only [hψ]
  have hT : ((coherentActionSliceApp hG hS ⟨Bact, rfl⟩ V).map φ).1 =
      (mapCoherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor Bact G.X
        (coherentActionPointFunctor G Bact)
        (((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor ⋙
          Functor.Fiber.fiberInclusion
            (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact))
            (S := V.as.unop))
        (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (fun {x y} ψ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)).map φ :=
    by rfl
  rw [hT]
  cases hL : (mapCoherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor Bact G.X
        (coherentActionPointFunctor G Bact)
        (((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor ⋙
          Functor.Fiber.fiberInclusion
            (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact))
            (S := V.as.unop))
        (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (fun {x y} ψ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)).map φ with
  | mk bl fl =>
    apply Eq.heq
    congr 1
    · have hbl : bl = ((mapCoherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor Bact G.X
        (coherentActionPointFunctor G Bact)
        (((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor ⋙
          Functor.Fiber.fiberInclusion
            (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact))
            (S := V.as.unop))
        (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (fun {x y} ψ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)).map φ).base := by rw [hL]
      rw [hbl]
      dsimp only [mapCoherentPointLift, coherentActionPointFunctor]
      simp only [Functor.comp_map]
      dsimp only [Functor.Fiber.fiberInclusion]
      simp only [Pseudofunctor.CoGrothendieck.map_map_base, hψ, Over.homMk_left]
    · have hbl : bl = ((mapCoherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor Bact G.X
        (coherentActionPointFunctor G Bact)
        (((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor ⋙
          Functor.Fiber.fiberInclusion
            (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact))
            (S := V.as.unop))
        (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (fun {x y} ψ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)).map φ).base := by rw [hL]
      subst hbl
      have hfl : fl = ((mapCoherentPointLift (yonedaGrp.obj G).singleObjSection.toFunctor Bact G.X
        (coherentActionPointFunctor G Bact)
        (((groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice
            ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact) hG hS)).app V).toFunctor ⋙
          Functor.Fiber.fiberInclusion
            (p := HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
              ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp Bact))
            (S := V.as.unop))
        (fun x => sliceExtensionActionGroupPoint hG hS V.as.unop x)
        (fun {x y} ψ => sliceExtensionActionGroupPoint_comp hG hS V.as.unop ψ)).map φ).fiber := by exact eq_of_heq (Eq.mpr (congrArg (fun x => HEq x.fiber fl) hL) HEq.rfl).symm
      rw [hfl]
      dsimp only [mapCoherentPointLift, coherentActionPointFunctor]
      simp only [Functor.comp_map]
      dsimp only [Functor.Fiber.fiberInclusion]
      simp only [Pseudofunctor.CoGrothendieck.map_map_fiber, Pseudofunctor.mapNatTrans_naturality]
      rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl]
      dsimp only [Pseudofunctor.mapNatTrans, coherentActionPointLabel, Quiver.Hom.toLoc]
      exact labelTransport_congr (hψ _).symm _ _
        (by
          rw [← congrArg Pseudofunctor.CoGrothendieck.Hom.base (hψ _)]
          exact (coherentActionLabelSquare hG hS V φ).symm)
        (coherentActionLabelSquare hG hS V φ).symm

end HodgeAtoms.Stack

section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The underlying morphism of `coherentActionMorphism A` is `coherentActionSliceMorphism`. -/
theorem coherentActionMorphism_left {S : Scheme.{u}} {G : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    (coherentActionMorphism A).left = coherentActionSliceMorphism X.property.1 X.property.2 A :=
  by rfl

/-- The component of `coherentActionSliceMorphism` on a test scheme `V` is
`(coherentActionSliceApp hG hS A V).toCatHom`. -/
theorem coherentActionSliceMorphism_app {S : Scheme.{u}} {G : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (coherentActionSliceMorphism hG hS A).app V = (coherentActionSliceApp hG hS A V).toCatHom :=
  by rfl

end HodgeAtoms.Stack

end
