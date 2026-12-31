module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.Subcategory

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the stack `h_U` of a scheme `U` over `B`, with structure morphism induced by `U ⟶ B`, is
of finite type over `B`, then the morphism `U ⟶ B` is quasi-compact. -/
@[blueprint "scheme_quasi_compact_of_stack_finite_type"]
theorem schemeStack_quasiCompact_of_isFiniteTypeStack {B : Scheme.{u}} (U : Over B)
    (h : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (⟨schemeStack U.left, schemeStackMap U.hom⟩ : StackOver B)) :
    QuasiCompact U.hom := by
  classical
  rcases h with ⟨_, A, hAtlasQC, _⟩
  let g : A.U ⟶ U.left := yoneda.preimage (homOfStrongTrans A.map)
  have hg : yoneda.map g = homOfStrongTrans A.map := yoneda.map_preimage _
  let X : StackOver B := ⟨schemeStack U.left, schemeStackMap U.hom⟩
  let aobj : X.X.toSchPseudofunctor.obj (.mk (op A.U)) :=
    (A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  let gobj : X.X.toSchPseudofunctor.obj (.mk (op A.U)) :=
    ((schemeStackMap g).app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  have hpta : pt (yoneda.obj U.left) aobj = g := by
    have h := congrArg (fun φ : yoneda.obj A.U ⟶ yoneda.obj U.left =>
      φ.app (op A.U) (𝟙 A.U)) hg
    have h' := h.symm
    simp [homOfStrongTrans] at h'
    exact h'
  have hptg : pt (yoneda.obj U.left) gobj = g := by
    change (𝟙 A.U ≫ g) = g
    simp
  have hobj : aobj = gobj :=
    (pt_injective (P := yoneda.obj U.left)) (hpta.trans hptg.symm)
  change QuasiCompact (StackOver.str X aobj) at hAtlasQC
  have hAtlasMap : StackOver.str X aobj = g ≫ U.hom := by
    rw [hobj]
    change (𝟙 A.U ≫ g) ≫ U.hom = g ≫ U.hom
    simp
  have hAtlasQC' : QuasiCompact (g ≫ U.hom) := by
    rw [← hAtlasMap]
    exact hAtlasQC
  have hgsurj : Function.Surjective g := by
    intro x
    let idMap : StackInGroupoids.Hom (schemeStack U.left) (schemeStack U.left) :=
      Pseudofunctor.StrongTrans.id (schemeStack U.left).toSchPseudofunctor
    obtain ⟨y, hy⟩ := (points_atlas_and_space_agreement.2 A).2.2
      (StackPoints.ofScheme idMap x)
    have hpointA : StackPoints.ofScheme A.map y =
        StackPoints.ofScheme (schemeStackMap g) y := by
      change StackPoints.ofObj aobj y = StackPoints.ofObj gobj y
      exact congrArg (fun z => StackPoints.ofObj z y) hobj
    have hpre : StackPoints.ofScheme (schemeStackMap g) y =
        StackPoints.ofScheme idMap (g y) := by
      have hpre' := StackPoints.ofScheme_precomp (t := idMap) (a := g) y
      have hmap : StackPoints.ofScheme (schemeStackMap g) y =
          StackPoints.ofScheme
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp
              idMap) y := by
        change StackPoints.ofObj
            (((schemeStackMap g).app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) y =
          StackPoints.ofObj
            ((((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map g)).vcomp idMap).app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) y
        apply congrArg (fun z => StackPoints.ofObj z y)
        apply (pt_injective (P := yoneda.obj U.left))
        change g = g
        rfl
      exact hmap.trans (by simpa [HodgeAtoms.schemeStackMap_def, idMap] using hpre')
    change StackPoints.ofScheme A.map y = StackPoints.ofScheme idMap x at hy
    have hxy := (isHomeomorph_stackPointsOfScheme_id U.left).injective
      ((hpointA.trans hpre).symm.trans hy)
    exact ⟨y, hxy⟩
  have hQC : QuasiCompact U.hom := by
    rw [AlgebraicGeometry.quasiCompact_iff]
    intro V hVopen hVcompact
    have hsource : IsCompact ((g ≫ U.hom) ⁻¹' V) :=
      hAtlasQC'.isCompact_preimage V hVopen hVcompact
    have himage : g '' ((g ≫ U.hom) ⁻¹' V) = U.hom ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hy
      · intro hz
        obtain ⟨y, rfl⟩ := hgsurj z
        refine ⟨y, ?_, rfl⟩
        simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hz
    rw [← himage]
    exact hsource.image (by fun_prop)
  exact hQC

end HodgeAtoms.Stack
