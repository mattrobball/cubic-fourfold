module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalCriteriaSchemePoints

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The liftBased atlas point is vertically naturally isomorphic to the `A.map` point functor
on the slice over the atlas site object: at the terminal object both are the atlas point, and
the isomorphism propagates by uniqueness of cartesian lifts. -/
@[blueprint "atlas_liftBased_point_iso"]
theorem atlasLiftBasedPointIso
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (A : SmoothAtlas 𝒳.X.toSchPseudofunctor)
    (hAU : B.Contains A.U) :
    let V := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
    let x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
      ⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩
    let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
      (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V x
    ∃ θ : (f.toFunctor ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳) ≅
        (V.iteratedSliceForward ⋙
          pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)),
      ∀ a, (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 a.left) (θ.hom.app a) := by
  classical
  let V : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let fatlas : ToBigFppfObj B S hS 𝒳 :=
    ⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩
  let xpt : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber V :=
    ⟨toCatFiberedInGroupoidsObj B S hS fatlas, toCatFiberedInGroupoids_p_obj B S hS _⟩
  let f := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased (toCatFiberedInGroupoids B S hS 𝒳).val.p
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V xpt
  let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
  let PA : Over V ⥤ ToBigFppfObj B S hS 𝒳 :=
    V.iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  have hF : ∀ {a b : Over V} (k : a ⟶ b),
      (toBigFppfProj B S hS 𝒳).IsHomLift ((Over.forget V).map k) ((f.toFunctor ⋙ Gt).map k) := by
    intro a b k
    have hw : (f.toFunctor ⋙ Gt) ⋙ toBigFppfProj B S hS 𝒳 = Over.forget V := by
      have h1 : Gt ⋙ toBigFppfProj B S hS 𝒳 =
          (toCatFiberedInGroupoids B S hS 𝒳).val.p :=
        toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
      exact (congrArg (fun G => f.toFunctor ⋙ G) h1).trans f.w
    exact @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _ _ _ _ hw _ _
      ((Over.forget V).map k) _ _ k (IsHomLift.map (Over.forget V) k)
  have hPAw : PA ⋙ toBigFppfProj B S hS 𝒳 = Over.forget V := by
    change (V.iteratedSliceForward ⋙
      pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)) ⋙
        toBigFppfProj B S hS 𝒳 = Over.forget V
    rw [Functor.assoc, pointFunctor_comp_proj]
    exact Stacks.CategoryTheory.Over.iteratedSliceForward_comp_map V
  have hG : ∀ {a b : Over V} (k : a ⟶ b),
      (toBigFppfProj B S hS 𝒳).IsHomLift ((Over.forget V).map k) (PA.map k) := by
    intro a b k
    exact @Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq _ _ _ _ _ _ _ _ _ hPAw _ _
      ((Over.forget V).map k) _ _ k (IsHomLift.map (Over.forget V) k)
  -- The comparison at the terminal object.
  have hobj : PA.obj (Over.mk (𝟙 V)) = fatlas := by
    show (pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)).obj
        (V.iteratedSliceForward.obj (Over.mk (𝟙 V))) =
      (⟨⟨V, (A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
        ToBigFppfObj B S hS 𝒳)
    rw [pointFunctor_obj]
    congr 1
  have hobj𝒳 : Gt.obj xpt.val = PA.obj (Over.mk (𝟙 V)) := by
    rw [hobj]
    exact toCatFiberedInGroupoidsToObj_obj B S hS fatlas
  let cl := Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift (toCatFiberedInGroupoids B S hS 𝒳).val.p
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids V xpt (Over.mk (𝟙 V))
  have hφlift : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) cl.φ :=
    cl.isStronglyCartesian.toIsHomLift
  let θ₀ : (f.toFunctor ⋙ Gt).obj (Over.mk (𝟙 V)) ⟶ PA.obj (Over.mk (𝟙 V)) :=
    Gt.map cl.φ ≫ eqToHom hobj𝒳
  have hθ₀ : (toBigFppfProj B S hS 𝒳).IsHomLift
      (𝟙 ((Over.forget V).obj (Over.mk (𝟙 V)))) θ₀ := by
    haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 V) (Gt.map cl.φ) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳)
        (𝟙 V) cl.φ
    have hdom : (toBigFppfProj B S hS 𝒳).obj (Gt.obj xpt.val) = V := by
      rw [toBigFppfProj_obj,
        show Gt.obj xpt.val = fatlas from toCatFiberedInGroupoidsToObj_obj B S hS fatlas]
    have hcod : (toBigFppfProj B S hS 𝒳).obj (PA.obj (Over.mk (𝟙 V))) = V := by
      rw [hobj, toBigFppfProj_obj]
    haveI : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 V) (eqToHom hobj𝒳) :=
      IsHomLift.of_fac' _ _ _ hdom hcod (by simp [eqToHom_map, hcod])
    have hθ₀' : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 V ≫ 𝟙 V) θ₀ :=
      inferInstanceAs ((toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 V ≫ 𝟙 V)
        (Gt.map cl.φ ≫ eqToHom hobj𝒳))
    simp only [Category.id_comp] at hθ₀'
    exact hθ₀'
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal
    (toBigFppfProj_isFiberedInGroupoids B S hS 𝒳) hF hG Over.mkIdTerminal θ₀ hθ₀
  refine ⟨θ, fun a => hθ a⟩

end HodgeAtoms.Stack.StacksBridge
