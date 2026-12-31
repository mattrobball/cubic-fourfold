module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
import StacksFrontier.CategoryTheory.TwoFibreProductOverReindexSnd
import StacksFrontier.CategoryTheory.TwoFibreProductOverRetarget
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.CategoryTheory.FibredOneMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `A` be a smooth atlas of the stack `𝒳` with `A.U` in `B`, and `f₀` a 1-morphism from the
category of `A.U` to the restriction `toCatFiberedInGroupoids B S hS 𝒳` whose value at the
identity of `A.U` is isomorphic to the atlas object. For every scheme `V` of `B` over `S` and
every `V`-valued point `y` of the restriction, there is a point `t : h_V ⟶ 𝒳` such that, for
every algebraic space `R` representing `A.U ×_𝒳 V`, the 2-fibre product of `f₀` with `y` is
equivalent, over the big fppf site of `V`, to the category of the restriction of `R` (over `V`
through its projection) to that site. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_fibre"]
theorem exists_spaceRep_equivalenceOver_atlasPoint
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (f₀ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val ⥤ᵇ
        (toCatFiberedInGroupoids B S hS 𝒳).val)
    (hf₀ : Nonempty ((Stacks.CategoryTheory.Functor.twoYonedaEvaluation (toCatFiberedInGroupoids B S hS 𝒳).val.p
        (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).obj f₀ ≅
      ⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A), (A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
            ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩))
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property ⥤ (toCatFiberedInGroupoids B S hS 𝒳).val.obj)
    (hy : y ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p = Over.map V.hom) :
    ∃ (t : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor),
      ∀ R : SpaceRep A.map t,
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map V.hom)
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
            (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val.p
          (toCatFiberedInGroupoids B S hS 𝒳).val.p y f₀.toFunctor)
        (Stacks.CategoryTheory.presheafOfCategories ((spaceRestriction B V.left.obj V.left.property R.space
          R.toBase).toFunctor ⋙ typeToCat)).p) := by
  -- Transport `y` and `f₀` to `ToBigFppfObj`.
  let Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳
  have hGp : Gt ⋙ toBigFppfProj B S hS 𝒳 = (toCatFiberedInGroupoids B S hS 𝒳).val.p :=
    toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳
  have hp := toBigFppfProj_isFiberedInGroupoids B S hS 𝒳
  let y' := y ⋙ Gt
  have hy' : y' ⋙ toBigFppfProj B S hS 𝒳 = Over.map V.hom := by
    change (y ⋙ Gt) ⋙ _ = _
    rw [Functor.assoc, hGp, hy]
  -- Step 1: the point `τ` and a vertical isomorphism `y' ≅ pointFunctor τ`.
  let one : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property := Over.mk (𝟙 _)
  obtain ⟨Y, hY⟩ : ∃ Y, y'.obj one = Y := ⟨_, rfl⟩
  have hYb : Y.base = (Over.map V.hom).obj one := by
    rw [← hY, ← toBigFppfProj_obj B S hS 𝒳]
    exact Functor.congr_obj hy' one
  obtain ⟨⟨b, β⟩, hβ⟩ := Y
  dsimp only at hYb
  subst hYb
  let τ := pointTrans 𝒳.X.toSchPseudofunctor V.left.obj β
  have hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom := by
    intro T h
    refine (str_pullback 𝒳 h β).trans ?_
    rw [hβ]
    simp [one]
  let P := pointFunctor B S hS 𝒳 V.left.property V.hom.hom τ hτ
  have hP : P ⋙ toBigFppfProj B S hS 𝒳 = Over.map V.hom :=
    pointFunctor_comp_proj B S hS 𝒳 V.left.property V.hom.hom τ hτ
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : y'.obj one ⟶ P.obj one,
      (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.map V.hom).obj one)) θ₀ := by
    rw [hY, show P.obj one = _ from pointFunctor_obj B S hS 𝒳 V.left.property V.hom.hom τ hτ one]
    let φ : ToBigFppfHom (⟨⟨(Over.map V.hom).obj one, β⟩, hβ⟩ : ToBigFppfObj B S hS 𝒳)
        { base := (Over.map (ObjectProperty.homMk V.hom.hom)).obj one
          fiber := (τ.app (.mk (op one.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (one.left.obj ⟶ V.left.obj)) from ⟨⟨one.hom.hom⟩⟩)
          str_eq := hτ _ _ } :=
      ⟨𝟙 _, (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app β ≫
        (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app β)⟩
    exact ⟨φ, toBigFppfProj_isHomLift_of B S hS φ _ rfl rfl (by simp; rfl)⟩
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hp (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hy' _ k)
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hP _ k) Over.mkIdTerminal θ₀ hθ₀
  -- Step 2: a vertical isomorphism `f₀ ≅ fA`.
  let U' := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let fA := U'.iteratedSliceForward ⋙
    pointFunctor B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A)
  let f₀' : Over U' ⥤ ToBigFppfObj B S hS 𝒳 := f₀.toFunctor ⋙ Gt
  have hf₀' : f₀' ⋙ toBigFppfProj B S hS 𝒳 = Over.forget U' := by
    change (f₀.toFunctor ⋙ Gt) ⋙ _ = _
    rw [Functor.assoc, hGp]
    exact f₀.w
  let bA := U'.iteratedSliceForward ⋙
    Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)
  have hfAc : fA ⋙ toBigFppfProj B S hS 𝒳 = bA := by
    change (U'.iteratedSliceForward ⋙ _) ⋙ _ = _
    rw [Functor.assoc, pointFunctor_comp_proj]
  have hobj : ∀ s : Over U', bA.obj s = s.left := fun s =>
    congrArg Over.mk (Over.w s.hom)
  have hfA : ∀ {s s' : Over U'} (k : s ⟶ s'),
      (toBigFppfProj B S hS 𝒳).IsHomLift ((Over.forget U').map k) (fA.map k) := by
    intro s s' k
    have := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hfAc (bA.map k) k
    have hk : (Over.forget U').map k = eqToHom (hobj s).symm ≫ bA.map k ≫ eqToHom (hobj s') := by
      ext
      simp [bA]; rfl
    rw [hk]
    infer_instance
  obtain ⟨e⟩ := hf₀
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : f₀'.obj (Over.mk (𝟙 U')) ⟶ fA.obj (Over.mk (𝟙 U')),
      (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 ((Over.forget U').obj (Over.mk (𝟙 U')))) ψ₀ := by
    let e₁ := Functor.Fiber.fiberInclusion.map e.hom
    have he₁ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U') e₁ := e.hom.2
    have he₂ := Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hGp (𝟙 U') e₁
    obtain ⟨X, hX, e₂, he₂⟩ : ∃ (X : ToBigFppfObj B S hS 𝒳) (_ : X = _)
        (e₂ : f₀'.obj (Over.mk (𝟙 U')) ⟶ X), (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 U') e₂ :=
      ⟨_, toCatFiberedInGroupoidsToObj_obj B S hS _, Gt.map e₁, he₂⟩
    subst hX
    rw [show fA.obj (Over.mk (𝟙 U')) = _ from
      pointFunctor_obj B S hS 𝒳 hAU (𝒳.atlasStr A) A.map (str_atlasMap 𝒳 A) _]
    have hb : (Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj
        (U'.iteratedSliceForward.obj (Over.mk (𝟙 U'))) = U' :=
      congrArg Over.mk (Category.id_comp _)
    let W₁ := U'.iteratedSliceForward.obj (Over.mk (𝟙 U'))
    let ψ : ToBigFppfHom (⟨⟨U', (A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          ToBigFppfObj B S hS 𝒳)
        ⟨⟨(Over.map (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).obj W₁,
          (A.map.app (.mk (op W₁.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W₁.left.obj ⟶ A.U)) from ⟨⟨W₁.hom.hom⟩⟩)⟩,
          str_atlasMap 𝒳 A _ _⟩ :=
      ⟨Over.homMk (𝟙 _) (by
        ext
        change (𝟙 (B.obj hAU) ≫ 𝟙 (B.obj hAU) ≫
          (ObjectProperty.homMk (𝒳.atlasStr A) : B.obj hAU ⟶ B.obj hS)).hom = _
        simp
        rfl),
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op A.U)))).inv.app
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))⟩
    have hψ : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 U') ψ :=
      toBigFppfProj_isHomLift_of B S hS ψ _ rfl hb (by ext; simp [ψ]; rfl)
    exact ⟨e₂ ≫ ψ, (inferInstance : (toBigFppfProj B S hS 𝒳).IsHomLift (𝟙 U') (e₂ ≫ ψ))⟩
  obtain ⟨βi, hβi⟩ := exists_verticalIso_of_isTerminal hp (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf₀' _ k)
    hfA Over.mkIdTerminal ψ₀ hψ₀
  -- Assembly.
  refine ⟨τ, fun R => ?_⟩
  obtain ⟨E⟩ := nonempty_equivalenceOver_pointFunctor B S hS 𝒳 A hAU V τ hτ R
  exact ⟨(Stacks.CategoryTheory.TwoFibreProductOver.mapBaseFstEquivalenceOver (G := y) (F := f₀.toFunctor) hGp).trans
    ((Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver θ hθ).trans
      ((Stacks.CategoryTheory.TwoFibreProductOver.reindexSndEquivalenceOver βi hβi).trans E))⟩

end HodgeAtoms.Stack.StacksBridge

