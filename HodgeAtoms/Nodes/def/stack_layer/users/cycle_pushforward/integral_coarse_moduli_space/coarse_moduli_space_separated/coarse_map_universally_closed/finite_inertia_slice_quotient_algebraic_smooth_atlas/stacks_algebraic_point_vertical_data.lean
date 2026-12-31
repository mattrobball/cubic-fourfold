module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# The point data of a site-valued point, with its vertical isomorphism

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_equivalence_over_point`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): for a morphism
`p` of stacks over `S` representable by algebraic spaces with flat, locally finitely presented
and surjective projections on some etale presentation, and a scheme-valued point `y` of the
target on a big fppf site, there is a point transformation `τ : h_V ⟶ 𝒴` on all schemes, a
representing algebraic space `R` for `p ×_𝒴 τ` with both properties, and a vertical isomorphism
from `y` transported to the total category to the point functor of `τ`. This is the point
construction inside `stacks_algebraic_equivalence_over_point`, extracted so that the vertical
isomorphism is retained: it is what identifies `τ` with `y`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `p : 𝒳 ⟶ 𝒴` of stacks over `S` representable by algebraic spaces with flat,
locally finitely presented projections and with surjective projections (each read on some etale
presentation, in the project sense), a big fppf site `B`, an object `V` of the site over `S` and
a scheme-valued point `y` of the restriction of `𝒴` over `V`, there is a point transformation
`τ : h_V ⟶ 𝒴` on all schemes whose structure maps are respected, a representing algebraic space
`R` for `p ×_𝒴 τ` on all schemes whose projection is flat and locally of finite presentation on
some etale presentation and surjective on some etale presentation, and a vertical isomorphism
`θ` from `y` transported to the total category of `𝒴` to the point functor of `τ`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_point_vertical_data"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_pointVerticalData
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴)
    (hpflat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) p.left)
    (hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property ⥤
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.p = Over.map V.hom) :
    ∃ (τ : (schemeStack V.left.obj).toSchPseudofunctor.StrongTrans 𝒴.X.toSchPseudofunctor)
      (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj),
        𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom)
      (R : SpaceRep p.left τ),
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase ∧
      HoldsViaSome @Surjective R.toBase ∧
      ∃ θ : (y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒴) ≅
          StacksBridge.mrPointFunctor B S hS 𝒴 V.left.property V.hom.hom τ hτ,
        ∀ a, (StacksBridge.toBigFppfProj B S hS 𝒴).IsHomLift
          (𝟙 ((Over.map V.hom).obj a)) (θ.hom.app a) := by
  classical
  let Gt𝒴 := StacksBridge.toCatFiberedInGroupoidsToObj B S hS 𝒴
  have hGp𝒴 : Gt𝒴 ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 =
      (StacksBridge.toCatFiberedInGroupoids B S hS 𝒴).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒴
  have hp𝒴t := StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS 𝒴
  -- The point transformation `τ` is the fibre of `y` at the identity object of `V`.
  let y' := y ⋙ Gt𝒴
  have hy' : y' ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 = Over.map V.hom := by
    show (y ⋙ Gt𝒴) ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 = Over.map V.hom
    rw [Functor.assoc, hGp𝒴, hy]
  let one : Stacks.AlgebraicGeometry.BigFppfOver B V.left.obj V.left.property := Over.mk (𝟙 _)
  obtain ⟨Y0, hY0⟩ : ∃ Y0, y'.obj one = Y0 := ⟨_, rfl⟩
  have hYb : Y0.base = (Over.map V.hom).obj one := by
    rw [← hY0, ← StacksBridge.toBigFppfProj_obj B S hS 𝒴]
    exact Functor.congr_obj hy' one
  obtain ⟨⟨b, β⟩, hβ⟩ := Y0
  dsimp only at hYb
  subst hYb
  let τ := pointTrans 𝒴.X.toSchPseudofunctor V.left.obj β
  have hτ : ∀ (T : Scheme.{u}) (h : T ⟶ V.left.obj), 𝒴.str ((τ.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ V.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ V.hom.hom := by
    intro T h
    refine (StacksBridge.str_pullback 𝒴 h β).trans ?_
    rw [hβ]
    simp [one]
  let P := StacksBridge.mrPointFunctor B S hS 𝒴 V.left.property V.hom.hom τ hτ
  have hP : P ⋙ StacksBridge.toBigFppfProj B S hS 𝒴 = Over.map V.hom :=
    StacksBridge.mrPointFunctor_comp_proj B S hS 𝒴 V.left.property V.hom.hom τ hτ
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : y'.obj one ⟶ P.obj one,
      (StacksBridge.toBigFppfProj B S hS 𝒴).IsHomLift (𝟙 ((Over.map V.hom).obj one)) θ₀ := by
    rw [hY0, show P.obj one = _ from
      StacksBridge.mrPointFunctor_obj B S hS 𝒴 V.left.property V.hom.hom τ hτ one]
    let φ : StacksBridge.ToBigFppfHom (⟨⟨(Over.map V.hom).obj one, β⟩, hβ⟩ :
          StacksBridge.ToBigFppfObj B S hS 𝒴)
        { base := (Over.map (ObjectProperty.homMk V.hom.hom)).obj one
          fiber := (τ.app (.mk (op one.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (one.left.obj ⟶ V.left.obj)) from ⟨⟨one.hom.hom⟩⟩)
          str_eq := hτ _ _ } :=
      ⟨𝟙 _, (Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app β ≫
        (𝒴.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor.map
          ((Cat.Hom.toNatIso (𝒴.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app β)⟩
    exact ⟨φ, StacksBridge.toBigFppfProj_isHomLift_of B S hS φ _ rfl rfl (by simp; rfl)⟩
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hp𝒴t
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hy' _ k)
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hP _ k) Over.mkIdTerminal θ₀ hθ₀
  -- One representing space with both properties, by uniqueness of representations.
  obtain ⟨R, hRflat⟩ := ((isRepresentableWith_iff p.left).1 hpflat).2.2 V.left.obj τ
  obtain ⟨Rsurj, hRsurj0⟩ := ((isRepresentableWith_iff p.left).1 hpsurj).2.2 V.left.obj τ
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R Rsurj
  have hRsurj : HoldsViaSome @Surjective R.toBase := by
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists Rsurj.toBase).1 hRsurj0
    let π' : EtalePresentation R.space :=
      ⟨π.U, π.a ≫ φ.inv, π.isEtaleAtlas.comp_iso φ.symm⟩
    refine (holdsViaSome_iff_exists R.toBase).2 ⟨π', ?_⟩
    have hinv : φ.inv ≫ R.toBase = Rsurj.toBase := by
      rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hπ' : π'.a ≫ R.toBase = π.a ≫ Rsurj.toBase := by
      show (π.a ≫ φ.inv) ≫ R.toBase = π.a ≫ Rsurj.toBase
      rw [Category.assoc, hinv]
    rw [hπ']
    exact hπ
  exact ⟨τ, hτ, R, hRflat, hRsurj, θ, hθ⟩

end HodgeAtoms.Stack
