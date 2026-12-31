module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import StacksFrontier.CategoryTheory.FibredOneMorphism

/-!
# The vertical isomorphism from `y` to the point functor of `a𝒳`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_restriction_eq_over`:
the functor `y`, read in the total category `ToBigFppfObj`, is vertically isomorphic to the
point functor of `a𝒳`, by cartesian factorization from the terminal object of the slice over
`U'`; the vertical isomorphism at that terminal object is the `eqToHom` of the objectwise
linking equality.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The functor `y` into the restriction of `𝒳` to `B0`, read in `ToBigFppfObj`, is vertically
isomorphic to `mrPointFunctor` of `a𝒳`: both lie over `Over.map (siteObject ...).hom`, and at
the terminal object of the slice over `U'` they are linked by `_hylink`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_restriction_eq_over_vertical"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver_vertical
    (U' : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a𝒳 : (schemeStack U').toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ha𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ U'),
      𝒳.str ((a𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U')
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.obj)
    (_hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom)
    (_hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a𝒳 ha𝒳).obj W) :
    ∃ θ : (y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳) ≅
        StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
          (Limits.terminal.from U') a𝒳 ha𝒳,
      ∀ a, (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
        (𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
          (Limits.terminal.from U')).hom).obj a)) (θ.hom.app a) := by
  classical
  let Gt := StacksBridge.toCatFiberedInGroupoidsToObj B0 (⊤_ Scheme.{u}) hS0 𝒳
  have hGp : Gt ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      (StacksBridge.toCatFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳
  have hp := StacksBridge.toBigFppfProj_isFiberedInGroupoids B0 (⊤_ Scheme.{u}) hS0 𝒳
  have hy' : (y ⋙ Gt) ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom := by
    rw [Functor.assoc, hGp, _hy]
  have hP : StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a𝒳 ha𝒳 ⋙
        StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳 =
      Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom :=
    StacksBridge.mrPointFunctor_comp_proj B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
      (Limits.terminal.from U') a𝒳 ha𝒳
  let one : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU' := Over.mk (𝟙 _)
  have ha : ((y ⋙ Gt).obj one).base =
      (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj one := by
    calc ((y ⋙ Gt).obj one).base
        = (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj ((y ⋙ Gt).obj one) :=
          (StacksBridge.toBigFppfProj_obj B0 (⊤_ Scheme.{u}) hS0 𝒳 _).symm
      _ = (((y ⋙ Gt) ⋙ StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj one) := rfl
      _ = (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
            (Limits.terminal.from U')).hom).obj one := Functor.congr_obj hy' one
  have hb : ((StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
        (Limits.terminal.from U') a𝒳 ha𝒳).obj one).base =
      (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj one := by
    calc ((StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
          (Limits.terminal.from U') a𝒳 ha𝒳).obj one).base
        = (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj
            ((StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
              (Limits.terminal.from U') a𝒳 ha𝒳).obj one) :=
          (StacksBridge.toBigFppfProj_obj B0 (⊤_ Scheme.{u}) hS0 𝒳 _).symm
      _ = (((StacksBridge.mrPointFunctor B0 (⊤_ Scheme.{u}) hS0 𝒳 hU'
              (Limits.terminal.from U') a𝒳 ha𝒳) ⋙
            StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).obj one) := rfl
      _ = (Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
            (Limits.terminal.from U')).hom).obj one := Functor.congr_obj hP one
  have hθ₀ : (StacksBridge.toBigFppfProj B0 (⊤_ Scheme.{u}) hS0 𝒳).IsHomLift
      (𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
        (Limits.terminal.from U')).hom).obj one)) (eqToHom (_hylink one)) := by
    refine StacksBridge.toBigFppfProj_isHomLift_of B0 (⊤_ Scheme.{u}) hS0 (eqToHom (_hylink one))
      _ ha hb ?_
    have h2 : eqToHom ha.symm ≫ (eqToHom (_hylink one)).base ≫ eqToHom hb =
        𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
          (Limits.terminal.from U')).hom).obj one) := by
      calc eqToHom ha.symm ≫ (eqToHom (_hylink one)).base ≫ eqToHom hb
          = eqToHom (ha.symm.trans ((congrArg (·.base) (_hylink one)).trans hb)) := by
            rw [StacksBridge.toBigFppfHom_eqToHom_base B0 (⊤_ Scheme.{u}) hS0 (_hylink one),
              eqToHom_trans, eqToHom_trans]
        _ = 𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU'
              (Limits.terminal.from U')).hom).obj one) := eqToHom_refl _ _
    exact h2.symm
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hp
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hy' _ k)
    (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hP _ k) Over.mkIdTerminal
    (eqToHom (_hylink one)) hθ₀
  exact ⟨θ, hθ⟩

end HodgeAtoms.Stack
