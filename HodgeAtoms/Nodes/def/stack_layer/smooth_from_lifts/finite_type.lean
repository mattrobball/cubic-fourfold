module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_swap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp

/-! # Finite type of a map of stacks from finite type of the stacks -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Let `f : M ⟶ B` be a map of stacks over a scheme `S`, let `U` be a smooth atlas of `M` locally of
finite type over `S`, and let `V` be a locally Noetherian smooth atlas of `B`. Then every algebraic
space representing `M ×_B V` is locally of finite type over `V`. -/
theorem spaceRep_locallyOfFiniteType_of_smoothAtlas {S : Scheme.{u}} {M B : StackOver S}
    (f : StackInGroupoids.Hom M.X B.X)
    (hf : ∀ (T : Scheme.{u}) (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
      B.str ((f.app ⟨op T⟩).toFunctor.obj x) = M.str x)
    (U : SmoothAtlas M.X.toSchPseudofunctor) (hU : LocallyOfFiniteType (M.atlasStr U))
    (V : SmoothAtlas B.X.toSchPseudofunctor) [IsLocallyNoetherian V.U]
    (R : SpaceRep f V.map) : HoldsViaSome @LocallyOfFiniteType R.toBase := by
  obtain ⟨R₁, π, hπ⟩ := V.isSmooth.2.2 U.U (Pseudofunctor.StrongTrans.vcomp U.map f)
  have h1 : yoneda.preimage (π.a ≫ R₁.toSource) ≫ B.atlasStr V =
      yoneda.preimage (π.a ≫ R₁.toBase) ≫ M.atlasStr U := by
    have h2 := StacksBridge.spaceRep_fst_comp_atlasStr B V (M.atlasStr U) (Pseudofunctor.StrongTrans.vcomp U.map f)
      (fun T h => (hf T _).trans (StacksBridge.str_atlasMap M U T h)) R₁ π.U (yonedaEquiv π.a)
    have h3 : yoneda.preimage (π.a ≫ R₁.toSource) =
        R₁.toSource.app (op π.U) (yonedaEquiv π.a) := by
      apply yoneda.map_injective
      apply yonedaEquiv.injective
      rw [yoneda.map_preimage, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have h4 : yoneda.preimage (π.a ≫ R₁.toBase) =
        R₁.toBase.app (op π.U) (yonedaEquiv π.a) := by
      apply yoneda.map_injective
      apply yonedaEquiv.injective
      rw [yoneda.map_preimage, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [h3, h4]
    exact h2
  have hs : Smooth (yoneda.preimage (π.a ≫ R₁.toBase)) := hπ
  have h5 : LocallyOfFiniteType (yoneda.preimage (π.a ≫ R₁.toSource) ≫ B.atlasStr V) := by
    rw [h1]
    infer_instance
  have h6 : LocallyOfFiniteType (yoneda.preimage (π.a ≫ R₁.toSource)) :=
    locallyOfFiniteType_of_comp _ (B.atlasStr V)
  have h8 : ∀ {X : SchemePresheaf.{u}} (h : X = R₁.space),
      HoldsViaSome @LocallyOfFinitePresentation (eqToHom h ≫ R₁.toSource) := by
    rintro X rfl
    rw [eqToHom_refl, Category.id_comp]
    exact ⟨π, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr h6⟩
  have hQ : HoldsViaSome @LocallyOfFinitePresentation R₁.swap.toBase := by
    rw [SpaceRep.swap_toBase]
    exact h8 _
  let t : (schemeStack V.U).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := V.map
  obtain ⟨π', h7⟩ := spaceRep_lfp_of_smoothAtlas f U (Iso.refl t) R₁.swap hQ R
  have : LocallyOfFinitePresentation (yoneda.preimage (π'.a ≫ R.toBase)) := h7
  exact ⟨π', (inferInstance : LocallyOfFiniteType (yoneda.preimage (π'.a ≫ R.toBase)))⟩

end HodgeAtoms.Stack
