module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.prestable_chart_fiber_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # The space representing the fibre of the curve stack is locally of finite presentation -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}}

/-- The extension `p` of a transformation `p₀` of slices keeps the map to `S` of an object. -/
theorem sliceExtension_g_app {M₀ B₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (hB : IsSliceInclusion.{1, 0, 0, 1} B₀ iB) (p₀ : M₀ ⟶ B₀)
    (p : sliceExtension M₀ ⟶ sliceExtension B₀)
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    {W : Scheme.{0}} (y : (sliceExtension M₀).obj ⟨op W⟩) :
    SliceExtension.g ((p.app ⟨op W⟩).toFunctor.obj y) = SliceExtension.g y := by
  obtain ⟨k, u, ⟨e⟩⟩ := exists_sliceLift iM hM y
  have s1 : SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
      ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) = k :=
    sliceLift_base iB hB k _ (Iso.refl _)
  have s2 : SliceExtension.g ((p.app ⟨op W⟩).toFunctor.obj
        ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) =
      SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) :=
    SliceExtension.g_eq_of_hom ((ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)
  have s3 := SliceExtension.g_eq_of_hom ((p.app ⟨op W⟩).toFunctor.map e.hom)
  exact s3.symm.trans ((s2.trans s1).trans (sliceLift_base iM hM k u e).symm)

/-- Let `S` be locally noetherian, let `M₀` be a slice stack over `S` whose extension `Mabs` is
locally of finite type over `S`, and let `p` extend a transformation from `M₀` to the stack of
`n`-marked prestable curves over `S`. Then every algebraic space representing the 2-fibre product
of `p` with a map from a scheme `T` is locally of finite presentation over `T`, read on an étale
presentation. -/
theorem spaceRep_lfp_of_prestableCurveStack [IsLocallyNoetherian S] {n : ℕ}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hMG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (M₀.obj ⟨T⟩))
    (hMS : M₀.IsStack (Scheme.fppfTopology.over S))
    (hft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack (StackOver.ofSlice M₀ hMG hMS))
    (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hBS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
    (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    (p₀ : M₀ ⟶ prestableCurveStack n S)
    (p : sliceExtension M₀ ⟶ sliceExtension (prestableCurveStack n S))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
    (R : SpaceRep p t) : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
  obtain ⟨-, A, hA⟩ := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff _).mp hft
  let A' : SmoothAtlas (sliceExtension M₀) := A
  let B := StackOver.ofSlice (prestableCurveStack n S) hBG hBS
  let q : StackInGroupoids.Hom (schemeStack A.U) B.X := A'.map ≫ p
  let x₀ : (sliceExtension M₀).obj ⟨op A.U⟩ := (A'.map.app ⟨op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩
  have hstr : yoneda.preimage (homOfStrongTrans (q.vcomp B.toBase)) = SliceExtension.g x₀ := by
    have h1 : (yoneda.map (yoneda.preimage (homOfStrongTrans (q.vcomp B.toBase)))).app (op A.U)
        (𝟙 A.U) = (homOfStrongTrans (q.vcomp B.toBase)).app (op A.U) (𝟙 A.U) :=
      congrArg (fun ψ : yoneda.obj A.U ⟶ yoneda.obj S => ψ.app (op A.U) (𝟙 A.U))
        (yoneda.map_preimage _)
    refine (Category.id_comp _).symm.trans (h1.trans ?_)
    change SliceExtension.g ((p.app ⟨op A.U⟩).toFunctor.obj x₀) = _
    exact sliceExtension_g_app iM hM iB hB p₀ p ip x₀
  have hA' : LocallyOfFiniteType (SliceExtension.g x₀) := hA
  have hLfp : LocallyOfFinitePresentation
      (Over.mk (yoneda.preimage (homOfStrongTrans (q.vcomp B.toBase)))).hom := by
    change LocallyOfFinitePresentation (yoneda.preimage _)
    rw [hstr]
    infer_instance
  let yT : (sliceExtension (prestableCurveStack n S)).obj ⟨op T⟩ :=
    (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  obtain ⟨t', ⟨et⟩, Q, hQ, -⟩ := prestableChartFiberSpaceRep S n hBG hBS
    (Over.mk (yoneda.preimage (homOfStrongTrans (q.vcomp B.toBase)))) q hLfp
    (yoneda.map_preimage _).symm (Over.mk (SliceExtension.g yT))
    ((SliceExtension.base_eq yT).symm ▸ yT.1.fiber)
  have eT : (t'.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ yT :=
    et ≪≫ eqToIso (SliceExtension.mk_eta yT)
  let t'' : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S) := t'
  let e : t'' ≅ t := (Pseudofunctor.yonedaEquiv.{1} (sliceExtension (prestableCurveStack n S))
    T).fullyFaithfulFunctor.preimageIso eT
  exact spaceRep_lfp_of_smoothAtlas p A' (t' := t'') e Q hQ R

end HodgeAtoms.Stack
