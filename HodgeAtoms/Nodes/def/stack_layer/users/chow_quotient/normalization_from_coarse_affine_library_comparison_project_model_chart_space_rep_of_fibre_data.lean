module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_forward
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Reflection from the big site to all schemes: fibre equivalences at every object of the
big site over `Spec K`, natural in the site object and compatible with the normalization
projection, for stacks `S` and `W` algebraic with presentations contained in `B`, extend to
a representation of `S ×_W h_U` by an algebraic space over all schemes, whose projection to
`U` is the normalization morphism of `U`. The extension is by descent along the atlases of
`S` and `W` contained in `B`: the forward functor is pullback of the universal object over
the normalization scheme, and the inverse and its compatibilities are glued from the fibre
equivalences over `B`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      (W.W.toStackOver X).str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (hFsnd : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U))
            ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans
              ((F T).obj (Discrete.mk v)).property).symm)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
              ((eIso.hom.app (op T) v) ≫
                Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
                  (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)))
    (hFnat : ∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))) :
    ∃ R : SpaceRep νproj.left p,
      Nonempty (Over.mk (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)) ≅ Over.mk R.toBase) := by
  obtain ⟨G, hGsnd, hGnat, hGobj⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_forward
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat
  have hEssSurj :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj
  have hFF :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_fully_faithful
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin S hSAlg hAS νproj V hV
      eIso pHom hpleft F hF hFsnd hFnat G hGsnd hGnat hGobj hEssSurj
  let R : SpaceRep νproj.left p := {
    space := yoneda.obj (Stacks.AlgebraicGeometry.Scheme.normalizationScheme U hUfin)
    isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj _
    equiv := G
    isEquivalence := fun b => {
      faithful := (hFF b).2
      full := (hFF b).1
      essSurj := hEssSurj b }
    naturality := fun {b b'} u => Classical.choice (hGnat u) }
  refine ⟨R, ⟨?_⟩⟩
  have htoBase : R.toBase = yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) := by
    ext b x
    change R.toBase.app b x = (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)).app b x
    refine (SpaceRep.toBase_app R b x).trans ?_
    exact (congrArg (fun z => CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj U) b z.snd) (SpaceRep.objOf_eq R x)).trans (hGsnd b x)
  rw [htoBase]

end HodgeAtoms.Stack.IntegralSubstack
