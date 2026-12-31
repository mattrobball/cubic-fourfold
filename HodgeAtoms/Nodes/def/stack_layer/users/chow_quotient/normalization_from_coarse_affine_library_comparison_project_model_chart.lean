module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_smooth_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The base change of the project model morphism along the étale atlas `p : h_U ⟶ W` is the
normalization of `U`: if `νproj` restricts over `B` to `ν` transported along the equivalence
`e`, and the 2-fibre products of `ν` along smooth charts are the scheme normalizations of the
charts, then applying that chart property to the chart given by `p` and comparing 2-fibre
products over `B` with representations over all schemes gives a representation of
`S ×_W h_U` whose projection to `U` is the normalization morphism of `U`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart (K : Type u)
    [Field K]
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
    (h0 : Stacks.AlgebraicGeometry.Stack.HasPropertyOnSomeSchemeAtlas B (Spec (CommRingCat.of K)) hS
      (fun Y : Scheme.{u} => ∀ V : Y.Opens, IsCompact (V : Set Y) →
        (irreducibleComponents V).Finite)
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
    (hchart : ∀ (Uo : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
      (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS Uo ⟶
        StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
      (hf : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS f)
      (P : Stacks.CategoryTheory.Bicategory.TwoCommSq f ν) (_ : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P),
      ∃ (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
        (_ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
        (eV : Stacks.StacksRepresentableCFG.EquivalenceOver P.pt.val.val.p
          (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p)
        (e : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS Uo
          ((Stacks.AlgebraicGeometry.Stack.exists_smooth_atlas_iff_forall_smooth_chart
            B _ hS _).1 h0 Uo f hf))),
        e.hom ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS Uo
            ((Stacks.AlgebraicGeometry.Stack.exists_smooth_atlas_iff_forall_smooth_chart
              B _ hS _).1 h0 Uo f hf)) =
          Stacks.AlgebraicGeometry.Stack.representingMap B _ hS P.pt.val
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS Uo).val V (yoneda.obj Uo) eV
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Uo) P.fst.hom)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (e : Bicategory.Equivalence
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) 𝒳ν)
    (hiso : Nonempty (StacksBridge.toAlgebraicStackMap.{u, u} B _ hS hSAlg hAS h𝒳 hA νproj ≅
      e.hom ≫ ν)) :
    ∃ R : SpaceRep νproj.left p,
      Nonempty (Over.mk (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)) ≅ Over.mk R.toBase) := by
  obtain ⟨_pHom, f, _, hf⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_smooth_chart
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU
  obtain ⟨V, hV, eIso, pHom, hpleft, F, hF, hFsnd, hFnat⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA h0 hBU hUfin 𝒳ν ν hchart
      S hSAlg hAS νproj e hiso f hf
  exact normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data
    K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU hUfin
    S hSAlg hAS νproj V hV eIso pHom hpleft F hF hFsnd hFnat

end HodgeAtoms.Stack.IntegralSubstack
