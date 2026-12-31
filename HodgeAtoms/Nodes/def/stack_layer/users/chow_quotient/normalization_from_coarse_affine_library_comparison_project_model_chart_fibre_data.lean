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
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Fibre data over the restricted site `B` from the chart hypothesis. The explicit global
hypotheses `h𝒳`/`hA` for `W` and `hSAlg`/`hAS` for `S` (global algebraicity plus a smooth
atlas, a `SpaceRep` of its self-2-fibre product, and an etale presentation, all contained in
`B`) are the data needed to form the associated algebraic stacks by `toAlgebraicStack`.
For the smooth chart `f` over `B` given by the étale atlas `p`, the canonical 2-fibre
product of `f` with `ν` and the chart hypothesis `hchart` produce a presheaf
`V : (BigFppfOver B (Spec K) hS)^op ⥤ Type u` on the restricted site `B` over `Spec K`, an
algebraic space, isomorphic over `B` to the normalization of `U`; transporting the resulting
equivalence over `B` along `e` and `hiso` and comparing 2-fibre products over `B` with the
project 2-fibre product gives, at every test object `T` of `BigFppfOver B (Spec K) hS`
(distinct from the integral closed substack `W`), an equivalence from the discrete category
on `V(T)` to the fibre over `T` of the restriction to `B` of the 2-fibre product
`S ×_W h_U` of `νproj : S ⟶ W` with `p : h_U ⟶ W`, natural in `T`, whose second component
is the normalization projection to `U`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data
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
      e.hom ≫ ν))
    (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶
      StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
    (hf : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS f) :
    ∃ (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
      (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
      (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
      (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
      (hpleft : pHom.left = p)
      (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T),
      (∀ T, (F T).IsEquivalence) ∧
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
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
                  (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))) ∧
      (∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))) := by
  obtain ⟨pHom, fB, eS, hpleft, hfBsm, hisoB⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_chart
      (Spec (CommRingCat.of K)) (W.W.toStackOver X) U p hpEt hpSurj bU hbU B hS h𝒳 hA hBU
  let P := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.twoFibreProductSquare
    B (Spec (CommRingCat.of K)) hS fB ν
  have hP : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isTwoFibreProduct_twoFibreProductSquare
      B (Spec (CommRingCat.of K)) hS fB ν
  obtain ⟨V, hV, eV, eIso, heq⟩ := hchart _ fB hfBsm P hP
  obtain ⟨E, hcompat⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_total_equiv
      K X W U bU B hS h𝒳 hA hBU 𝒳ν ν S hSAlg hAS νproj e hiso pHom fB eS hisoB
  obtain ⟨F, hF, hFsnd, hFnat⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction
      K X W U p bU B hS hBU hUfin 𝒳ν _ ν fB P S νproj pHom hpleft V hV eV eIso heq E eS hcompat
  exact ⟨V, hV, eIso, pHom, hpleft, F, hF, hFsnd, hFnat⟩

end HodgeAtoms.Stack.IntegralSubstack
