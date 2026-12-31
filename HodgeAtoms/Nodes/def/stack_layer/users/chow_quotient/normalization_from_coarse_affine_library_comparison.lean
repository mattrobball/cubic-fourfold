module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreReduction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import StacksFrontier.AlgebraicGeometry.Stacks.PointsSurjective
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Comparison with the Stacks-library normalization (Stacks 0GMJ,
`AlgebraicGeometry.Stack.AlgebraicStacks.isIntegralHom_normalization_and_isTwoFibreProduct_normSpace`
and `AlgebraicGeometry.Stack.AlgebraicStacks.exists_isIntegralHom_and_isTwoFibreProduct_normSpace`):
for the algebraic stack associated to an integral closed substack `W` over `Spec K` by the stack
bridge, every integral 1-morphism of algebraic stacks whose 2-fibre products along smooth charts
are the scheme normalizations pulls back to a morphism of stacks over `Spec K` in the project
model, representable with finite scheme base changes, whose base change along the étale atlas
`p : h_U ⟶ W` is represented by the normalization scheme of `U`. The site `B` and the checkable
hypotheses on `W` and `U` are part of the comparison package. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison"]
theorem normalization_from_coarse_affine_library_comparison (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      (W.W.toStackOver X).str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
      (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
      (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
        (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
        B.Contains A.U ∧ B.Contains π.U)
      (h0 : Stacks.AlgebraicGeometry.Stack.HasPropertyOnSomeSchemeAtlas B (Spec (CommRingCat.of K)) hS
        (fun Y : Scheme.{u} => ∀ V : Y.Opens, IsCompact (V : Set Y) →
          (irreducibleComponents V).Finite)
        (StacksBridge.toAlgebraicStack B _ hS _ h𝒳 hA))
      (hBU : B.Contains U)
      (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite),
      ∀ (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
        (ν : 𝒳ν ⟶ StacksBridge.toAlgebraicStack B _ hS _ h𝒳 hA),
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsIntegralHom B _ hS ν →
        (∀ (Uo : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)
          (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS Uo ⟶
            StacksBridge.toAlgebraicStack B _ hS _ h𝒳 hA)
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
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Uo) P.fst.hom) →
        ∃ (S : StackOver (Spec (CommRingCat.of K)))
          (νproj : StackOver.Hom S (W.W.toStackOver X)),
          IsRepresentableWith
            (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
              MorphismProperty.map (@IsFinite.{u}) yoneda q') νproj.left ∧
          ∃ R : SpaceRep νproj.left p,
            Nonempty (Over.mk (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)) ≅ Over.mk R.toBase) := by
  -- The closed substack `W`, as a stack over `Spec K`, is Deligne--Mumford (hence algebraic).
  have h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X :=
    (closedSubstack_is_delignemumford X W).isAlgebraicStack
  -- The given étale atlas is a smooth atlas: étale maps are smooth.
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨hF, hG, hrep⟩ := hpEt
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hrep T t
    exact ⟨R, π, inferInstanceAs (Smooth (yoneda.preimage (π.a ≫ R.toBase)))⟩
  let A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor :=
    ⟨U, p, hpSmooth, hpSurj⟩
  obtain ⟨R, _hR⟩ := hpEt.2.2 U p
  obtain ⟨Uπ, aπ, hπ⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨Uπ, aπ, hπ⟩
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    {Spec (CommRingCat.of K), U, Uπ}
  have hS : B.Contains (Spec (CommRingCat.of K)) := hB _ (by simp)
  have hBU : B.Contains U := hB _ (by simp)
  have hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U :=
    ⟨A, R, π, hBU, hB Uπ (by simp)⟩
  have hUfin : ∀ V : U.Opens, IsCompact (V : Set U) →
      (irreducibleComponents V).Finite := by
    have hfin𝒲 : StackOver.IsFiniteType (W.W.toStackOver X) :=
      closedSubstack_is_finite_type X W
    obtain ⟨A1, -, hLFT1⟩ := hfin𝒲.exists_atlas
    have hLFTb : LocallyOfFiniteType bU := by
      have h := finite_type_atlas_lft_transfer (W.W.toStackOver X) h𝒳 A1 A hLFT1
      rw [hbU U (𝟙 U), CategoryTheory.Category.id_comp] at h
      exact h
    haveI : LocallyOfFiniteType bU := hLFTb
    exact Stacks.AlgebraicGeometry.finite_irreducibleComponents_isCompact_of_locallyOfFiniteType bU
  have h0 : Stacks.AlgebraicGeometry.Stack.HasPropertyOnSomeSchemeAtlas B (Spec (CommRingCat.of K)) hS
      (fun Y : Scheme.{u} => ∀ V : Y.Opens, IsCompact (V : Set Y) →
        (irreducibleComponents V).Finite)
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA) := by
    rw [StacksBridge.toAlgebraicStack_eq]
    obtain ⟨f₀, hrep, hsurjRel, hsmoothRel⟩ :=
      StacksBridge.exists_atlasPresentation B _ hS _ h𝒳 hA A hBU
    let fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU ((W.W.toStackOver X).atlasStr A)) ⟶
        ⟨StacksBridge.toCatFiberedInGroupoids B _ hS _,
          StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B _ hS _ h𝒳 hA⟩ :=
      Bicategory.InducedBicategory.mkHom
        (Bicategory.InducedBicategory.mkHom f₀)
    refine ⟨Stacks.AlgebraicGeometry.siteObject B _ hS hBU ((W.W.toStackOver X).atlasStr A), fB, ?_, ?_, ?_⟩
    · exact (Stacks.AlgebraicGeometry.Stack.pointsMap_surjective_iff_isRelativelySurjective.{u, u, u}
        B _ hS fB hrep).mpr
        (hsurjRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B _ hS _ fB.hom hrep)
    · exact Stacks.AlgebraicGeometry.Stack.isSmooth_of_isRelativelySmooth.{u, u} B _ hS fB
        ⟨hrep, hsmoothRel⟩
    · exact hUfin
  refine ⟨B, hS, h𝒳, hA, h0, hBU, hUfin, ?_⟩
  intro 𝒳ν ν hint hchart
  obtain ⟨S, hSAlg, hAS, νproj, e, hiso⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model
      K X W B hS h𝒳 hA 𝒳ν ν
  obtain ⟨R, hR⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart
      K X W U p hpEt hpSurj bU hbU B hS h𝒳 hA h0 hBU hUfin 𝒳ν ν hchart
      S hSAlg hAS νproj e hiso
  have hfin :=
    normalization_from_coarse_affine_library_comparison_project_model_finite
      K X W B hS h𝒳 hA 𝒳ν ν hint S hSAlg hAS νproj e hiso U p hpEt hpSurj hUfin R hR
  exact ⟨S, νproj, hfin, R, hR⟩

end HodgeAtoms.Stack.IntegralSubstack
