module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_equivalence_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_flat_lfp_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_scheme_source_equivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Bootstrap04S6Carriers
import StacksFrontier.AlgebraicGeometry.Spaces.Descent.SpacesOverSpaces.CoproductUniformAtlasSite
import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
import StacksFrontier.AlgebraicGeometry.Stacks.FlatCoverAlgebraic
import StacksFrontier.AlgebraicGeometry.Stacks.PointsWithinOpenSubstack
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality

/-!
# The flat-cover bootstrap on a sufficiently large big fppf site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas` (Stacks Project, Criteria for
Algebraic Stacks, Theorem Tag 06DC (bootstrap)): packaging `W0` over the terminal scheme and
transporting the flat, locally finitely presented, surjective representable morphism
`a0 : h_U' ⟶ W0` to every sufficiently large big fppf site, where the library's
`AlgebraicGeometry.Stack.isAlgebraicStack_of_flatCover` applies.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Packaging and bootstrap (Stacks Tag 06DC) on a sufficiently large site: there is a big fppf
site `B0` containing the terminal scheme and `U'`, and `W0` packaged as a stack `𝒳` over the
terminal scheme with `𝒳.X = W0`, such that for every big fppf site `B` containing `B0`
(`AlgebraicGeometry.IsContained B0 B`) the restriction of `𝒳` to `B` is an algebraic stack in
the sense of StacksFrontier. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    ∃ (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u}))
      (𝒳 : StackOver (⊤_ Scheme.{u})) (_ : 𝒳.X = W0),
      B0.Contains U' ∧
      ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})),
        Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B →
        Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, u} B (⊤_ Scheme.{u}) hSB
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val := by
  classical
  have ha0' := (isRepresentableWith_iff a0).1 ha0
  obtain ⟨R0, _hR0flat⟩ := ha0'.2.2 U' a0
  obtain ⟨U0, aU0, haU0⟩ := R0.isAlgebraicSpace.exists_etaleAtlas
  let π0 : EtalePresentation R0.space := ⟨U0, aU0, haU0⟩
  let toBase : StackInGroupoids.Hom W0 (schemeStack (⊤_ Scheme.{u})) :=
    { app := fun T => Functor.toCatHom
        { obj := fun _ => (show ULift.{u + 1} (Discrete (T.as.unop ⟶ ⊤_ Scheme.{u}))
            from ⟨⟨terminal.from T.as.unop⟩⟩)
          map := fun {a b} _ => ⟨rfl⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      naturality := fun {T U} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun _ => eqToIso (by
          apply ULift.ext
          apply Discrete.ext
          exact terminal.hom_ext _ _))
        (fun _ => Discrete.hom_eq))
      naturality_naturality := fun _ => by ext x; exact Discrete.hom_eq
      naturality_id := fun _ => by ext x; exact Discrete.hom_eq
      naturality_comp := fun _ _ => by ext x; exact Discrete.hom_eq }
  let 𝒳 : StackOver (⊤_ Scheme.{u}) := ⟨W0, toBase⟩
  obtain ⟨κ0, hκ0gt, hκ0strong, hκ0cof, -⟩ :=
    Stacks.Cardinal.exists_isStrongPrelimit_gt_of_lt_cof
      (max (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) (Stacks.AlgebraicGeometry.Scheme.size (⊤_ Scheme.{u}))) Cardinal.aleph0
  have hκ0mem : ∀ X ∈ ({U', ⊤_ Scheme.{u}, π0.U} : Set Scheme.{u}), (Stacks.AlgebraicGeometry.Scheme.size X) < κ0 := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hκ0gt
    · exact (le_max_right _ _).trans_lt hκ0gt
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hκ0gt
  obtain ⟨B0, hB0cut, hB0mem⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_cutoff_eq κ0
    (((Stacks.AlgebraicGeometry.Scheme.aleph0_le_size _).trans (le_max_right _ _)).trans_lt hκ0gt)
    hκ0strong hκ0cof _ hκ0mem
  refine ⟨B0, hB0mem _ (by simp), 𝒳, rfl, hB0mem _ (by simp), ?_⟩
  intro B hSB hcont
  have hUB : B.Contains U' := Stacks.AlgebraicGeometry.largerContains hcont (hB0mem U' (by simp))
  have hπ0B : B.Contains π0.U := Stacks.AlgebraicGeometry.largerContains hcont (hB0mem π0.U (by simp))
  let a0Over : StackOver.Hom (schemeOverStack (Over.mk (terminal.from U'))) 𝒳 :=
    StackOver.Hom.mk' a0 (fun T x => terminal.hom_ext _ _)
  let 𝒳cfg := StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
    (schemeOverStack (Over.mk (terminal.from U')))
  let 𝒴cfg := StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳
  let Fmap := StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB a0Over
  have hstack : (Stacks.CategoryTheory.Functor.IsStack 𝒴cfg.val.p) (Stacks.AlgebraicGeometry.BigFppfOver.topology B (⊤_ Scheme.{u}) hSB) :=
    StacksBridge.isStack_toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳
  have hsource : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpace
      B (⊤_ Scheme.{u}) hSB 𝒳cfg := by
    obtain ⟨eq1⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_schemeSourceEquivalence
      B (⊤_ Scheme.{u}) hSB (G := Over.mk (terminal.from U')) hUB
    exact ⟨yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hUB (terminal.from U')),
      Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (⊤_ Scheme.{u}) hSB _,
      ⟨eq1.trans
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver _)⟩⟩
  have hF : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
      B (⊤_ Scheme.{u}) hSB Fmap.hom := by
    refine StacksBridge.isRepresentableByAlgebraicSpaces_toCatFiberedInGroupoidsMap
      B _ hSB a0Over ?_
    intro V y hy
    obtain ⟨R, hRflat⟩ := ha0'.2.2 V.left.obj y
    obtain ⟨π, hπB⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite
      U' W0 a0 R0 π0 B V.left.obj V.left.property y R hRflat (by
        have hmax : max (Stacks.AlgebraicGeometry.Scheme.size V.left.obj) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) < B.cutoff :=
          max_lt V.left.property (max_lt hUB hπ0B)
        exact B.cutoff_isStrongPrelimit
          (B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit hmax)))
    exact ⟨R, π, hπB⟩
  have hpflat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      a0Over.left := ha0
  have hpsurj : IsRepresentableWith (HoldsViaSome @Surjective) a0Over.left := ha0surj
  have key : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
      (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ 𝒴cfg.val.obj)
      (_hy : y ⋙ 𝒴cfg.val.p = Over.map U.hom),
      ∃ (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
        (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F),
        Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
          (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom) 𝒳cfg.val.p 𝒴cfg.val.p y
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor Fmap))
          (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p) ∧
        Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB
              U.hom).obj ⟨F, hF⟩)) ∧
        Stacks.AlgebraicGeometry.Space.flatProperty B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB
              U.hom).obj ⟨F, hF⟩)) ∧
        Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B (⊤_ Scheme.{u}) hSB U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj (⊤_ Scheme.{u}) U.left.property hSB
              U.hom).obj ⟨F, hF⟩)) := by
    intro U y hy
    obtain ⟨τ, hτ, R, hRflat, hRsurj, eqR⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_equivalenceOverPoint
        B (⊤_ Scheme.{u}) hSB a0Over hpflat hpsurj U y hy
    obtain ⟨π, hπB⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite
      U' W0 a0 R0 π0 B U.left.obj U.left.property τ R hRflat (by
        have hmax : max (Stacks.AlgebraicGeometry.Scheme.size U.left.obj) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) < B.cutoff :=
          max_lt U.left.property (max_lt hUB hπ0B)
        exact B.cutoff_isStrongPrelimit
          (B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit hmax)))
    have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
        (StacksBridge.spaceRestriction B U.left.obj U.left.property
          R.space R.toBase).toFunctor :=
      StacksBridge.isAlgebraicSpace_spaceRestriction B _ _ _ R.isAlgebraicSpace
        R.toBase π hπB
    refine ⟨_, hG, eqR, ?_, ?_, ?_⟩
    · exact StacksBridge.surjectiveMorphismProperty_spaceRestriction B _ hSB U
        R.space R.isAlgebraicSpace R.toBase hRsurj π hπB hG
    · exact (finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_flatLfpRestriction
        B _ hSB U R.space R.isAlgebraicSpace R.toBase hRflat π hπB hG).1
    · exact (finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_flatLfpRestriction
        B _ hSB U R.space R.isAlgebraicSpace R.toBase hRflat π hπB hG).2
  have hsurjRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty B (⊤_ Scheme.{u}) hSB
      (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB) Fmap hF :=
    Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing _ _ _ _ Fmap hF
      (fun U y hy => ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
        (key U y hy).choose_spec.choose_spec.1, (key U y hy).choose_spec.choose_spec.2.1⟩)
  have hflatRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
      B (⊤_ Scheme.{u}) hSB (Stacks.AlgebraicGeometry.Space.flatProperty B (⊤_ Scheme.{u}) hSB) Fmap hF :=
    Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing _ _ _ _ Fmap hF
      (fun U y hy => ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
        (key U y hy).choose_spec.choose_spec.1, (key U y hy).choose_spec.choose_spec.2.2.1⟩)
  have hlfpRel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty B (⊤_ Scheme.{u}) hSB
      (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B (⊤_ Scheme.{u}) hSB) Fmap hF :=
    Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing _ _ _ _ Fmap hF
      (fun U y hy => ⟨(key U y hy).choose, (key U y hy).choose_spec.choose,
        (key U y hy).choose_spec.choose_spec.1, (key U y hy).choose_spec.choose_spec.2.2.2⟩)
  exact Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_of_flatCover Fmap hstack hsource hF
    (fun V y hy G hG hEq => ⟨hsurjRel V y hy G hG hEq, hflatRel V y hy G hG hEq,
      hlfpRel V y hy G hG hEq⟩)

end HodgeAtoms.Stack
