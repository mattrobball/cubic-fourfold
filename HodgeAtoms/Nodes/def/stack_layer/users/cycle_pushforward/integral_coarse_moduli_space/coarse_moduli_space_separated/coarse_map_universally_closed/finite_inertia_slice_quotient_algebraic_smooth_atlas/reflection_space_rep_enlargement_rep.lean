module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_enlargement_rep_iso


/-!
# Step A of the enlargement: the representing space over B' and comparison over B

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement`:
apply the uniform hypothesis `hpres` at `B'` (`B0` contained in `B` contained in `B'`, `Ua`
contained in `B'`), giving a representing algebraic space `G'` over `T` on `B'` for the
restricted 2-fibre product over `B'` whose structural morphism to `T` is smooth, hence locally
of finite presentation. Over `B`, the restriction of `G'` represents the same restricted
2-fibre product as `G` (the point `y'` restricted to `B` agrees with `y` on objects, both being
the restriction of `tcal`, hence they are isomorphic over the base by uniqueness of cartesian
lifts), so it is isomorphic to `G`, hence to the restriction of `F` to `B`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Step A of the enlargement: a representing algebraic space `G'` over `T` on the larger site
`B'`, smooth (hence locally of finite presentation) over `T`, together with the site inclusion
functor `K` from the `B`-site over `T` to the `B'`-site over `T` and an isomorphism over `B`
between the restriction of `G'` along `K` and the restriction of `F` to `B`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p) (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B)
    (hpres : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUaB : B.Contains Ua)
      (hB0B' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B),
        ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
            B (⊤_ Scheme.{u}) hSB
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom),
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep ∧
          Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
              B (⊤_ Scheme.{u}) hSB
              (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB)
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
              hrep)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p))
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
    (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
    (hT' : B'.Contains T)
    (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
    (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
        (y'.obj W) =
      (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W) :
    ∃ (G' : (Stacks.AlgebraicGeometry.BigFppfOver B' T hT')ᵒᵖ ⥤ Type u)
        (K : Stacks.AlgebraicGeometry.BigFppfOver B T hT ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' T hT'),
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B' T hT' G' ∧
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
              (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
            y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ typeToCat)).p) ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T hT'
        (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT' G') ∧
      K.Full ∧ K.Faithful ∧
      (∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT, K.obj W =
        Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained
          hBB' W.left.property) W.hom.hom) ∧
      (∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'), HEq (K.map f).left.hom f.left.hom) ∧
      Nonempty ((K.op ⋙ G') ≅ (StacksBridge.spaceRestriction B T hT F q).toFunctor) := by
  have hB0B' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B' := by
    obtain ⟨h1, hc1⟩ := hB0B
    obtain ⟨h2, hc2⟩ := hBB'
    refine ⟨le_trans h1 h2, fun E hE => ?_⟩
    have hE2 := hc2 _ (hc1 E hE)
    exact hE2
  have hUa' : B'.Contains Ua :=
    Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hUa
  obtain ⟨hrep', -, hsmooth'⟩ := hpres B' hSB' hUa' hB0B'
  obtain ⟨G', hG', hequiv'⟩ := hrep'
    (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)) y' hy'
  have hsmooth := hsmooth'
    (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)) y' hy' G' hG' hequiv'
  have hlfp' : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' T hT'
      (Stacks.AlgebraicGeometry.Space.toYonedaId B' T hT' G') :=
    (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)) G' hG').mp
      (Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_isSmooth B' _ hSB' hsmooth)
  let K : Stacks.AlgebraicGeometry.BigFppfOver B T hT ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' T hT' :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' T hT
  have hKfull : K.Full := Stacks.AlgebraicGeometry.inclusionOver_full hBB' T hT
  have hKfaithful : K.Faithful := Stacks.AlgebraicGeometry.inclusionOver_faithful hBB' T hT
  have hKobj : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT, K.obj W =
      Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained
        hBB' W.left.property) W.hom.hom := fun W => rfl
  have hKmap : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'), HEq (K.map f).left.hom f.left.hom :=
    fun f => HEq.rfl
  refine ⟨G', K, hG', hequiv', hlfp', hKfull, hKfaithful, hKobj, hKmap, ?_⟩
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso
    Ua 𝒳 pOver B hSB T hT t𝒳 ht𝒳 y hy hylink G hequiv F q hiso B' hSB' hBB' hT' y' hy'
    hylink' G' hequiv' K hKfull hKfaithful hKobj hKmap

end HodgeAtoms.Stack
