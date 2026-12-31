module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_enlargement_rep_iso_elements_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_enlargement_rep_iso_fibre_restrict
import StacksFrontier.CategoryTheory.FiberedInGroupoids.BasePullbackEquivalence
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceBaseChangeComposite


/-!
# Comparison over the smaller site for the enlargement of a representing space

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep`:
given representing algebraic spaces `G` over `B` and `G'` over `B'` for the 2-fibre products of
the restricted `pOver` with the points `y` and `y'` (both the restriction of `tcal`), the site
inclusion `K : B-site over T -> B'-site over T`, and the isomorphism over `B` of the restriction
of `F` with `G`, the restriction of `G'` along `K` is isomorphic over `B` to the restriction
of `F`. The proof restricts both fibre products to `B` (base pullback along `K`), identifies
the restricted fibre product over `B'` with the fibre product over `B` (the points agree on
objects, and are vertically isomorphic by cartesian lifts from the terminal object `id_T`),
and concludes by uniqueness of representing presheaves of sets over `B`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Comparison over the smaller site: the restriction of a representing space `G'` over `B'`
along the site inclusion `K` is isomorphic over `B` to the restriction of `F`, given that `G'`
represents the 2-fibre product over `B'`, `G` represents it over `B`, and the restriction of
`F` to `B` is isomorphic to `G`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep_iso"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso
    (Ua : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT : B.Contains T)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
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
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj T)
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
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (G' : (Stacks.AlgebraicGeometry.BigFppfOver B' T hT')ᵒᵖ ⥤ Type u)
    (hequiv' : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G' ⋙ typeToCat)).p))
    (K : Stacks.AlgebraicGeometry.BigFppfOver B T hT ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' T hT')
    (hKfull : K.Full) (hKfaithful : K.Faithful)
    (hKobj : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT, K.obj W =
      Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained
        hBB' W.left.property) W.hom.hom)
    (hKmap : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'), HEq (K.map f).left.hom f.left.hom) :
    Nonempty ((K.op ⋙ G') ≅ (StacksBridge.spaceRestriction B T hT F q).toFunctor) := by
  obtain ⟨e1⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso_fibreRestrict
    Ua 𝒳 pOver B hSB T hT t𝒳 ht𝒳 y hy hylink B' hSB' hBB' hT' y' hy' hylink'
    K hKfull hKfaithful hKobj hKmap
  obtain ⟨e2'⟩ := hequiv'
  have e2 := Stacks.CategoryTheory.BasedCategory.basePullbackEquivalenceOver
    (𝒵 := CategoryTheory.BasedCategory.ofFunctor
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))))
    (𝒵' := Stacks.CategoryTheory.presheafOfCategories (G' ⋙ CategoryTheory.typeToCat))
    K e2'
  obtain ⟨e3⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso_elementsPullback
    K G'
  obtain ⟨e0⟩ := hequiv
  have e1' : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
          y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection (K.op ⋙ G')) :=
    e1.trans (e2.trans e3.symm)
  exact ⟨(Stacks.CategoryTheory.PresheafOfCategories.isoOfEquivalenceOver e0 e1').symm.trans
    hiso.some.symm⟩

end HodgeAtoms.Stack
