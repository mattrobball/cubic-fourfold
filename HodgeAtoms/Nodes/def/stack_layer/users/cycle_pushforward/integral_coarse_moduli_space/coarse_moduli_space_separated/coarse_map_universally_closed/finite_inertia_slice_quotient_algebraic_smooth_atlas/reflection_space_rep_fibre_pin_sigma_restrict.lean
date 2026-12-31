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
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverDiagonalFunctoriality
import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_g
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_alignment
/-!
# Comparison automorphism aligning two canonical equivalences

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin`:
restrict the larger-site equivalence to the common small site `B` (full functor-level
equality after `toCatFiberedInGroupoidsToObj`, arrows included, from `hy'eq`/`hy0eq`),
compare it there with `E0`, and lift the resulting automorphism of the restriction of `F`
to `σ : F ≅ F` over `q` by `existsUnique_hom_of_spaceRestriction` at `B` (hom and inverse).
Alignment is stated on the components extracted by
`E.inv.functor.obj` at a point of `F`, read after `toCatFiberedInGroupoidsToObj`.
-/
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaRestrict
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy0 : y0 ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink0 : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y0.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (hy0eq : y0 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 =
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳)
    (E0 : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ typeToCat)).p)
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
      (hy'eq : y' ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳)
      (E' : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p)
    : ∃ g : (StacksBridge.spaceRestriction B T hT F q).toFunctor ≅
        (StacksBridge.spaceRestriction B T hT F q).toFunctor,
      (∀ (W : Scheme.{u}) (hWB : B.Contains W) (w : F.obj (op W)),
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)),
              Discrete.mk ⟨(g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)))) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)).2 rfl⟩⟩).y).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).y).fiber ∧
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)),
              Discrete.mk ⟨(g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)))) ((g.hom.app (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩).1)).2 rfl⟩⟩).iso.hom).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber) := by
  obtain ⟨g, I, hbase, hgf, hIy, hIiso⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaRestrictG
      W0 Ua p 𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 F hF q π hπ y0 hy0 hylink0
      hy0eq E0 B' hSB' hBB' hT' y' hy' hylink' hy'eq E'
  exact ⟨g, finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaRestrictAlignment
    W0 Ua p 𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 F hF q π hπ y0 hy0 hylink0
    hy0eq E0 B' hSB' hBB' hT' y' hy' hylink' hy'eq E' g I hbase hgf hIy hIiso⟩


end HodgeAtoms.Stack
