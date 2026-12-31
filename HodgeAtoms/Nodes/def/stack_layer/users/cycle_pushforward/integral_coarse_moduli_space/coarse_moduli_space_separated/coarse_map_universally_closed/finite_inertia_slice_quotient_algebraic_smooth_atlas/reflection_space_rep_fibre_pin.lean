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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_transport

/-!
# Normalization by an automorphism of `F`

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_equiv_normalized`:
let `z` be the point of the 2-fibre product over `π.U` extracted from the equivalence `E0`
over `B` itself whose point is the canonical point of `tcal` (obtained from `hlarge` at `B`),
and let `e'` at one test scheme `b` be extracted from an equivalence over a larger site `B'`
whose point agrees on objects with the canonical point. The two equivalences differ, over
`B`, by an automorphism of the restriction of `F`; by fullness of space restriction that
automorphism is induced by a unique automorphism `σ` of `F` over `T`. Reindexing `e'` by
`σ` aligns it with `z`: at a chart point the pullback of `e'(σ(x))` along `s` is isomorphic
to the pullback of `z` along `l`. No pin is claimed for `e'` itself: that is false, by the
summand-swap counterexample (the two summands over the terminal scheme, with `E'` swapping
them), where `σ` is exactly the swap.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Normalization: an extracted fibre functor, reindexed by the automorphism of `F`
comparing the two equivalences over `B`, is pinned to `z` at chart points. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePin
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (h𝒳 : 𝒳.X = W0)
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
    (hlarge : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p))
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
    (z : CategoricalPullback (p.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor)
    (hzsnd : z.snd =
      (show ULift.{u + 1} (Discrete (π.U ⟶ T))
        from ⟨⟨q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))⟩⟩))
    (hzform :
      HEq z.fst
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).y).fiber ∧
      HEq
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).iso.hom).fiber
        (z.iso.inv ≫
          (Cat.Hom.toNatIso
            (W0.toSchPseudofunctor.mapId (.mk (op π.U)))).inv.app
            ((p.app ⟨op π.U⟩).toFunctor.obj z.fst)))
    (b : Scheme.{u}ᵒᵖ)
    (e : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤
      CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (he : e.IsEquivalence)
    (hq : ∀ x : F.obj b, (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).snd =
      (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨q.app b x⟩⟩))
    (hform : ∃ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T) (hb : B'.Contains b.unop)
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
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p),
      ∀ x : F.obj b,
        HEq (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).y).fiber ∧
        HEq
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).iso.hom).fiber
          ((e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).iso.inv ≫
            (Cat.Hom.toNatIso
              (W0.toSchPseudofunctor.mapId (.mk b))).inv.app
              ((p.app ⟨b⟩).toFunctor.obj
                (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst))) :
    ∃ σ : F ≅ F, σ.hom ≫ q = q ∧
      ∀ (x : F.obj b) (V : Scheme.{u}) (s : V ⟶ b.unop) (l : V ⟶ π.U),
        F.map s.op x = π.a.app (op V) l →
          Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            (e.obj (show ULift.{u + 1} (Discrete (F.obj b))
              from ⟨⟨σ.hom.app b x⟩⟩)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z) := by
  obtain ⟨B', hSB', hBB', hT', hb, y', hy', hylink', hy'eq, E', hformx⟩ := hform
  obtain ⟨σ, hσq, hσinv, halign1⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigma
      W0 Ua p 𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 F hF q π hπ
      y0 hy0 hylink0 hy0eq E0 B' hSB' hBB' hT' y' hy' hylink' hy'eq E'
  refine ⟨σ, hσq, ?_⟩
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinTransport
      W0 Ua p 𝒳 h𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 y hy hylink G hG hequiv F hF q π hπ
      hiso hlarge y0 hy0 hylink0 hy0eq E0 z hzsnd hzform b e he hq B' hSB' hBB' hT' hb y' hy'
      hylink' hy'eq E' hformx σ hσq hσinv halign1
      (fun C hSC hB'C hTC yC hyC hylinkC hyCeq EC =>
        finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigma
          W0 Ua p 𝒳 pOver hlink B' hSB'
          (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hUa)
          T hT' t t𝒳 ht𝒳eq ht𝒳 F hF q π
          (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
          y' hy' hylink' hy'eq E' C hSC hB'C hTC yC hyC hylinkC hyCeq EC)

end HodgeAtoms.Stack
