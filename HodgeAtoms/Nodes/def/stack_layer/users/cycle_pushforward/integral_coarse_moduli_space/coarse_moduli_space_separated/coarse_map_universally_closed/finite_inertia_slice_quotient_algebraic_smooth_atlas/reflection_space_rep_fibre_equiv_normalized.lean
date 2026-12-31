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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_site_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.SiteEnlargement
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api

/-!
# The normalized fibre equivalence at one test scheme

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre`:
there is a point `z` of the 2-fibre product over the étale chart scheme `π.U`, and for every
test scheme `b` a representing equivalence over a larger big site containing `b`, corrected
so that it agrees at the étale chart points over `π.U` with the fixed equivalence on `B`
(transported along the isomorphism of the restriction of `F` with `G`), evaluates at the
site object of `x ∈ F(b)` over `q(x)` to a functor from the discrete category on `F(b)` to
the categorical pullback over `b`; it is an equivalence, its second component is `q(x)`, and
whenever `x` pulled back along `s : V -> b` is a chart point along `l : V -> π.U`, the
pullback of its value along `s` is isomorphic, in the 2-fibre product over `V`, to the
pullback of `z` along `l` (a native isomorphism, not a raw equality of comparison maps:
raw equality for every point `y'` fixed only on objects is false, by the `B(C2)`
conjugation counterexample). The uniqueness is read off at the atlas `π`, whose scheme
lies in `B`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Pointwise normalized fibre equivalence: there is a point `z` of the 2-fibre product over
`π.U`, and at each test scheme `b` a functor from the discrete category on `F(b)` to the
categorical pullback of `p` and `t` over `b` which is an equivalence, lies over `q`, and
whose pullback along any `s : V -> b` at a chart point is isomorphic to the pullback of `z`
along the corresponding `l : V -> π.U`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_equiv_normalized"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibreEquivNormalized
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0)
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
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p)) :
    ∃ z : CategoricalPullback (p.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor,
      ∀ b : Scheme.{u}ᵒᵖ, ∃ e : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤
        CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
      e.IsEquivalence ∧
      (∀ x : F.obj b, (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).snd =
        (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨q.app b x⟩⟩)) ∧
      ∀ (x : F.obj b) (V : Scheme.{u}) (s : V ⟶ b.unop) (l : V ⟶ π.U),
        F.map s.op x = π.a.app (op V) l →
          Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z) := by
  obtain ⟨yB, hyBcomp, hylinkB, hyBeq⟩ :=
    StacksBridge.exists_toCatFiberedInGroupoidsFunctor_obj_eq B (⊤_ Scheme.{u}) hSB 𝒳
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳)
  have hyB : yB ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom :=
    hyBcomp.trans (StacksBridge.mrPointFunctor_comp_proj B (⊤_ Scheme.{u}) hSB 𝒳 hT
      (Limits.terminal.from T) t𝒳 ht𝒳)
  obtain ⟨E0⟩ := hlarge B hSB
    (Stacks.AlgebraicGeometry.BigFppfSite.isContained_of_le le_rfl le_rfl) hT yB hyB hylinkB
  obtain ⟨e0, _he0eq, he0snd, he0form⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibreSiteEquiv
      W0 Ua p 𝒳 h𝒳 pOver hlink B hSB T hT t t𝒳 ht𝒳eq ht𝒳 yB hyB hylinkB F hF q
      (StacksBridge.spaceRestriction B T hT F q).toFunctor (Iso.refl _) E0 π.U hπ
  refine ⟨e0.obj (show ULift.{u + 1} (Discrete (F.obj (op π.U)))
    from ⟨⟨π.a.app (op π.U) (𝟙 π.U)⟩⟩), ?_⟩
  intro b
  obtain ⟨B', hBB', hSB', hB'⟩ :=
    Stacks.AlgebraicGeometry.BigFppfSite.exists_isContained_contains_base B hSB
      ({b.unop} : Set Scheme.{u})
  have hb : B'.Contains b.unop := hB' b.unop (by simp)
  have hT' : B'.Contains T := Stacks.AlgebraicGeometry.largerContains hBB' hT
  obtain ⟨y', hy'comp, hylink', hy'eq⟩ :=
    StacksBridge.exists_toCatFiberedInGroupoidsFunctor_obj_eq B' (⊤_ Scheme.{u}) hSB' 𝒳
      (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳)
  have hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom :=
    hy'comp.trans (StacksBridge.mrPointFunctor_comp_proj B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
      (Limits.terminal.from T) t𝒳 ht𝒳)
  obtain ⟨E'⟩ := hlarge B' hSB' hBB' hT' y' hy' hylink'
  obtain ⟨e', heeq, hesnd, heform⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibreSiteEquiv
      W0 Ua p 𝒳 h𝒳 pOver hlink B' hSB' T hT' t t𝒳 ht𝒳eq ht𝒳 y' hy' hylink' F hF q
      (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (Iso.refl _) E' b.unop hb
  obtain ⟨σ, hσq, hpin⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePin
    W0 Ua p 𝒳 h𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 y hy hylink G hG hequiv F hF q π
    hπ hiso hlarge yB hyB hylinkB hyBeq E0 _ (he0snd _) (he0form _) b e' heeq hesnd
    ⟨B', hSB', hBB', hT', hb, y', hy', hylink', hy'eq, E', fun x => heform x⟩
  let σf : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤ (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ :=
    ((Pseudofunctor.ofPresheafMap σ.hom).app ⟨b⟩).toFunctor
  let σfinv : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤ (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ :=
    ((Pseudofunctor.ofPresheafMap σ.inv).app ⟨b⟩).toFunctor
  have hσobj : ∀ a : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩, σfinv.obj (σf.obj a) = a := by
    intro a
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := F) b).injective
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    have h := congrArg (fun α : F ⟶ F => α.app b
      (Pseudofunctor.ofPresheaf.objEquiv (P := F) b a)) σ.hom_inv_id
    simpa using h
  have hσobj' : ∀ a : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩, σf.obj (σfinv.obj a) = a := by
    intro a
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := F) b).injective
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    have h := congrArg (fun α : F ⟶ F => α.app b
      (Pseudofunctor.ofPresheaf.objEquiv (P := F) b a)) σ.inv_hom_id
    simpa using h
  have hσeq : σf.IsEquivalence :=
    CategoryTheory.Functor.IsEquivalence.mk' σfinv
      (CategoryTheory.NatIso.ofComponents
        (fun a => CategoryTheory.eqToIso (hσobj a).symm)
        (fun {a a'} f => Subsingleton.elim _ _))
      (CategoryTheory.NatIso.ofComponents
        (fun a => CategoryTheory.eqToIso (hσobj' a))
        (fun {a a'} f => Subsingleton.elim _ _))
  have hσfst : ∀ x : F.obj b,
      σf.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩) =
        (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨σ.hom.app b x⟩⟩) := by
    intro x
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := F) b).injective
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj σ.hom _
  refine ⟨σf ⋙ e', ?_, ?_, ?_⟩
  · haveI := hσeq
    haveI := heeq
    infer_instance
  · intro x
    show (e'.obj (show ULift.{u + 1} (Discrete (F.obj b))
      from ⟨⟨σ.hom.app b x⟩⟩)).snd = _
    rw [hesnd (σ.hom.app b x)]
    have h := congrArg (fun α : F ⟶ yoneda.obj T => α.app b x) hσq
    simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.types_comp_apply] at h
    rw [h]
  · intro x V s l hchart
    show Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
      (e'.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨σ.hom.app b x⟩⟩)) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj
        (e0.obj (show ULift.{u + 1} (Discrete (F.obj (op π.U)))
          from ⟨⟨π.a.app (op π.U) (𝟙 π.U)⟩⟩)))
    exact hpin x V s l hchart

end HodgeAtoms.Stack
