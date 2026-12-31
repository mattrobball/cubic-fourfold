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
public import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_helpers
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

/-- Two objects of `ToBigFppfObj` with equal bases and heterogeneously equal fibres are equal. -/
private theorem sigmaRestrictAlignment_toBigFppfObj_ext {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {𝒳' : StackOver S} {a b : StacksBridge.ToBigFppfObj B S hS 𝒳'}
    (h1 : a.base = b.base) (h2 : HEq a.fiber b.fiber) : a = b := by
  rcases a with ⟨⟨ab, af⟩, ha⟩
  rcases b with ⟨⟨bb, bf⟩, hb⟩
  obtain rfl : ab = bb := h1
  obtain rfl : af = bf := eq_of_heq h2
  rfl

/-- If `k ≫ g = f ≫ m` with `k` and `m` of the form `eqToHom`, then the fibre components of the images of `f` and
`g` under a functor to `ToBigFppfObj` are heterogeneously equal. -/
private theorem sigmaRestrictAlignment_map_fiber_heq_of_conj {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} {𝒳' : StackOver S} {C : Type*} [Category C]
    (Φ : C ⥤ StacksBridge.ToBigFppfObj B S hS 𝒳') {A A' D D' : C}
    (f : A ⟶ D) (g : A' ⟶ D') (k : A ⟶ A') (m : D ⟶ D')
    (hk : ∃ e₁ : A = A', k = eqToHom e₁) (hm : ∃ e₂ : D = D', m = eqToHom e₂)
    (h : k ≫ g = f ≫ m) :
    HEq (Φ.map f).fiber (Φ.map g).fiber := by
  obtain ⟨e₁, rfl⟩ := hk
  obtain ⟨e₂, rfl⟩ := hm
  subst e₁
  subst e₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h
  rfl

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_alignment"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaRestrictAlignment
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
    (g : (StacksBridge.spaceRestriction B T hT F q).toFunctor ≅
        (StacksBridge.spaceRestriction B T hT F q).toFunctor)
      (I : Stacks.CategoryTheory.TwoFibreProductOver
          (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⥤
        Stacks.CategoryTheory.TwoFibreProductOver
          (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
    (hbase : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (E'.hom.functor.obj (I.obj (E0.inv.functor.obj
          ⟨X.unop, CategoryTheory.Discrete.mk x⟩))).base =
          (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop)
    (hgf : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (g.hom.app X x).1 =
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hbase X x)).1)
    (hIy : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y).fiber
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y).fiber)
    (hIiso : ∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
          (I.obj P).iso.hom).fiber
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom).fiber)
    : ∀ (W : Scheme.{u}) (hWB : B.Contains W) (w : F.obj (op W)),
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
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber := by
  intro W hWB w
  set X₀ : Stacks.AlgebraicGeometry.BigFppfOver B T hT := Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w) with hX₀def
  set xₑ : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj (op X₀) :=
    ⟨w, (StacksBridge.mem_spaceRestriction_iff B T hT F q (op X₀) w).2 rfl⟩ with hxₑdef
  set gw : F.obj (op W) := (g.hom.app (op X₀) xₑ).1 with hgwdef
  have hq : q.app (op W) gw = q.app (op W) w := by
    have hmem := (StacksBridge.mem_spaceRestriction_iff B T hT F q (op X₀) gw).mp
      (g.hom.app (op X₀) xₑ).2
    exact hmem
  have hS'base : (Stacks.AlgebraicGeometry.siteObject B' T hT'
        (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB)
        (q.app (op W) gw)) =
      (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X₀ := by
    rw [hX₀def]
    exact congrArg (Stacks.AlgebraicGeometry.siteObject B' T hT'
      (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB)) hq
  have hObj : (⟨Stacks.AlgebraicGeometry.siteObject B' T hT'
        (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB)
        (q.app (op W) gw),
      CategoryTheory.Discrete.mk ⟨gw,
        (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
          (op (Stacks.AlgebraicGeometry.siteObject B' T hT'
            (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB)
            (q.app (op W) gw))) gw).2 rfl⟩⟩ :
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙
          CategoryTheory.typeToCat)).obj) =
      E'.hom.functor.obj (I.obj (E0.inv.functor.obj
        ⟨X₀, CategoryTheory.Discrete.mk xₑ⟩)) := by
    apply Stacks.CategoryTheory.PresheafOfCategories.obj_eq_of_elementOf_eq
      (V := Stacks.AlgebraicGeometry.siteObject B' T hT'
        (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB)
        (q.app (op W) gw)) rfl ((hbase (op X₀) xₑ).trans hS'base.symm)
    apply Subtype.ext
    have hEq : ∀ {X : (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙
            CategoryTheory.typeToCat)).obj}
        {V₁ V₂ : Stacks.AlgebraicGeometry.BigFppfOver B' T hT'} (h₁ : X.base = V₁) (h₂ : X.base = V₂),
        HEq (Stacks.CategoryTheory.PresheafOfCategories.elementOf
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor h₁).1
        (Stacks.CategoryTheory.PresheafOfCategories.elementOf
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor h₂).1 := by
      intro X V₁ V₂ h₁ h₂
      cases h₁
      cases h₂
      exact HEq.rfl
    simp only [Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk]
    exact (hgf (op X₀) xₑ).trans (eq_of_heq (hEq _ _))
  rw [hObj]
  set P := E0.inv.functor.obj ⟨X₀, CategoryTheory.Discrete.mk xₑ⟩ with hPdef
  set ψ := E'.unitIso.inv.app (I.obj P) with hψdef
  obtain ⟨eψ, heψ⟩ := unitInv_fst E' (I.obj P)
  have ha_eq : ψ.a = eqToHom eψ.symm := heψ
  have hmap_eq : (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom).map ψ.a =
      eqToHom (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom).obj eψ.symm) := by
    rw [ha_eq]
    exact eqToHom_map _ _
  obtain ⟨h₁, hhbase⟩ : ∃ h : (E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).base =
        (I.obj P).base,
      ψ.hbase = eqToHom h := by
    use (E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).hx.symm.trans
      ((congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom).obj eψ.symm).trans (I.obj P).hx)
    rw [Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase_eq, hmap_eq]
    exact (congrArg (fun φ => eqToHom (E'.inv.functor.obj
        (E'.hom.functor.obj (I.obj P))).hx.symm ≫ φ)
      (eqToHom_trans (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom).obj eψ.symm) (I.obj P).hx)).trans
      (eqToHom_trans _ _)
  obtain ⟨h₂, hbmap⟩ : ∃ h : (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.obj
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y) =
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.obj ((I.obj P).y),
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.map ψ.b =
        eqToHom h := by
    haveI := ψ.hb
    use (CategoryTheory.IsHomLift.domain_eq
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b).trans
      (h₁.trans (CategoryTheory.IsHomLift.codomain_eq
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b).symm)
    have hfac := CategoryTheory.IsHomLift.fac'
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b
    rw [hfac]
    generalize CategoryTheory.IsHomLift.domain_eq
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b = d
    generalize CategoryTheory.IsHomLift.codomain_eq
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b = c
    rw [hhbase]
    exact (congrArg (fun φ => eqToHom d ≫ φ)
      (eqToHom_trans h₁ c.symm)).trans (eqToHom_trans _ _)
  obtain ⟨h₃, hφbase⟩ : ∃ h : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y)).base =
      ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        ((I.obj P).y)).base,
      ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map ψ.b).base =
        eqToHom h := by
    use (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB'
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y)).symm.trans
      (h₂.trans (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB'
        ((I.obj P).y)))
    rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base, hbmap]
    exact (congrArg (fun φ => eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj
        B' (⊤_ Scheme.{u}) hSB'
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y)).symm ≫ φ)
      (eqToHom_trans h₂ _)).trans (eqToHom_trans _ _)
  have hleft : ∀ {a b : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB'} (h : a = b),
      (eqToHom h).left.hom =
        eqToHom (congrArg (fun z : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => z.left.obj) h) := by
    intro a b h
    cases h
    rfl
  have hmapobj : ∀ {S₁ S₂ : Scheme.{u}} (k : S₁ = S₂)
      (z : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj
        (.mk (op S₂))),
      HEq (((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.map
          (eqToHom k).op.toLoc).toFunctor.obj z) z := by
    intro S₁ S₂ k z
    cases k
    exact HEq.rfl
  have hfibeq : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y)).fiber =
      (((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.map
          (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map ψ.b).base.left.hom).op.toLoc).toFunctor.obj
        (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj ((I.obj P).y)).fiber)) := by
    exact ULift.ext (congrArg CategoryTheory.Discrete.mk
      (CategoryTheory.Discrete.eq_of_hom
        (Pseudofunctor.CoGrothendieck.Hom.fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map ψ.b))))
  have hfib : HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y)).fiber
      ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        ((I.obj P).y)).fiber := by
    rw [hφbase, hleft] at hfibeq
    rw [hfibeq]
    exact hmapobj _ _
  constructor
  · exact hfib.trans (hIy P)
  · have hw : HEq (Pseudofunctor.CoGrothendieck.Hom.fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (y'.map ψ.a ≫ (I.obj P).iso.hom)))
        (Pseudofunctor.CoGrothendieck.Hom.fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).iso.hom ≫
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).map ψ.b))) :=
      ψ.w ▸ HEq.rfl
    clear hw
    have hobjS : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
          ((E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y) =
        (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj ((I.obj P).y) :=
      sigmaRestrictAlignment_toBigFppfObj_ext h₃ hfib
    have hyeq : (E'.inv.functor.obj (E'.hom.functor.obj (I.obj P))).y = (I.obj P).y := by
      have h := congrArg (StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
        (𝒳 := schemeOverStack (Over.mk (Limits.terminal.from Ua)))) hobjS
      rwa [StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj,
        StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj] at h
    have hb_eq : ψ.b = eqToHom hyeq := by
      apply (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map_injective
      rw [eqToHom_map]
      have hbase' : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map ψ.b).base =
          Pseudofunctor.CoGrothendieck.Hom.base (eqToHom (congrArg
            (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj hyeq)) := by
        rw [hφbase, StacksBridge.toBigFppfHom_eqToHom_base]
      refine StacksBridge.ToBigFppfHom.ext hbase' ?_
      first
        | exact CategoryTheory.Discrete.hom_eq
        | exact Subsingleton.elim _ _
    exact (sigmaRestrictAlignment_map_fiber_heq_of_conj
      (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳)
      _ _ _ _ ⟨_, by rw [ha_eq]; exact eqToHom_map _ _⟩
      ⟨_, by rw [hb_eq]; exact eqToHom_map _ _⟩ ψ.w).trans (hIiso P)

end HodgeAtoms.Stack
