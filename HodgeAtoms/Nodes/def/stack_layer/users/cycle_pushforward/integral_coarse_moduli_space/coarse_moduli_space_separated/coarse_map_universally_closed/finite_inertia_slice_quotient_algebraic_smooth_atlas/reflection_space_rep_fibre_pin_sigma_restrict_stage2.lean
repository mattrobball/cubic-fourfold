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

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_stage2"]
theorem fibrePinSigmaRestrictGStage2
    (Ua : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT : B.Contains T)
    (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj T)
    (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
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
                                            (hI_x : ∀ P, (I.obj P).x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj P.x)
            (hI_fst : I ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)) =
      Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⋙
        Stacks.AlgebraicGeometry.inclusionOver hBB' T hT)
    (hθbase : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (E'.hom.functor.obj (I.obj (E0.inv.functor.obj
          ⟨X.unop, CategoryTheory.Discrete.mk x⟩))).base =
          (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop)
    (hIFF : I.FullyFaithful)
    (gHom : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
        (StacksBridge.spaceRestriction B T hT F q).toFunctor)
    (gInv : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
        (StacksBridge.spaceRestriction B T hT F q).toFunctor)
    (hgformula : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (gHom.app X x).1 =
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1)
    (gInvElem : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X)
    (hgInvElemEq : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        gInv.app X x = gInvElem X x)
    (hgInvElemProps : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        ∃ P, I.obj P = E'.inv.functor.obj
            ⟨(Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop, CategoryTheory.Discrete.mk
              ((fun (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ) (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X) => (Subtype.mk y.1 ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop)) y.1).mpr ((StacksBridge.mem_spaceRestriction_iff B T hT F q X y.1).mp y.2)) : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop))) : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ) (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X), (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop))) X x)⟩ ∧
          ∃ hPx : P.x = X.unop,
            gInvElem X x = Stacks.CategoryTheory.PresheafOfCategories.elementOf
              (StacksBridge.spaceRestriction B T hT F q).toFunctor
              ((Functor.congr_obj E0.hom.w P).trans hPx))
    : (gHom ≫ gInv = 𝟙 _) ∧ (gInv ≫ gHom = 𝟙 _) := by

  classical
  set inclSch : B.Schemes ⥤ B'.Schemes :=
    Stacks.AlgebraicGeometry.inclusion (Classical.choose hBB') with hinclSch
  set inclTop : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' _ hSB with hinclTop
  set inclT : Over (B.obj hT) ⥤ Over (B'.obj hT') :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' T hT with hinclT
  have hTop_post : inclTop = Over.post inclSch := rfl
  have hT_post : inclT = Over.post inclSch := rfl
  have hTF : inclT ⋙ Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom
      = Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom ⋙ inclTop := by
    rw [hT_post, hTop_post]
    rfl

  have hSchFF : inclSch.FullyFaithful := by
    refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
    · intro X Y g
      exact ObjectProperty.homMk g.hom
    · intro X Y g
      rfl
    · intro X Y f
      rfl
  have hTopFF : inclTop.FullyFaithful := by
    rw [hTop_post]
    exact Functor.FullyFaithful.over _ _ hSchFF
  have hTFF : inclT.FullyFaithful := by
    rw [hT_post]
    exact Functor.FullyFaithful.over _ _ hSchFF
  have hTopFull : inclTop.Full := hTopFF.full
  have hTopFaithful : inclTop.Faithful := hTopFF.faithful
  have hTFull : inclT.Full := hTFF.full
  have hTFaithful : inclT.Faithful := hTFF.faithful
  -- Verticality of unit/counit components over the base, for a general equivalence over a base.
  -- Verticality of unit/counit components over the base, for a general equivalence over a base.
  have unitHom_fst : ∀ {C 𝒮 𝒯 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝒮] [Category.{u} 𝒯]
      {p : 𝒮 ⥤ C} {q : 𝒯 ⥤ C} (E : Stacks.StacksRepresentableCFG.EquivalenceOver p q) (Z : 𝒮),
      ∃ e : p.obj Z = p.obj ((E.hom.functor ⋙ E.inv.functor).obj Z),
        p.map (E.unitIso.hom.app Z) = eqToHom e := by
    intro C 𝒮 𝒯 _ _ _ p q E Z
    refine ⟨Functor.congr_obj (show (𝟭 𝒮 ⋙ p) = ((E.hom.functor ⋙ E.inv.functor) ⋙ p) from by
      rw [Functor.id_comp, Functor.assoc, E.inv.w, E.hom.w]) Z, ?_⟩
    have h := NatTrans.congr_app E.unit_over Z
    simpa using h
  have unitInv_fst : ∀ {C 𝒮 𝒯 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝒮] [Category.{u} 𝒯]
      {p : 𝒮 ⥤ C} {q : 𝒯 ⥤ C} (E : Stacks.StacksRepresentableCFG.EquivalenceOver p q) (Z : 𝒮),
      ∃ e : p.obj Z = p.obj ((E.hom.functor ⋙ E.inv.functor).obj Z),
        p.map (E.unitIso.inv.app Z) = eqToHom e.symm := by
    intro C 𝒮 𝒯 _ _ _ p q E Z
    obtain ⟨e, he⟩ := unitHom_fst E Z
    refine ⟨e, ?_⟩
    have hcomp : eqToHom e ≫ p.map (E.unitIso.inv.app Z) = 𝟙 _ := by
      rw [← he, ← Functor.map_comp]
      have h := NatTrans.congr_app E.unitIso.hom_inv_id Z
      simp only [NatTrans.comp_app, NatTrans.id_app] at h
      rw [h]
      exact p.map_id _
    calc p.map (E.unitIso.inv.app Z) = 𝟙 _ ≫ p.map (E.unitIso.inv.app Z) :=
          (Category.id_comp _).symm
      _ = (eqToHom e.symm ≫ eqToHom e) ≫ p.map (E.unitIso.inv.app Z) := by
          rw [eqToHom_trans, proof_irrel (e.symm.trans e) rfl, eqToHom_refl]
      _ = eqToHom e.symm ≫ (eqToHom e ≫ p.map (E.unitIso.inv.app Z)) := Category.assoc _ _ _
      _ = eqToHom e.symm := by rw [hcomp, Category.comp_id]
  have counitHom_fst : ∀ {C 𝒮 𝒯 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝒮] [Category.{u} 𝒯]
      {p : 𝒮 ⥤ C} {q : 𝒯 ⥤ C} (E : Stacks.StacksRepresentableCFG.EquivalenceOver p q) (T : 𝒯),
      ∃ e : q.obj ((E.inv.functor ⋙ E.hom.functor).obj T) = q.obj T,
        q.map (E.counitIso.hom.app T) = eqToHom e := by
    intro C 𝒮 𝒯 _ _ _ p q E T
    refine ⟨Functor.congr_obj (show ((E.inv.functor ⋙ E.hom.functor) ⋙ q) = (𝟭 𝒯 ⋙ q) from by
      rw [Functor.assoc, E.hom.w, E.inv.w, Functor.id_comp]) T, ?_⟩
    have h := NatTrans.congr_app E.counit_over T
    simpa using h
  -- The `B'`-element named by a `B`-element at the included base.
  have eqToHom_heq3 : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ X₂ Y₁ Y₂ : C} (eX : X₁ = X₂)
      (eY : Y₁ = Y₂) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂), HEq (eqToHom e₁) (eqToHom e₂) := by
    intro C _ X₁ X₂ Y₁ Y₂ eX eY e₁ e₂
    cases eX
    cases eY
    cases e₁
    cases e₂
    exact HEq.rfl
  -- Heterogeneous-equality helpers for the fibre computations below.
  have eqToHom_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (e : X = Y),
      HEq (eqToHom e) (𝟙 Y) := by
    intro C _ X Y e
    cases e
    exact HEq.rfl

  have fiber_eqToHom_comp_heq : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (h : x = y) (φ : y ⟶ z),
      HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (eqToHom h ≫ φ))
        (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
    intro 𝒴 B₀ hS x y z h φ
    cases h
    rw [eqToHom_refl, Category.id_comp]
  have fiber_comp_eqToHom_heq : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (φ : x ⟶ y) (h : y = z),
      HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (φ ≫ eqToHom h))
        (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
    intro 𝒴 B₀ hS x y z φ h
    cases h
    rw [eqToHom_refl, Category.comp_id]
  set θ := E0.inv.functor ⋙ I ⋙ E'.hom.functor with hθdef
  have hθobj : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      θ.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩ =
        ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x))⟩ :=
    fun X x => Stacks.CategoryTheory.PresheafOfCategories.obj_eq_of_elementOf_eq (hθbase X x) rfl rfl
  set hinclElem : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op (inclT.obj X.unop)) :=
    fun X y => ((Subtype.mk y.1 ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op (inclT.obj X.unop)) y.1).mpr
      ((StacksBridge.mem_spaceRestriction_iff B T hT F q X y.1).mp y.2))) : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op (inclT.obj X.unop))) with hinclElemDef
  have hE0invx : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩).x = X.unop :=
    fun X x => Functor.congr_obj E0.inv.w ⟨X.unop, CategoryTheory.Discrete.mk x⟩
  -- First inverse identity: `gInvElem` after `gHom` is the identity, by the unit of `E'`
  -- at `I (E0.inv x)` and the counit of `E0`, transported through lift-back.
  have identityA : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      gInvElem X (gHom.app X x) = x := by
    intro X x
    obtain ⟨P, hIP, hPx, hElem⟩ := hgInvElemProps X (gHom.app X x)
    have hsubEq : hinclElem X (gHom.app X x) =
        Stacks.CategoryTheory.PresheafOfCategories.elementOf
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x) :=
      Subtype.ext (hgformula X x)
    have hObjEq : (⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X (gHom.app X x))⟩ :
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj) =
        E'.hom.functor.obj (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩)) :=
      (congrArg (fun e => (⟨inclT.obj X.unop, CategoryTheory.Discrete.mk e⟩ :
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)) hsubEq).trans
        (hθobj X x).symm
    have hObjEq' : E'.inv.functor.obj
          ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X (gHom.app X x))⟩ =
        E'.inv.functor.obj (E'.hom.functor.obj
          (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩))) :=
      congrArg E'.inv.functor.obj hObjEq
    set ξ' : I.obj P ≅ I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩) :=
      (eqToIso hIP).trans ((eqToIso hObjEq').trans ((E'.unitIso.symm).app _)) with hξ'def
    set ξ := hIFF.preimageIso ξ' with hξdef
    have hξI : I.mapIso ξ = ξ' := by
      apply Iso.ext
      simp only [hξdef, Functor.mapIso_hom, Functor.FullyFaithful.preimageIso_hom]
      exact hIFF.map_preimage ξ'.hom
    obtain ⟨eu, heu⟩ := unitInv_fst E' (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩))
    obtain ⟨ec, hec⟩ := counitHom_fst E0 ⟨X.unop, CategoryTheory.Discrete.mk x⟩
    have hec' : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B T hT F q).toFunctor).map
        (E0.counitIso.hom.app ⟨X.unop, CategoryTheory.Discrete.mk x⟩) = eqToHom ec := hec
    have hec' : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B T hT F q).toFunctor).map
        (E0.counitIso.hom.app ⟨X.unop, CategoryTheory.Discrete.mk x⟩) = eqToHom ec := hec
    have hfstξ : (Stacks.CategoryTheory.TwoFibreProductOver.fst
          (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).map ξ.hom
        = eqToHom hPx ≫ 𝟙 X.unop ≫ eqToHom (hE0invx X x).symm := by
      apply hTFF.faithful.map_injective
      have hb1 : HEq ((Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).map (I.map ξ.hom))
          (inclT.map ((Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).map ξ.hom)) := by
        rw [← Functor.comp_map, Functor.congr_hom hI_fst ξ.hom]
        exact (heq_comp (Functor.congr_obj hI_fst _) rfl (Functor.congr_obj hI_fst _) (eqToHom_heq _)
          (heq_comp rfl rfl (Functor.congr_obj hI_fst _) HEq.rfl
            (eqToHom_heq3 rfl (Functor.congr_obj hI_fst _) _ rfl))).trans (heq_of_eq (by erw [CategoryTheory.Functor.comp_map, Stacks.CategoryTheory.TwoFibreProductOver.fst_map, Category.id_comp, Category.comp_id]))
      obtain ⟨A', hfstψ⟩ : ∃ A' : (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj (I.obj P) =
          (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj
            (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩)),
          (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).map
            (I.map ξ.hom) = eqToHom A' := by
        refine ⟨((congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj hIP).trans ((congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj hObjEq').trans eu.symm)), ?_⟩
        have hξhom : I.map ξ.hom = ξ'.hom := by rw [← Functor.mapIso_hom, hξI]
        rw [hξhom, hξ'def]
        rw [map_eqToIso_trans_hom, map_eqToIso_trans_hom, (show ((E'.unitIso.symm).app (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩))).hom = E'.unitIso.inv.app (I.obj (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩)) from rfl), heu]
        exact eqToHom_comp3_merge _ _ _
      have hRHS : inclT.map (eqToHom hPx ≫ 𝟙 X.unop ≫ eqToHom (hE0invx X x).symm) =
          eqToHom (congrArg inclT.obj (hPx.trans (hE0invx X x).symm)) := by
        rw [proof_irrel (congrArg inclT.obj (hPx.trans (hE0invx X x).symm))
          ((congrArg inclT.obj hPx).trans (congrArg inclT.obj (hE0invx X x).symm))]
        simp only [Functor.map_comp, eqToHom_map, Functor.map_id, Category.id_comp, Category.comp_id,
          eqToHom_trans]
      refine eq_of_heq ?_
      exact hb1.symm.trans ((heq_of_eq hfstψ).trans
        ((eqToHom_heq3 (hI_x P) (hI_x _) A' _).trans (heq_of_eq hRHS.symm)))
    have huA : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B T hT F q).toFunctor).IsHomLift (𝟙 X.unop)
        (((E0.hom.functor.mapIso ξ).trans (E0.counitIso.app
          ⟨X.unop, CategoryTheory.Discrete.mk x⟩)).hom) := by
      refine IsHomLift.of_fac' _ (𝟙 X.unop) _ ((Functor.congr_obj E0.hom.w P).trans hPx) rfl ?_
      rw [Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, ← Functor.comp_map,
        Functor.congr_hom E0.hom.w ξ.hom, hfstξ,
        show ((E0.counitIso.app ⟨X.unop, CategoryTheory.Discrete.mk x⟩).hom) =
          E0.counitIso.hom.app ⟨X.unop, CategoryTheory.Discrete.mk x⟩ from rfl, hec']
      exact (eqToHom_comp_congr5 _ _ _ _ _ _ _ _ _ _).trans
        ((eqToHom_merge_id (Functor.congr_obj E0.hom.w P) hPx (Eq.symm (hE0invx X x)) (Eq.symm (Functor.congr_obj E0.hom.w (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩))) ec).trans (eqToHom_trans_id _ _))
    have hnatA := Stacks.CategoryTheory.PresheafOfCategories.elementOf_eq_map
      ((Functor.congr_obj E0.hom.w P).trans hPx) rfl (𝟙 X.unop)
      (((E0.hom.functor.mapIso ξ).trans (E0.counitIso.app
        ⟨X.unop, CategoryTheory.Discrete.mk x⟩)).hom) huA
    have hmapid : (StacksBridge.spaceRestriction B T hT F q).toFunctor.map (𝟙 X.unop).op x = x := by
      rw [show (𝟙 X.unop).op = 𝟙 (op X.unop) from rfl]
      simp
    rw [hElem]
    simpa only [Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk, hmapid] using hnatA
  -- Second inverse identity: `gHom` after `gInvElem` is the identity, by the unit of `E0`
  -- at the lift-back and the counit of `E'`.
  have identityB : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      gHom.app X (gInvElem X y) = y := by
    intro X y
    obtain ⟨P, hIP, hPx, hElem⟩ := hgInvElemProps X y
    have hObjEqB : E0.hom.functor.obj P =
        ⟨X.unop, CategoryTheory.Discrete.mk (gInvElem X y)⟩ :=
      Stacks.CategoryTheory.PresheafOfCategories.obj_eq_of_elementOf_eq
        ((Functor.congr_obj E0.hom.w P).trans hPx) rfl hElem.symm
    set ξP : P ≅ E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk (gInvElem X y)⟩ :=
      (E0.unitIso.app P).trans (eqToIso (congrArg E0.inv.functor.obj hObjEqB)) with hξPdef
    set ξelem' : θ.obj ⟨X.unop, CategoryTheory.Discrete.mk (gInvElem X y)⟩ ≅
        ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X y)⟩ :=
      ((E'.hom.functor.mapIso (I.mapIso ξP)).symm.trans
        (eqToIso (congrArg E'.hom.functor.obj hIP))).trans
        (E'.counitIso.app _) with hξelem'def
    obtain ⟨eu0, heu0⟩ := unitInv_fst E0 P
    obtain ⟨ec', hec'⟩ := counitHom_fst E' ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X y)⟩
    have hec'' : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).map
        (E'.counitIso.hom.app ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X y)⟩) = eqToHom ec' := hec'
    have hec'' : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).map
        (E'.counitIso.hom.app ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X y)⟩) = eqToHom ec' := hec'
    have hξPinv : (Stacks.CategoryTheory.TwoFibreProductOver.fst
          (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).map ξP.inv
        = eqToHom (congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).obj
            (show E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk (gInvElem X y)⟩ = E0.inv.functor.obj (E0.hom.functor.obj P) from (congrArg E0.inv.functor.obj hObjEqB).symm)) ≫ eqToHom eu0.symm := by
      rw [hξPdef]
      simp only [Iso.trans_inv, (show (eqToIso (congrArg E0.inv.functor.obj hObjEqB)).inv = eqToHom (congrArg E0.inv.functor.obj hObjEqB).symm from rfl), Functor.map_comp, eqToHom_map,
        show (E0.unitIso.app P).inv = E0.unitIso.inv.app P from rfl, heu0]
    have huB : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).IsHomLift (𝟙 (inclT.obj X.unop))
        ξelem'.hom := by
      refine IsHomLift.of_fac' _ (𝟙 (inclT.obj X.unop)) ξelem'.hom (hθbase X (gInvElem X y)) rfl ?_
      show (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).map
          (E'.hom.functor.map (I.map ξP.inv) ≫ eqToHom (congrArg E'.hom.functor.obj hIP) ≫
            E'.counitIso.hom.app ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X y)⟩) =
        eqToHom (hθbase X (gInvElem X y)) ≫ 𝟙 (inclT.obj X.unop) ≫ eqToHom (rfl).symm
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map,
        ← Functor.comp_map, Functor.congr_hom E'.hom.w (I.map ξP.inv),
        ← Functor.comp_map, Functor.congr_hom hI_fst ξP.inv]
      erw [Functor.comp_map]
      rw [hξPinv, hec'']
      repeat rw [Category.assoc]
      rw [Functor.map_comp]
      repeat rw [eqToHom_map]
      erw [Category.id_comp]
      repeat rw [← Category.assoc]
      repeat rw [eqToHom_trans]
      exact (congrArg eqToHom (proof_irrel _ _)).trans (eqToHom_trans _ _).symm
    have hnatB := Stacks.CategoryTheory.PresheafOfCategories.elementOf_eq_map
      (hθbase X (gInvElem X y)) rfl (𝟙 (inclT.obj X.unop)) ξelem'.hom huB
    have hmapidB : ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor.map
        (𝟙 (inclT.obj X.unop)).op (hinclElem X y)).1 = y.1 := by
      simp [hinclElemDef]
    apply Subtype.ext
    rw [hgformula X (gInvElem X y)]
    have h2 := congrArg Subtype.val hnatB
    simp only [Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk, hmapidB] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · ext X x
    show gInv.app X (gHom.app X x) = x
    rw [hgInvElemEq X (gHom.app X x)]
    exact identityA X x
  · ext X x
    show gHom.app X (gInv.app X x) = x
    rw [hgInvElemEq X x]
    exact identityB X x

end HodgeAtoms.Stack