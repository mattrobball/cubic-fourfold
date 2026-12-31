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

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_stage1"]
theorem fibrePinSigmaRestrictGStage1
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
    (hlift : ∀ (V : Over (B.obj hT)) (Q : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))),
      Q.x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj V → ∃ P, I.obj P = Q ∧ P.x = V)
    (hIFF : I.FullyFaithful)
    : ∃ gHom : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
        (StacksBridge.spaceRestriction B T hT F q).toFunctor,
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
          (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
          (gHom.app X x).1 =
            (Stacks.CategoryTheory.PresheafOfCategories.elementOf
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1) ∧
      ∃ gInv : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
          (StacksBridge.spaceRestriction B T hT F q).toFunctor,
        ∃ gInvElem : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
            (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
            (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X,
          (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
              (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
              gInv.app X x = gInvElem X x) ∧
          ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
              (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
            ∃ P, I.obj P = E'.inv.functor.obj
                ⟨(Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop, CategoryTheory.Discrete.mk
                  ((fun (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ) (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X) => (Subtype.mk y.1 ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop)) y.1).mpr ((StacksBridge.mem_spaceRestriction_iff B T hT F q X y.1).mp y.2)) : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop))) : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ) (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X), (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op ((Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop))) X x)⟩ ∧
              ∃ hPx : P.x = X.unop,
                gInvElem X x = Stacks.CategoryTheory.PresheafOfCategories.elementOf
                  (StacksBridge.spaceRestriction B T hT F q).toFunctor
                  ((Functor.congr_obj E0.hom.w P).trans hPx) := by
  classical
  have transfer : ∀ {C C' A A' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
      [Category.{u} A] [Category.{u} A'] {p : A ⥤ C} {p' : A' ⥤ C'} {F : A ⥤ A'} {G : C ⥤ C'}
      (hFG : F ⋙ p' = p ⋙ G) {R S : C} {a b : A} (f : R ⟶ S) (φ : a ⟶ b),
      p.IsHomLift f φ → p'.IsHomLift (G.map f) (F.map φ) := by
    intro C C' A A' _ _ _ _ p p' F G hFG R S a b f φ hφ
    have hs : ∀ {X Y Z : C'} (e1 : X = Y) (e2 : Y = Z),
        eqToHom (e1.trans e2).symm = eqToHom e2.symm ≫ eqToHom e1.symm := by
      intro X Y Z e1 e2
      cases e1
      cases e2
      simp
    refine IsHomLift.of_fac' p' (G.map f) (F.map φ)
      ((Functor.congr_obj hFG a).trans (congrArg G.obj (IsHomLift.domain_eq p f φ)))
      ((Functor.congr_obj hFG b).trans (congrArg G.obj (IsHomLift.codomain_eq p f φ))) ?_
    rw [← Functor.comp_map, Functor.congr_hom hFG φ]
    simp only [Functor.comp_map, IsHomLift.fac' p f φ, Functor.map_comp, Functor.map_id,
      eqToHom_map, eqToHom_trans, eqToHom_trans_assoc, hs, Category.assoc]
  -- The inclusions of the two big sites and of their slices.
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
  set θ := E0.inv.functor ⋙ I ⋙ E'.hom.functor with hθdef
  have hθ : θ ⋙ Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor =
      Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
        (StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ inclT := by
    calc θ ⋙ Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor
        = E0.inv.functor ⋙ I ⋙ (E'.hom.functor ⋙
            Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor) := by
          rw [hθdef]; simp only [CategoryTheory.Functor.assoc]
      _ = E0.inv.functor ⋙ I ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)) := by
          rw [E'.hom.w]
      _ = E0.inv.functor ⋙ (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⋙ inclT) := by
          exact congrArg (fun F => E0.inv.functor ⋙ F) hI_fst
      _ = (E0.inv.functor ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))) ⋙ inclT :=
          (CategoryTheory.Functor.assoc _ _ _).symm
      _ = Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
            (StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ inclT := by
          rw [E0.inv.w]
  set gHom : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
      (StacksBridge.spaceRestriction B T hT F q).toFunctor := {
    app := fun X => ↾fun x => (Subtype.mk (Stacks.CategoryTheory.PresheafOfCategories.elementOf
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1
      ((StacksBridge.mem_spaceRestriction_iff B T hT F q X
        (Stacks.CategoryTheory.PresheafOfCategories.elementOf
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1).mpr
        ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op (inclT.obj X.unop))
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1).mp
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).2)) :
      (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X)
    naturality := by
      intro X Y f
      ext x
      apply Subtype.ext
      have hu0 : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
          (StacksBridge.spaceRestriction B T hT F q).toFunctor).IsHomLift f.unop
          (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x) := by
        have hmap : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
            (StacksBridge.spaceRestriction B T hT F q).toFunctor).map
            (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x) = f.unop := rfl
        rw [← hmap]
        exact IsHomLift.map _ _
      haveI := hu0
      have hu : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
          (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).IsHomLift (inclT.map f.unop)
          (θ.map (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x)) :=
        transfer hθ f.unop (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x) hu0
      have hnat := Stacks.CategoryTheory.PresheafOfCategories.elementOf_eq_map
        (hθbase Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)) (hθbase X x)
        (inclT.map f.unop) (θ.map (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x)) hu
      have h2 := congrArg Subtype.val hnat
      show (Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B' T hT' F q).toFunctor
            (hθbase Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))).1
          = (((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f)
            ⟨(Stacks.CategoryTheory.PresheafOfCategories.elementOf
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1,
              ((StacksBridge.mem_spaceRestriction_iff B T hT F q X
                (Stacks.CategoryTheory.PresheafOfCategories.elementOf
                  (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1).mpr
                ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op (inclT.obj X.unop))
                  (Stacks.CategoryTheory.PresheafOfCategories.elementOf
                    (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1).mp
                  (Stacks.CategoryTheory.PresheafOfCategories.elementOf
                    (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).2))⟩).1
      exact h2 } with hgHomDef
  set hinclElem : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (y : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op (inclT.obj X.unop)) :=
    fun X y => ((Subtype.mk y.1 ((StacksBridge.mem_spaceRestriction_iff B' T hT' F q (op (inclT.obj X.unop)) y.1).mpr
      ((StacksBridge.mem_spaceRestriction_iff B T hT F q X y.1).mp y.2))) : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.obj (op (inclT.obj X.unop))) with hinclElemDef
  have hgHom_val : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (gHom.app X x).1 = (Stacks.CategoryTheory.PresheafOfCategories.elementOf
        (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hθbase X x)).1 :=
    fun X x => rfl
  have hE0invx : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (E0.inv.functor.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩).x = X.unop :=
    fun X x => Functor.congr_obj E0.inv.w ⟨X.unop, CategoryTheory.Discrete.mk x⟩
  set hEhomx : ∀ P, (E0.hom.functor.obj P).base = P.x :=
    fun P => Functor.congr_obj E0.hom.w P with hEhomxDef
  have hQinvx : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (E'.inv.functor.obj ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩).x =
        inclT.obj X.unop :=
    fun X x => Functor.congr_obj E'.inv.w ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩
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
  -- Lift-back choice for the inverse component.
  set liftP : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) :=
    fun X x => Classical.choose (hlift X.unop
      (E'.inv.functor.obj ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩)
      (hQinvx X x)) with hliftPdef
  have hliftP1 : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      I.obj (liftP X x) = E'.inv.functor.obj
        ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩ :=
    fun X x => (Classical.choose_spec (hlift X.unop
      (E'.inv.functor.obj ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩)
      (hQinvx X x))).1
  have hliftP2 : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (liftP X x).x = X.unop :=
    fun X x => (Classical.choose_spec (hlift X.unop
      (E'.inv.functor.obj ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩)
      (hQinvx X x))).2
  have hE0homBase : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (E0.hom.functor.obj (liftP X x)).base = X.unop :=
    fun X x => (hEhomx (liftP X x)).trans (hliftP2 X x)
  set gInvElem : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X :=
    fun X x => Stacks.CategoryTheory.PresheafOfCategories.elementOf
      (StacksBridge.spaceRestriction B T hT F q).toFunctor (hE0homBase X x) with hgInvElemDef
  -- The inverse morphism of `g`, by lift-back and `E0.hom`.
  set gInv : (StacksBridge.spaceRestriction B T hT F q).toFunctor ⟶
      (StacksBridge.spaceRestriction B T hT F q).toFunctor := {
    app := fun X => ↾fun x => gInvElem X x
    naturality := by
      intro X Y f
      ext x
      have hu0 : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
          (StacksBridge.spaceRestriction B T hT F q).toFunctor).IsHomLift f.unop
          (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x) := by
        have hmap : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
            (StacksBridge.spaceRestriction B T hT F q).toFunctor).map
            (Stacks.CategoryTheory.PresheafOfCategories.homMk f.unop x) = f.unop := rfl
        rw [← hmap]
        exact IsHomLift.map _ _
      have hsub : hinclElem Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)
          = (StacksBridge.spaceRestriction B' T hT' F q).toFunctor.map (inclT.map f.unop).op
            (hinclElem X x) := Subtype.ext rfl
      set ε : (⟨inclT.obj Y.unop, CategoryTheory.Discrete.mk
            (hinclElem Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))⟩ :
          (Stacks.CategoryTheory.presheafOfCategories
            ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)
          ⟶ ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩ :=
        eqToHom (congrArg (fun e => (⟨inclT.obj Y.unop, CategoryTheory.Discrete.mk e⟩ :
          (Stacks.CategoryTheory.presheafOfCategories
            ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)) hsub)
          ≫ Stacks.CategoryTheory.PresheafOfCategories.homMk (inclT.map f.unop) (hinclElem X x) with hεdef
      set φ := hIFF.preimage (eqToHom (hliftP1 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))
        ≫ E'.inv.functor.map ε ≫ eqToHom (hliftP1 X x).symm) with hφdef
      have hφfst : (Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
            (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).map φ
          = eqToHom (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)) ≫ f.unop
            ≫ eqToHom (hliftP2 X x).symm := by
        apply hTFF.faithful.map_injective
        obtain ⟨A', C', hfstψ⟩ : ∃ A' : (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj
              (I.obj (liftP Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))) =
            (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).obj
              ⟨inclT.obj Y.unop, CategoryTheory.Discrete.mk
                ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor.map (inclT.map f.unop).op
                  (hinclElem X x))⟩,
          ∃ C' : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).obj
              ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩ =
            (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj
              (I.obj (liftP X x)),
          (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).map
            (I.map φ) = eqToHom A' ≫ inclT.map f.unop ≫ eqToHom C' := by
          refine ⟨(congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj
              (hliftP1 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))).trans
            ((Functor.congr_obj E'.inv.w _).trans
              (congrArg (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
                (StacksBridge.spaceRestriction B' T hT' F q).toFunctor).obj
                (congrArg (fun e => (⟨inclT.obj Y.unop, CategoryTheory.Discrete.mk e⟩ :
                  (Stacks.CategoryTheory.presheafOfCategories
                    ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)) hsub))),
          ((Functor.congr_obj E'.inv.w _).symm.trans
            (congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj
              (hliftP1 X x).symm)), ?_⟩
          rw [hφdef, hIFF.map_preimage]
          simp only [Functor.map_comp, eqToHom_map]
          show eqToHom (congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj (hliftP1 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))) ≫ (E'.inv.functor ⋙ (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))).map ε ≫ eqToHom (congrArg (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).obj (hliftP1 X x).symm) = eqToHom _ ≫ inclT.map f.unop ≫ eqToHom _
          rw [Functor.congr_hom E'.inv.w ε]
          simp only [hεdef, Functor.map_comp, eqToHom_map, Stacks.CategoryTheory.PresheafOfCategories.discreteProjection_map, eqToHom_trans]
          refine (congrArg₂ CategoryTheory.CategoryStruct.comp rfl
            (congrArg₂ CategoryTheory.CategoryStruct.comp
              (congrArg₂ CategoryTheory.CategoryStruct.comp rfl
                (congrArg₂ CategoryTheory.CategoryStruct.comp
                  (presheafOfCategories_p_map_eqToHom_comp_homMk _ _ _) rfl)) rfl)).trans ?_
          repeat erw [Category.assoc]
          erw [eqToHom_trans_assoc, eqToHom_trans]
          exact eqToHom_trans_assoc _ _ _
        have hb1 : HEq ((Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))).map (I.map φ))
            (inclT.map ((Stacks.CategoryTheory.TwoFibreProductOver.fst
              (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver))).map φ)) := by
          rw [← Functor.comp_map, Functor.congr_hom hI_fst φ]
          exact (heq_comp (Functor.congr_obj hI_fst _) rfl (Functor.congr_obj hI_fst _) (eqToHom_heq _)
            (heq_comp rfl rfl (Functor.congr_obj hI_fst _) HEq.rfl
              (eqToHom_heq3 rfl (Functor.congr_obj hI_fst _) _ rfl))).trans (heq_of_eq (by erw [CategoryTheory.Functor.comp_map, Stacks.CategoryTheory.TwoFibreProductOver.fst_map, Category.id_comp, Category.comp_id]))
        have hRHS : inclT.map (eqToHom (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)) ≫
            f.unop ≫ eqToHom (hliftP2 X x).symm) =
            eqToHom (congrArg inclT.obj (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))) ≫
              inclT.map f.unop ≫ eqToHom (congrArg inclT.obj (hliftP2 X x).symm) := by
          simp only [Functor.map_comp, eqToHom_map]
        refine eq_of_heq ?_
        exact hb1.symm.trans ((heq_of_eq hfstψ).trans
          ((heq_comp (hI_x _) rfl (hI_x _)
            (eqToHom_heq3 (hI_x _) rfl A' _)
            (heq_comp rfl rfl (hI_x _) HEq.rfl
              (eqToHom_heq3 rfl (hI_x _) C' _))).trans (heq_of_eq hRHS.symm)))
      have hu : (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection
          (StacksBridge.spaceRestriction B T hT F q).toFunctor).IsHomLift f.unop
          (E0.hom.functor.map φ) := by
        refine IsHomLift.of_fac' _ f.unop (E0.hom.functor.map φ)
          ((hEhomx (liftP Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))).trans
            (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)))
          ((hEhomx (liftP X x)).trans (hliftP2 X x)) ?_
        exact (congr_hom_comp_map E0.hom.w φ hφfst).trans
          (eqToHom_merge2_congr
            (Functor.congr_obj E0.hom.w (liftP Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)))
            (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))
            f.unop
            (hliftP2 X x).symm
            (Functor.congr_obj E0.hom.w (liftP X x)).symm
            ((hEhomx (liftP Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))).trans
              (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)))
            (((hEhomx (liftP X x)).trans (hliftP2 X x)).symm))
      have hnat2 := Stacks.CategoryTheory.PresheafOfCategories.elementOf_eq_map
        ((hEhomx (liftP Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x))).trans
          (hliftP2 Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)))
        ((hEhomx (liftP X x)).trans (hliftP2 X x)) f.unop (E0.hom.functor.map φ) hu
      show gInvElem Y ((StacksBridge.spaceRestriction B T hT F q).toFunctor.map f x)
          = (StacksBridge.spaceRestriction B T hT F q).toFunctor.map f (gInvElem X x)
      exact hnat2 } with hgInvDef
  have hgInvElemEq : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      gInv.app X x = gInvElem X x := fun X x => rfl
  have hgInvElemProps : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      ∃ P, I.obj P = E'.inv.functor.obj
          ⟨inclT.obj X.unop, CategoryTheory.Discrete.mk (hinclElem X x)⟩ ∧
        ∃ hPx : P.x = X.unop,
          gInvElem X x = Stacks.CategoryTheory.PresheafOfCategories.elementOf
            (StacksBridge.spaceRestriction B T hT F q).toFunctor
            ((Functor.congr_obj E0.hom.w P).trans hPx) :=
    fun X x => ⟨liftP X x, hliftP1 X x, hliftP2 X x, rfl⟩
  exact ⟨gHom, hgHom_val, gInv, gInvElem, hgInvElemEq, hgInvElemProps⟩

end HodgeAtoms.Stack