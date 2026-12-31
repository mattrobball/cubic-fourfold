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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_stage1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_stage2
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_stage3a
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep_fibre_pin_sigma_restrict_stage3b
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

private theorem fibrePinSigmaRestrictGCore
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
    : ∃ (inclTot𝒰 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj) (incl𝒰 : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⥤ StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' (schemeOverStack (Over.mk (Limits.terminal.from Ua)))) (inclTot𝒳 : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj ⥤ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj) (incl𝒳 : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒳 ⥤ StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳) (I : Stacks.CategoryTheory.TwoFibreProductOver (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom) (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y0 (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⥤ Stacks.CategoryTheory.TwoFibreProductOver (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom) (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y' (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))) (hpt : Stacks.AlgebraicGeometry.inclusionOver hBB' T hT ⋙ y' = y0 ⋙ inclTot𝒳) (hcomm : inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver) = Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳) (hI_x : ∀ P, (I.obj P).x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj P.x) (hI_y : ∀ P, (I.obj P).y = inclTot𝒰.obj P.y) (hIFF : I.FullyFaithful),
      (inclTot𝒰 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) =
      StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ incl𝒰) ∧ (∀ a, (incl𝒰.obj a).fiber ≍ a.fiber) ∧ (inclTot𝒳 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
      StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 ⋙ incl𝒳) ∧ (∀ {a b} (f : a ⟶ b), (incl𝒳.map f).fiber ≍ f.fiber) ∧ (∀ P, (I.obj P).iso.hom =
      eqToHom (congrArg y'.obj (hI_x P)) ≫ eqToHom (Functor.congr_obj hpt P.x) ≫
        inclTot𝒳.map P.iso.hom ≫ eqToHom (show inclTot𝒳.obj ((Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)).obj P.y) = (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (inclTot𝒰.obj P.y) from by show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) ⋙ inclTot𝒳).obj P.y = (inclTot𝒰 ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj P.y; rw [hcomm]) ≫
        eqToHom ((congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm)) ∧ (I ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst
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
        Stacks.AlgebraicGeometry.inclusionOver hBB' T hT) ∧ (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        ((E0.inv.functor ⋙ I ⋙ E'.hom.functor).obj
          ⟨X.unop, CategoryTheory.Discrete.mk x⟩).base =
          (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop) ∧ (∀ (V : Over (B.obj hT)) (Q : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))),
      Q.x = (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj V → ∃ P, I.obj P = Q ∧ P.x = V) := by
  classical
  -- Transfer of `IsHomLift` across a functor square over possibly different bases.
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
  -- Total-category inclusions for the representing stack and for `𝒳`, from
  -- `exists_totalInclusion_of_isContained`.
  obtain ⟨inclTot𝒰, incl𝒰, hincl𝒰obj, hincl𝒰base, hincl𝒰fiber, hinclTot𝒰over,
      hinclTot𝒰comp, hinclTot𝒰full, hinclTot𝒰faithful, hincl𝒰full, hincl𝒰faithful⟩ :=
    StacksBridge.exists_totalInclusion_of_isContained B B' hSB hSB' hBB'
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
  obtain ⟨inclTot𝒳, incl𝒳, hincl𝒳obj, hincl𝒳base, hincl𝒳fiber, hinclTot𝒳over,
      hinclTot𝒳comp, hinclTot𝒳full, hinclTot𝒳faithful, hincl𝒳full, hincl𝒳faithful⟩ :=
    StacksBridge.exists_totalInclusion_of_isContained B B' hSB hSB' hBB' 𝒳
  have hbase𝒰 : ∀ a, (incl𝒰.obj a).base = inclTop.obj a.base :=
    fun a => congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB'
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) => z.base) (hincl𝒰obj a)
  have hbase𝒳 : ∀ a, (incl𝒳.obj a).base = inclTop.obj a.base :=
    fun a => congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 => z.base)
      (hincl𝒳obj a)
  have hfiber𝒰 : ∀ a, (incl𝒰.obj a).fiber ≍ a.fiber := by
    intro a
    rw [hincl𝒰obj a]
  have hfiber𝒳 : ∀ a, (incl𝒳.obj a).fiber ≍ a.fiber := by
    intro a
    rw [hincl𝒳obj a]
  let pBmap := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
  let pB'map := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)
  -- Transport of an equality of morphisms across object equalities, from a heterogeneous one.
  have transport_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') (φ : X ⟶ Y) (ψ : X' ⟶ Y'), HEq φ ψ →
      φ = eqToHom e ≫ ψ ≫ eqToHom e'.symm := by
    intro C _ X Y X' Y' e e' φ ψ h
    cases e
    cases e'
    rw [eq_of_heq h]
    simp
  have eqToHom_heq3 : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ X₂ Y₁ Y₂ : C} (eX : X₁ = X₂)
      (eY : Y₁ = Y₂) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂), HEq (eqToHom e₁) (eqToHom e₂) := by
    intro C _ X₁ X₂ Y₁ Y₂ eX eY e₁ e₂
    cases eX
    cases eY
    cases e₁
    cases e₂
    exact HEq.rfl
  -- Heterogeneous-equality helpers for the fibre computations below.
  have heq_fibre_comp : ∀ {S₁ S₂ : Scheme.{u}} (eS : S₁ = S₂)
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))}
      {X' Y' Z' : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₂))}
      (eX : HEq X X') (eY : HEq Y Y') (eZ : HEq Z Z')
      (f : X ⟶ Y) (f' : X' ⟶ Y') (hf : HEq f f')
      (g : Y ⟶ Z) (g' : Y' ⟶ Z') (hg : HEq g g'), HEq (f ≫ g) (f' ≫ g') := by
    intro S₁ S₂ eS X Y Z X' Y' Z' eX eY eZ f f' hf g g' hg
    cases eS
    exact heq_comp (eq_of_heq eX) (eq_of_heq eY) (eq_of_heq eZ) hf hg
  have eqToHom_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (e : X = Y),
      HEq (eqToHom e) (𝟙 Y) := by
    intro C _ X Y e
    cases e
    exact HEq.rfl
  have heq_transport : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') (φ : X ⟶ Y), HEq φ (eqToHom e.symm ≫ φ ≫ eqToHom e') := by
    intro C _ X Y X' Y' e e' φ
    cases e
    cases e'
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      (HEq.rfl : HEq φ φ)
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
  have heq_app_obj : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
      {z : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₁))}
      {w : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq ((pOver.left.app (.mk (op S₁))).toFunctor.obj z)
        ((pOver.left.app (.mk (op S₂))).toFunctor.obj w) := by
    intro S₁ S₂ e z w hz
    cases e
    cases hz
    exact HEq.rfl
  have heq_app_map : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
      {z₁ z₂ : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₁))}
      {w₁ w₂ : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₂))}
      (hz1 : HEq z₁ w₁) (hz2 : HEq z₂ w₂)
      {φ : z₁ ⟶ z₂} {ψ : w₁ ⟶ w₂}, HEq φ ψ →
      HEq ((pOver.left.app (.mk (op S₁))).toFunctor.map φ)
        ((pOver.left.app (.mk (op S₂))).toFunctor.map ψ) := by
    intro S₁ S₂ e z₁ z₂ w₁ w₂ hz1 hz2 φ ψ hφ
    cases e
    cases hz1
    cases hz2
    cases hφ
    exact HEq.rfl
  have heq_nat_app : ∀ {S₁ S₂ T₁ T₂ : Scheme.{u}} (eS : S₁ = S₂) (eT : T₁ = T₂)
      (k₁ : T₁ ⟶ S₁) (k₂ : T₂ ⟶ S₂), HEq k₁ k₂ →
      ∀ {z : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₁))}
        {w : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq ((Cat.Hom.toNatIso (pOver.left.naturality k₁.op.toLoc)).hom.app z)
        ((Cat.Hom.toNatIso (pOver.left.naturality k₂.op.toLoc)).hom.app w) := by
    intro S₁ S₂ T₁ T₂ eS eT k₁ k₂ hk z w hz
    cases eS
    cases eT
    cases hk
    cases hz
    exact HEq.rfl
  have heq_pullback_obj : ∀ (𝒴 : StackOver (⊤_ Scheme.{u})) {S₁ S₂ T₁ T₂ : Scheme.{u}}
      (eS : S₁ = S₂) (eT : T₁ = T₂)
      (k₁ : T₁ ⟶ S₁) (k₂ : T₂ ⟶ S₂), HEq k₁ k₂ →
      ∀ {z : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₁))}
        {w : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq (((𝒴.X.toSchPseudofunctor.map k₁.op.toLoc).toFunctor).obj z)
        (((𝒴.X.toSchPseudofunctor.map k₂.op.toLoc).toFunctor).obj w) := by
    intro 𝒴 S₁ S₂ T₁ T₂ eS eT k₁ k₂ hk z w hz
    cases eS
    cases eT
    cases hk
    cases hz
    exact HEq.rfl
  have heq_left_hom : ∀ {X X' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB'} (eX : X = X')
      (eY : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'}, HEq φ ψ → HEq φ.left.hom ψ.left.hom := by
    intro X X' Y Y' eX eY φ ψ h
    cases eX
    cases eY
    cases h
    exact HEq.rfl
  have heq_map : ∀ {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] (F : C ⥤ C')
      {X X' Y Y' : C} (eX : X = X') (eY : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'}, HEq φ ψ →
      HEq (F.map φ) (F.map ψ) := by
    intro C C' _ _ F X X' Y Y' eX eY φ ψ h
    cases eX
    cases eY
    cases h
    exact HEq.rfl
  have toObj_ext : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴},
      x.base = y.base → x.fiber ≍ y.fiber → x = y := by
    intro 𝒴 B₀ hS x y hb hf
    obtain ⟨⟨b1, f1⟩, s1⟩ := x
    obtain ⟨⟨b2, f2⟩, s2⟩ := y
    change b1 = b2 at hb
    subst hb
    change f1 ≍ f2 at hf
    have hff : f1 = f2 := eq_of_heq hf
    subst hff
    rfl
  -- The inclusions commute with the functor induced by `pOver` on total categories.
  have key : incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver =
      StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳 := by
    have hobjkey : ∀ a, (incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a =
        (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).obj a := by
      intro a
      apply toObj_ext
      · calc ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base
            = (incl𝒰.obj a).base :=
              StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)
          _ = inclTop.obj a.base := hbase𝒰 a
          _ = inclTop.obj ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).obj a).base :=
              congrArg inclTop.obj
                (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a).symm
          _ = ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).obj a).base :=
              (hbase𝒳 _).symm
      · exact HEq.trans (StacksBridge.toBigFppfFunctor_obj_fiber B' (⊤_ Scheme.{u}) hSB' pOver
            (incl𝒰.obj a))
          (HEq.trans (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a))
            (HEq.trans (StacksBridge.toBigFppfFunctor_obj_fiber B (⊤_ Scheme.{u}) hSB pOver a).symm
              (hfiber𝒳 _).symm))
    refine CategoryTheory.Functor.ext hobjkey (fun a b f => ?_)
    have hmfbase : ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).base ≍
        f.base := by
      rw [StacksBridge.toBigFppfFunctor_map_base]
      exact HEq.trans (heq_comp
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a) rfl
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
          (eqToHom_heq _)
          (heq_comp rfl rfl
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
            HEq.rfl (eqToHom_heq3 rfl
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b).symm rfl)))
        (heq_of_eq (by simp))
    have hb1 : HEq ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f).base
        (inclTop.map f.base) :=
      HEq.trans (heq_of_eq (StacksBridge.toBigFppfFunctor_map_base B' (⊤_ Scheme.{u}) hSB' pOver
          (incl𝒰.map f)))
        (HEq.trans
          (heq_comp
            ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj a)).trans (hbase𝒰 a)) (hbase𝒰 a)
            ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj b)).trans (hbase𝒰 b))
            (eqToHom_heq3
              ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj a)).trans (hbase𝒰 a)) (hbase𝒰 a)
              (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj a)) rfl)
            (heq_comp (hbase𝒰 a) (hbase𝒰 b)
              ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj b)).trans (hbase𝒰 b))
              (hincl𝒰base f)
              (eqToHom_heq3 (hbase𝒰 b)
                ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                  (incl𝒰.obj b)).trans (hbase𝒰 b))
                (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                  (incl𝒰.obj b)).symm rfl)))
          (heq_of_eq (by
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            exact Category.comp_id _)))
    have hb2 : HEq (inclTop.map f.base)
        (eqToHom (hbase𝒰 a) ≫ inclTop.map f.base ≫ eqToHom (hbase𝒰 b).symm) :=
      heq_transport (hbase𝒰 a).symm (hbase𝒰 b).symm _
    have hb3 : HEq (eqToHom (hbase𝒰 a) ≫ inclTop.map f.base ≫ eqToHom (hbase𝒰 b).symm)
        (eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hobjkey a)) ≫
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f).base ≫
            eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hobjkey b).symm)) :=
      heq_comp
        (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)).symm
        ((congrArg inclTop.obj
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
          (hbase𝒳 _).symm)
        (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj b)).symm
        (eqToHom_heq3
          (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)).symm
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
            (hbase𝒳 _).symm)
          (hbase𝒰 a)
          (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 => z.base)
            (hobjkey a)))
        (heq_comp
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
            (hbase𝒳 _).symm)
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)).symm.trans
            (hbase𝒳 _).symm)
          (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj b)).symm
          (HEq.trans (heq_map inclTop
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
              hmfbase).symm (hincl𝒳base _).symm)
          (eqToHom_heq3
            ((congrArg inclTop.obj
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)).symm.trans
              (hbase𝒳 _).symm)
            (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj b)).symm
            (hbase𝒰 b).symm
            (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hobjkey b).symm)))
    have hb_eq : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f).base =
        (eqToHom (hobjkey a) ≫ (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
          eqToHom (hobjkey b).symm).base := by
      simp only [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
      exact eq_of_heq (hb1.trans (hb2.trans hb3))
    apply StacksBridge.ToBigFppfHom.ext
    · apply eq_of_heq
      have step1 : HEq (Pseudofunctor.CoGrothendieck.Hom.fiber
            ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f))
          ((pOver.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
            (Cat.Hom.toNatIso (pOver.left.naturality f.base.left.hom.op.toLoc)).hom.app
              b.fiber) :=
        HEq.trans (StacksBridge.toBigFppfFunctor_map_fiber B' (⊤_ Scheme.{u}) hSB' pOver
            (incl𝒰.map f))
          (heq_fibre_comp
            (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
            (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a))
            (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (heq_pullback_obj (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
                ((incl𝒰.map f).base.left.hom) f.base.left.hom
                (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b)))
            (heq_pullback_obj 𝒳
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              ((incl𝒰.map f).base.left.hom) f.base.left.hom
              (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f))
              (heq_app_obj
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (hfiber𝒰 b)))
            _ _
            (heq_app_map
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a)
              (heq_pullback_obj (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
                ((incl𝒰.map f).base.left.hom) f.base.left.hom
                (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b))
              (hincl𝒰fiber f))
            _ _
            (heq_nat_app
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              ((incl𝒰.map f).base.left.hom) f.base.left.hom
              (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b)))
      have step2 : HEq ((pOver.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
            (Cat.Hom.toNatIso (pOver.left.naturality f.base.left.hom.op.toLoc)).hom.app b.fiber)
          (((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).fiber) :=
        (StacksBridge.toBigFppfFunctor_map_fiber B (⊤_ Scheme.{u}) hSB pOver f).symm
      have step3 : HEq (((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).fiber)
          ((incl𝒳.map ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f)).fiber) :=
        (hincl𝒳fiber _).symm
      have step4a : HEq
          ((incl𝒳.map ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f)).fiber)
          (Pseudofunctor.CoGrothendieck.Hom.fiber
            (eqToHom (hobjkey a) ≫
              (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
              eqToHom (hobjkey b).symm)) :=
        HEq.symm (HEq.trans
          (fiber_eqToHom_comp_heq (hobjkey a)
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
              eqToHom (hobjkey b).symm))
          (fiber_comp_eqToHom_heq
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f)
            (hobjkey b).symm))
      refine step1.trans (step2.trans (step3.trans ?_))
      refine HEq.trans step4a ?_
      refine HEq.trans (heq_of_eq (Category.comp_id _).symm) ?_
      refine heq_comp rfl ?_ ?_ HEq.rfl
        (eqToHom_heq3 rfl
          (congrArg (fun (k : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base ⟶ ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).base) => ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
            ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).fiber)
            hb_eq.symm) rfl _)
      · rfl
      · exact congrArg (fun (k : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base ⟶ ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).base) => ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
          ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).fiber)
          hb_eq.symm
    · simp only [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
      exact eq_of_heq (hb1.trans (hb2.trans hb3))
  have hcomm : inclTot𝒰 ⋙ pB'map = pBmap ⋙ inclTot𝒳 := by
    have hto : (inclTot𝒰 ⋙ pB'map) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        (pBmap ⋙ inclTot𝒳) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 := by
      calc (inclTot𝒰 ⋙ pB'map) ⋙
            StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳
          = inclTot𝒰 ⋙ (pB'map ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳) :=
            (CategoryTheory.Functor.assoc _ _ _).symm
        _ = inclTot𝒰 ⋙ (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver) := by
            rw [StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj]
        _ = (inclTot𝒰 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))) ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver :=
            CategoryTheory.Functor.assoc _ _ _
        _ = (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙ incl𝒰) ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver := by
            rw [hinclTot𝒰comp]
        _ = StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙
              (incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver) :=
            CategoryTheory.Functor.assoc _ _ _
        _ = StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙
              (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳) := by
            rw [key]
        _ = (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua))) ⋙
              StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver) ⋙ incl𝒳 :=
            (CategoryTheory.Functor.assoc _ _ _).symm
        _ = (pBmap ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ⋙
              incl𝒳 := by
            rw [StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj]
        _ = pBmap ⋙ (inclTot𝒳 ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳) := by
            rw [hinclTot𝒳comp]
            exact CategoryTheory.Functor.assoc _ _ _
        _ = (pBmap ⋙ inclTot𝒳) ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 :=
            CategoryTheory.Functor.assoc _ _ _
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
    · calc (inclTot𝒰 ⋙ pB'map).obj a
          = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                ((inclTot𝒰 ⋙ pB'map).obj a)) :=
            (StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _).symm
        _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                ((pBmap ⋙ inclTot𝒳).obj a)) :=
            congrArg _ (Functor.congr_obj hto a)
        _ = (pBmap ⋙ inclTot𝒳).obj a :=
            StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _
    · apply (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map_injective
      simp only [Functor.map_comp, eqToHom_map]
      exact Functor.congr_hom hto f
  -- Heterogeneous equality from a transported equality of morphisms.
  have heq_of_transport : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'},
      φ = eqToHom e ≫ ψ ≫ eqToHom e'.symm → HEq φ ψ := by
    intro C _ X Y X' Y' e e' φ ψ h
    cases e
    cases e'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    rw [h]
  -- Heterogeneous equality of fibre components from heterogeneous equality of morphisms.
  have heq_fiber_coGroth : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})}
      {a a' b b' : Pseudofunctor.CoGrothendieck 𝒴.X.toSchPseudofunctor} (ea : a = a')
      (eb : b = b') {φ : a ⟶ b} {ψ : a' ⟶ b'}, HEq φ ψ → HEq φ.fiber ψ.fiber := by
    intro 𝒴 a a' b b' ea eb φ ψ h
    cases ea
    cases eb
    cases h
    exact HEq.rfl
  -- The point functor over `B'` along `inclT` is the point functor over `B` followed by
  -- the inclusion on `ToBigFppfObj`.
  have hmr_obj : ∀ W, (inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).obj W := by
    intro W
    show (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W) =
      incl𝒳.obj ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    rw [StacksBridge.mrPointFunctor_obj B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳 (inclT.obj W),
      StacksBridge.mrPointFunctor_obj B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳 W, hincl𝒳obj]
    apply toObj_ext
    · exact Functor.congr_obj hTF W
    · exact HEq.rfl
  have hmr_map_eq : ∀ {W W'} (f : W ⟶ W'),
      (inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).map f =
        eqToHom (hmr_obj W) ≫ (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).map f ≫ eqToHom (hmr_obj W').symm := by
    intro W W' f
    have hb1 : HEq ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).map (inclT.map f)).base
        (inclTop.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).base) := by
      have e1 := Functor.congr_hom (StacksBridge.mrPointFunctor_comp_proj B' (⊤_ Scheme.{u}) hSB'
        𝒳 hT' (Limits.terminal.from T) t𝒳 ht𝒳) (inclT.map f)
      have e2 := Functor.congr_hom (StacksBridge.mrPointFunctor_comp_proj B (⊤_ Scheme.{u}) hSB
        𝒳 hT (Limits.terminal.from T) t𝒳 ht𝒳) f
      have e3 := Functor.congr_hom hTF f
      simp only [Functor.comp_map, StacksBridge.toBigFppfProj_map] at e1 e2
      have c1 : HEq ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
            (Limits.terminal.from T) t𝒳 ht𝒳).map (inclT.map f)).base
          (eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
              ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
                (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W))) ≫
            ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).map (inclT.map f)).base ≫
            eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
              ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
                (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W'))).symm) :=
        heq_transport (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
            ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W))).symm
          (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
            ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W'))).symm _
      have c2 : HEq (eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
              ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
                (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W))) ≫
            ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).map (inclT.map f)).base ≫
            eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒳
              ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
                (Limits.terminal.from T) t𝒳 ht𝒳).obj (inclT.obj W'))).symm)
          ((Over.map (ObjectProperty.homMk (Limits.terminal.from T) :
              B'.obj hT' ⟶ B'.obj hSB')).map (inclT.map f)) :=
        (heq_of_eq e1).trans
          (heq_transport (Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B'
              (⊤_ Scheme.{u}) hSB' 𝒳 hT' (Limits.terminal.from T) t𝒳 ht𝒳)
            (inclT.obj W)).symm
            (Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B' (⊤_ Scheme.{u}) hSB'
              𝒳 hT' (Limits.terminal.from T) t𝒳 ht𝒳) (inclT.obj W')).symm _).symm
      have c3 : HEq ((Over.map (ObjectProperty.homMk (Limits.terminal.from T) :
              B'.obj hT' ⟶ B'.obj hSB')).map (inclT.map f))
          (inclTop.map ((Over.map (ObjectProperty.homMk (Limits.terminal.from T) :
              B.obj hT ⟶ B.obj hSB)).map f)) :=
        (heq_transport (Functor.congr_obj hTF W).symm (Functor.congr_obj hTF W').symm _).trans
          ((heq_of_eq e3).trans
            (heq_transport (Functor.congr_obj hTF W).symm (Functor.congr_obj hTF W').symm _).symm)
      have c4 : HEq ((Over.map (ObjectProperty.homMk (Limits.terminal.from T) :
              B.obj hT ⟶ B.obj hSB)).map f)
          ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
            (Limits.terminal.from T) t𝒳 ht𝒳).map f).base :=
        (heq_transport (Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B
              (⊤_ Scheme.{u}) hSB 𝒳 hT (Limits.terminal.from T) t𝒳 ht𝒳) W).symm
            (Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B (⊤_ Scheme.{u}) hSB
              𝒳 hT (Limits.terminal.from T) t𝒳 ht𝒳) W').symm _).trans
          ((heq_of_eq e2.symm).trans
            (heq_transport (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒳
                ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
                  (Limits.terminal.from T) t𝒳 ht𝒳).obj W)).symm
              (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒳
                ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
                  (Limits.terminal.from T) t𝒳 ht𝒳).obj W')).symm _).symm)
      have c5 : HEq (inclTop.map ((Over.map (ObjectProperty.homMk (Limits.terminal.from T) :
              B.obj hT ⟶ B.obj hSB)).map f))
          (inclTop.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
            (Limits.terminal.from T) t𝒳 ht𝒳).map f).base) :=
        heq_map inclTop ((Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B
              (⊤_ Scheme.{u}) hSB 𝒳 hT (Limits.terminal.from T) t𝒳 ht𝒳) W).symm.trans
            (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒳 _))
          ((Functor.congr_obj (StacksBridge.mrPointFunctor_comp_proj B (⊤_ Scheme.{u}) hSB
              𝒳 hT (Limits.terminal.from T) t𝒳 ht𝒳) W').symm.trans
            (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒳 _)) c4
      exact c1.trans (c2.trans (c3.trans c5))
    have hbaseW : (incl𝒳.obj ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)).base =
        inclTop.obj ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W).base := hbase𝒳 _
    have hbaseW' : (incl𝒳.obj ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W')).base =
        inclTop.obj ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W').base := hbase𝒳 _
    have hb2 : HEq (inclTop.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).base)
        (eqToHom hbaseW ≫ inclTop.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).base ≫ eqToHom hbaseW'.symm) :=
      heq_transport hbaseW.symm hbaseW'.symm _
    have hb3 : HEq (eqToHom hbaseW ≫ inclTop.map
          ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
            (Limits.terminal.from T) t𝒳 ht𝒳).map f).base ≫ eqToHom hbaseW'.symm)
        (eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hmr_obj W)) ≫
            (incl𝒳.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
              (Limits.terminal.from T) t𝒳 ht𝒳).map f)).base ≫
            eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hmr_obj W')).symm) :=
      heq_comp (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
            z.base) (hmr_obj W)).symm hbaseW.symm
        (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
          z.base) (hmr_obj W')).symm
        (eqToHom_heq3 (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hmr_obj W)).symm hbaseW.symm hbaseW
          (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
            z.base) (hmr_obj W)))
        (heq_comp hbaseW.symm hbaseW'.symm
          (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
            z.base) (hmr_obj W')).symm
          (hincl𝒳base _).symm
          (eqToHom_heq3 hbaseW'.symm
            (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hmr_obj W')).symm hbaseW'.symm
            (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hmr_obj W')).symm))
    have hb_eq : ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).base =
        (eqToHom (hmr_obj W) ≫ (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).map f ≫
          eqToHom (hmr_obj W').symm).base := by
      simp only [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
      exact eq_of_heq (hb1.trans (hb2.trans hb3))
    have hsite_objW : (StacksBridge.mrSiteToSchemeStack B' hT').obj (inclT.obj W) =
        (StacksBridge.mrSiteToSchemeStack B hT).obj W :=
      (StacksBridge.mrSiteToSchemeStack_map B' hT' (inclT.map f)).1.trans
        (StacksBridge.mrSiteToSchemeStack_map B hT f).1.symm
    have hsite_objW' : (StacksBridge.mrSiteToSchemeStack B' hT').obj (inclT.obj W') =
        (StacksBridge.mrSiteToSchemeStack B hT).obj W' :=
      (StacksBridge.mrSiteToSchemeStack_map B' hT' (inclT.map f)).2.2.trans
        (StacksBridge.mrSiteToSchemeStack_map B hT f).2.2.symm
    have coGroth_eqToHom_base : ∀ {a b : Pseudofunctor.CoGrothendieck
          (schemeStack T).toSchPseudofunctor} (e : a = b),
        (eqToHom e).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base e) := by
      intro a b e
      cases e
      rfl
    have coGroth_comp_base : ∀ {a b c : Pseudofunctor.CoGrothendieck
          (schemeStack T).toSchPseudofunctor} (φ : a ⟶ b) (ψ : b ⟶ c),
        (φ ≫ ψ).base = φ.base ≫ ψ.base :=
      fun φ ψ => rfl
    have hsite_map : HEq ((StacksBridge.mrSiteToSchemeStack B' hT').map (inclT.map f))
        ((StacksBridge.mrSiteToSchemeStack B hT).map f) := by
      apply heq_of_transport hsite_objW hsite_objW'
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
      · have c1 : HEq ((StacksBridge.mrSiteToSchemeStack B' hT').map (inclT.map f)).base
            ((StacksBridge.mrSiteToSchemeStack B hT).map f).base :=
          (StacksBridge.mrSiteToSchemeStack_map B' hT' (inclT.map f)).2.1.trans
            ((HEq.rfl : HEq (inclT.map f).left.hom f.left.hom).trans
              (StacksBridge.mrSiteToSchemeStack_map B hT f).2.1.symm)
        have c2 : HEq ((StacksBridge.mrSiteToSchemeStack B hT).map f).base
            (eqToHom hsite_objW ≫ (StacksBridge.mrSiteToSchemeStack B hT).map f ≫
              eqToHom hsite_objW'.symm).base := by
          simp only [coGroth_comp_base, coGroth_eqToHom_base]
          exact heq_transport (congrArg Pseudofunctor.CoGrothendieck.base hsite_objW).symm
            (congrArg Pseudofunctor.CoGrothendieck.base hsite_objW').symm _
        exact eq_of_heq (c1.trans c2)
      · have discrete_hom_eq : ∀ {S : Scheme.{u}}
            {a b : (schemeStack T).toSchPseudofunctor.obj (.mk (op S))} (f g : a ⟶ b),
            f = g := by
          intro S a b f g
          cases f with | mk f => cases g with | mk g => congr
        exact discrete_hom_eq _ _
    refine StacksBridge.ToBigFppfHom.ext hb_eq ?_
    have step1 : HEq ((StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).map (inclT.map f)).fiber
        (((Pseudofunctor.CoGrothendieck.map t𝒳).map
          ((StacksBridge.mrSiteToSchemeStack B' hT').map (inclT.map f))).fiber) :=
      StacksBridge.mrPointFunctor_map_fiber_heq B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳 (inclT.map f)
    have step2 : HEq (((Pseudofunctor.CoGrothendieck.map t𝒳).map
          ((StacksBridge.mrSiteToSchemeStack B' hT').map (inclT.map f))).fiber)
        (((Pseudofunctor.CoGrothendieck.map t𝒳).map
          ((StacksBridge.mrSiteToSchemeStack B hT).map f)).fiber) :=
      heq_fiber_coGroth (congrArg (Pseudofunctor.CoGrothendieck.map t𝒳).obj hsite_objW)
        (congrArg (Pseudofunctor.CoGrothendieck.map t𝒳).obj hsite_objW')
        (heq_map (Pseudofunctor.CoGrothendieck.map t𝒳) hsite_objW hsite_objW' hsite_map)
    have step3 : HEq (((Pseudofunctor.CoGrothendieck.map t𝒳).map
          ((StacksBridge.mrSiteToSchemeStack B hT).map f)).fiber)
        ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).fiber :=
      (StacksBridge.mrPointFunctor_map_fiber_heq B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳 f).symm
    have step4 : HEq ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f).fiber
        ((incl𝒳.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f)).fiber) :=
      (hincl𝒳fiber _).symm
    have step4a : HEq ((incl𝒳.map ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
          (Limits.terminal.from T) t𝒳 ht𝒳).map f)).fiber)
        (Pseudofunctor.CoGrothendieck.Hom.fiber
          (eqToHom (hmr_obj W) ≫
            (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
              (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).map f ≫
            eqToHom (hmr_obj W').symm)) :=
      HEq.symm (HEq.trans
        (fiber_eqToHom_comp_heq (hmr_obj W)
          ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
              (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).map f ≫
            eqToHom (hmr_obj W').symm))
        (fiber_comp_eqToHom_heq
          ((StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
              (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳).map f)
          (hmr_obj W').symm))
    apply eq_of_heq
    refine step1.trans (step2.trans (step3.trans (step4.trans ?_)))
    refine HEq.trans step4a ?_
    refine HEq.trans (heq_of_eq (Category.comp_id _).symm) ?_
    refine heq_comp rfl ?_ ?_ HEq.rfl
      (eqToHom_heq3 rfl
        (congrArg (fun (k : ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W).base ⟶
            ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W').base) =>
          ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
            ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W').fiber)
          hb_eq.symm) rfl _)
    · rfl
    · exact congrArg (fun (k : ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W).base ⟶
            ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W').base) =>
          ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
            ((inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳).obj W').fiber)
          hb_eq.symm
  have hmr : inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳 =
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳 :=
    CategoryTheory.Functor.hext hmr_obj
      (fun W W' f => heq_of_transport (hmr_obj W) (hmr_obj W') (hmr_map_eq f))
  -- Two functors into the total category over `B'` agreeing after `toCatFiberedInGroupoidsToObj` agree.
  have toObj_inj : ∀ {C : Type (u + 1)} [Category.{u} C]
      {F G : C ⥤ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj},
      F ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        G ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 →
      F = G := by
    intro C _ F G hFG
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
    · calc F.obj a
          = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                (F.obj a)) :=
            (StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _).symm
      _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                (G.obj a)) :=
            congrArg _ (Functor.congr_obj hFG a)
      _ = G.obj a :=
            StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _
    · apply (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map_injective
      simp only [Functor.map_comp, eqToHom_map]
      exact Functor.congr_hom hFG f
  -- The strict point equality over the smaller site.
  have hpt : inclT ⋙ y' = y0 ⋙ inclTot𝒳 := by
    apply toObj_inj
    calc (inclT ⋙ y') ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳
        = inclT ⋙ (y' ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳) :=
          (CategoryTheory.Functor.assoc _ _ _).symm
      _ = inclT ⋙ StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
            (Limits.terminal.from T) t𝒳 ht𝒳 := by
          rw [hy'eq]
      _ = StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
            (Limits.terminal.from T) t𝒳 ht𝒳 ⋙ incl𝒳 := hmr
      _ = (y0 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ⋙ incl𝒳 := by
          rw [← hy0eq]
      _ = y0 ⋙ (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 ⋙ incl𝒳) :=
          CategoryTheory.Functor.assoc _ _ _
      _ = y0 ⋙ (inclTot𝒳 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B'
            (⊤_ Scheme.{u}) hSB' 𝒳) := by
          rw [← hinclTot𝒳comp]
      _ = (y0 ⋙ inclTot𝒳) ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u})
            hSB' 𝒳 :=
          (CategoryTheory.Functor.assoc _ _ _).symm
  -- The fibre-product inclusion over the smaller site, from the point equality and `hcomm`.
  set I : Stacks.CategoryTheory.TwoFibreProductOver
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
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)) := {
    obj := fun P => {
      base := inclTop.obj P.base
      x := inclT.obj P.x
      y := inclTot𝒰.obj P.y
      hx := (Functor.congr_obj hTF P.x).trans (congrArg inclTop.obj P.hx)
      hy := (Functor.congr_obj hinclTot𝒰over P.y).trans (congrArg inclTop.obj P.hy)
      iso := (eqToIso (Functor.congr_obj hpt P.x)).trans
        ((inclTot𝒳.mapIso P.iso).trans (eqToIso (Functor.congr_obj hcomm P.y)).symm)
      vertical := by
        haveI := P.vertical
        have htr := transfer hinclTot𝒳over (𝟙 P.base) P.iso.hom P.vertical
        haveI := htr
        refine IsHomLift.of_fac' (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          (𝟙 (inclTop.obj P.base)) _
          ((Functor.congr_obj hy' (inclT.obj P.x)).trans
            ((Functor.congr_obj hTF P.x).trans (congrArg inclTop.obj P.hx)))
          ((congrArg (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p.obj
              (Functor.congr_obj hcomm P.y)).trans
            ((Functor.congr_obj hinclTot𝒳over (pBmap.obj P.y)).trans
              (congrArg inclTop.obj (IsHomLift.codomain_eq _ (𝟙 P.base) P.iso.hom)))) ?_
        simp only [Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom,
          CategoryTheory.Functor.mapIso_hom, Functor.map_comp,
          eqToHom_map, eqToHom_trans, Category.assoc]
        simp only [IsHomLift.fac' (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          (inclTop.map (𝟙 P.base)) (inclTot𝒳.map P.iso.hom), inclTop.map_id, eqToHom_trans,
          Category.assoc, Category.id_comp, Category.comp_id] }
    map := fun {P Q} φ => {
      hbase := inclTop.map φ.hbase
      a := inclT.map φ.a
      b := inclTot𝒰.map φ.b
      ha := transfer hTF φ.hbase φ.a φ.ha
      hb := transfer hinclTot𝒰over φ.hbase φ.b φ.hb
      w := by
        show y'.map (inclT.map φ.a) ≫
            (eqToHom (Functor.congr_obj hpt Q.x) ≫ inclTot𝒳.map Q.iso.hom ≫
              eqToHom (Functor.congr_obj hcomm Q.y).symm) =
          (eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map P.iso.hom ≫
              eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
            pB'map.map (inclTot𝒰.map φ.b)
        have h1 := Functor.congr_hom hpt φ.a
        have h2 := Functor.congr_hom hcomm φ.b
        simp only [Functor.comp_map] at h1 h2
        calc y'.map (inclT.map φ.a) ≫
              (eqToHom (Functor.congr_obj hpt Q.x) ≫ inclTot𝒳.map Q.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm Q.y).symm)
            = (eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map (y0.map φ.a) ≫
                inclTot𝒳.map Q.iso.hom) ≫ eqToHom (Functor.congr_obj hcomm Q.y).symm := by
              rw [h1]; simp [eqToHom_trans, Category.assoc]
          _ = (eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map P.iso.hom ≫
                inclTot𝒳.map (pBmap.map φ.b)) ≫
                eqToHom (Functor.congr_obj hcomm Q.y).symm :=
              congrArg (fun θ => (eqToHom (Functor.congr_obj hpt P.x) ≫ θ) ≫
                  eqToHom (Functor.congr_obj hcomm Q.y).symm)
                (by rw [← Functor.map_comp, ← Functor.map_comp, φ.w] :
                  inclTot𝒳.map (y0.map φ.a) ≫ inclTot𝒳.map Q.iso.hom =
                    inclTot𝒳.map P.iso.hom ≫ inclTot𝒳.map (pBmap.map φ.b))
          _ = (eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map P.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
                pB'map.map (inclTot𝒰.map φ.b) := by
              rw [h2]; simp [eqToHom_trans, Category.assoc] }
    map_id := fun P => by
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' <;> simp
    map_comp := fun {P Q R} φ ψ => by
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' <;> simp } with hIdef
  have hI_base : ∀ P, (I.obj P).base = inclTop.obj P.base := fun P => rfl
  have hI_x : ∀ P, (I.obj P).x = inclT.obj P.x := fun P => rfl
  have hI_y : ∀ P, (I.obj P).y = inclTot𝒰.obj P.y := fun P => rfl
  have hI_iso_hom : ∀ P, (I.obj P).iso.hom =
      eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map P.iso.hom ≫
        eqToHom (Functor.congr_obj hcomm P.y).symm := fun P => rfl
  have hI_iso_inv : ∀ P, (I.obj P).iso.inv =
      (eqToHom (Functor.congr_obj hcomm P.y) ≫ inclTot𝒳.map P.iso.inv) ≫
        eqToHom (Functor.congr_obj hpt P.x).symm := fun P => rfl
  -- Full faithfulness of the fibre-product inclusion.
  have hIFF : I.FullyFaithful := by
    haveI := hinclTot𝒰full
    haveI := hinclTot𝒰faithful
    refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
    · intro P Q ψ
      refine Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk' (hTFF.preimage ψ.a)
        (inclTot𝒰.preimage ψ.b) ?_ ?_
      · have hbpre : inclTop.map ((StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.map
              (inclTot𝒰.preimage ψ.b)) =
            eqToHom (Functor.congr_obj hinclTot𝒰over P.y).symm ≫
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.map ψ.b ≫
              eqToHom (Functor.congr_obj hinclTot𝒰over Q.y) := by
          have h := Functor.congr_hom hinclTot𝒰over (inclTot𝒰.preimage ψ.b)
          simp only [Functor.comp_map] at h
          rw [inclTot𝒰.map_preimage] at h
          rw [h]; simp [eqToHom_trans, Category.assoc, Functor.comp_map]
          rfl
        have hapre : inclTop.map ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
              (Limits.terminal.from T)).hom).map (hTFF.preimage ψ.a)) =
            eqToHom (Functor.congr_obj hTF P.x).symm ≫
              (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
                (Limits.terminal.from T)).hom).map ψ.a ≫
              eqToHom (Functor.congr_obj hTF Q.x) := by
          have h := Functor.congr_hom hTF (hTFF.preimage ψ.a)
          simp only [Functor.comp_map] at h
          rw [hTFF.map_preimage] at h
          rw [h]; simp [eqToHom_trans, Category.assoc, Functor.comp_map]
        apply hTopFaithful.map_injective
        haveI := ψ.hb
        haveI := ψ.ha
        simp only [Functor.map_comp, eqToHom_map, hbpre, hapre, eqToHom_trans, Category.assoc]
        rw [IsHomLift.fac' (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p ψ.hbase ψ.b,
          IsHomLift.fac' (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom) ψ.hbase ψ.a]
        simp only [eqToHom_trans, eqToHom_trans_assoc, Category.assoc, Category.comp_id,
          Category.id_comp]
      · apply hinclTot𝒳faithful.map_injective
        have hIa : inclTot𝒳.map (y0.map (hTFF.preimage ψ.a)) =
            eqToHom (Functor.congr_obj hpt P.x).symm ≫ y'.map ψ.a ≫
              eqToHom (Functor.congr_obj hpt Q.x) := by
          have h := Functor.congr_hom hpt (hTFF.preimage ψ.a)
          simp only [Functor.comp_map] at h
          rw [hTFF.map_preimage] at h
          rw [h]; simp [eqToHom_trans, Category.assoc, Functor.comp_map]
        have hIb : inclTot𝒳.map (pBmap.map (inclTot𝒰.preimage ψ.b)) =
            eqToHom (Functor.congr_obj hcomm P.y).symm ≫ pB'map.map ψ.b ≫
              eqToHom (Functor.congr_obj hcomm Q.y) := by
          have h := Functor.congr_hom hcomm (inclTot𝒰.preimage ψ.b)
          simp only [Functor.comp_map] at h
          rw [inclTot𝒰.map_preimage] at h
          rw [h]; simp [eqToHom_trans, Category.assoc, Functor.comp_map]
        have hw := ψ.w
        rw [hI_iso_hom P, hI_iso_hom Q] at hw
        simp only [Category.assoc] at hw
        simp only [Functor.map_comp]
        rw [hIa, hIb]
        calc (eqToHom (Functor.congr_obj hpt P.x).symm ≫ y'.map ψ.a ≫
              eqToHom (Functor.congr_obj hpt Q.x)) ≫ inclTot𝒳.map Q.iso.hom
            = eqToHom (Functor.congr_obj hpt P.x).symm ≫
                (y'.map ψ.a ≫ eqToHom (Functor.congr_obj hpt Q.x) ≫
                  inclTot𝒳.map Q.iso.hom ≫ eqToHom (Functor.congr_obj hcomm Q.y).symm) ≫
                eqToHom (Functor.congr_obj hcomm Q.y) := by
              simp [eqToHom_trans, Category.assoc]
          _ = eqToHom (Functor.congr_obj hpt P.x).symm ≫
                (eqToHom (Functor.congr_obj hpt P.x) ≫ inclTot𝒳.map P.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm P.y).symm ≫ pB'map.map ψ.b) ≫
                eqToHom (Functor.congr_obj hcomm Q.y) := by
              rw [hw]
          _ = inclTot𝒳.map P.iso.hom ≫
                (eqToHom (Functor.congr_obj hcomm P.y).symm ≫ pB'map.map ψ.b ≫
                  eqToHom (Functor.congr_obj hcomm Q.y)) := by
              simp [eqToHom_trans, Category.assoc]
    · intro P Q ψ
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
      · show inclT.map (hTFF.preimage ψ.a) = ψ.a
        exact hTFF.map_preimage ψ.a
      · show inclTot𝒰.map (inclTot𝒰.preimage ψ.b) = ψ.b
        exact inclTot𝒰.map_preimage ψ.b
    · intro P Q φ
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
      · show hTFF.preimage (inclT.map φ.a) = φ.a
        exact hTFF.preimage_map φ.a
      · show inclTot𝒰.preimage (inclTot𝒰.map φ.b) = φ.b
        exact inclTot𝒰.preimage_map φ.b
  -- Injectivity of the site inclusion on objects.
  have hom_heq_of_left_eq : ∀ {A B' : Over (B.obj hSB)} (e : A.left = B'.left)
      (h : HEq A.hom.hom B'.hom.hom), HEq A.hom B'.hom := by
    intro A B' e h
    obtain ⟨a1, f⟩ := A
    obtain ⟨a2, g⟩ := B'
    cases e
    exact heq_of_eq (CategoryTheory.ObjectProperty.hom_ext _ (eq_of_heq h))
  have hinclTop_obj_inj : Function.Injective inclTop.obj := by
    intro X Y h
    rw [hTop_post] at h
    have hl : X.left = Y.left :=
      CategoryTheory.ObjectProperty.FullSubcategory.ext
        (congrArg (fun Z : B'.Schemes => Z.obj) (congrArg Over.left h))
    have hhom : HEq X.hom.hom Y.hom.hom := by
      show HEq ((Over.post inclSch).obj X).hom.hom ((Over.post inclSch).obj Y).hom.hom
      rw [h]
    apply CategoryTheory.CostructuredArrow.obj_ext X Y hl
    apply CategoryTheory.ObjectProperty.hom_ext _
    rw [CategoryTheory.Functor.id_map, CategoryTheory.InducedCategory.comp_hom,
      CategoryTheory.ObjectProperty.eqToHom_hom]
    rw [transport_eq (congrArg (fun Z : B.Schemes => Z.obj) hl).symm rfl Y.hom.hom X.hom.hom
      hhom.symm]
    simp [eqToHom_trans, Category.assoc]
  have hinclTot𝒳FF : inclTot𝒳.FullyFaithful := by
    haveI := hinclTot𝒳full
    haveI := hinclTot𝒳faithful
    exact ⟨fun f => inclTot𝒳.preimage f, fun f => inclTot𝒳.map_preimage f,
      fun f => inclTot𝒳.preimage_map f⟩
  -- Heterogeneous equality of isomorphisms from hom/inv components.
  have iso_heq_of_hom_inv_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (eX : X = X')
      (eY : Y = Y') {i : X ≅ Y} {j : X' ≅ Y'}, HEq i.hom j.hom → HEq i.inv j.inv → HEq i j := by
    intro C _ X Y X' Y' eX eY i j hh hi
    obtain ⟨i1, i2, hi1, hi2⟩ := i
    obtain ⟨j1, j2, hj1, hj2⟩ := j
    cases eX
    cases eY
    cases hh
    cases hi
    exact HEq.rfl
  -- Cast helpers for the representing stack `𝒰`.
  have cast_str : ∀ {S1 S2 : Scheme.{u}} (e : S1 = S2)
      (x : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj
        (.mk (op S1))),
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))).str
        (cast (congrArg (fun S : Scheme.{u} => ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S)) : Type (u + 1))) e) x) =
      cast (congrArg (fun S : Scheme.{u} => S ⟶ ⊤_ Scheme.{u}) e)
        ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).str x) := by
    intro S1 S2 e x
    cases e
    rfl
  have cast_hom : ∀ {S1 S2 : Scheme.{u}} (e : S1 = S2) (f : S1 ⟶ ⊤_ Scheme.{u}),
      cast (congrArg (fun S : Scheme.{u} => S ⟶ ⊤_ Scheme.{u}) e) f = eqToHom e.symm ≫ f := by
    intro S1 S2 e f
    cases e
    simp
  have eqToHom_cast_hom : ∀ {U1 U2 : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB'} (e : U1 = U2),
      eqToHom (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) e).symm ≫
        U1.hom.hom = U2.hom.hom := by
    intro U1 U2 e
    cases e
    simp
  have heq_cast : ∀ {S1 S2 : Scheme.{u}} (e : S1 = S2)
      (x : (schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj
        (.mk (op S1))),
      HEq (cast (congrArg (fun S : Scheme.{u} => ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S)) : Type (u + 1))) e) x) x := by
    intro S1 S2 e x
    cases e
    exact HEq.rfl
  -- Lift-back: objects of the fibre product over `B'` lying over the smaller site come from `B`.
  have hlift : ∀ (V : Over (B.obj hT)) (Q : Stacks.CategoryTheory.TwoFibreProductOver
        (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
      (hQx : Q.x = inclT.obj V), ∃ P, I.obj P = Q ∧ P.x = V := by
    intro V Q hQx
    have hQbase : Q.base = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
        (Limits.terminal.from T)).hom).obj V) := by
      calc Q.base = (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
              (Limits.terminal.from T)).hom).obj Q.x := Q.hx.symm
        _ = (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
              (Limits.terminal.from T)).hom).obj (inclT.obj V) := congrArg _ hQx
        _ = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
              (Limits.terminal.from T)).hom).obj V) := Functor.congr_obj hTF V
    set Qy := (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y with hQyDef
    have hbaseEq : Qy.base = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
        (Limits.terminal.from T)).hom).obj V) := by
      calc Qy.base = (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.obj Q.y :=
            (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB' Q.y).symm
        _ = Q.base := Q.hy
        _ = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
              (Limits.terminal.from T)).hom).obj V) := hQbase
    set hSchemeEq : Qy.base.left.obj = ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
        (Limits.terminal.from T)).hom).obj V).left.obj := by
      exact congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) hbaseEq with hhSchemeEq
    set yTo : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))) :=
      ⟨⟨(Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom).obj V,
        cast (congrArg (fun S : Scheme.{u} => ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S)) : Type (u + 1))) hSchemeEq) Qy.fiber⟩, by
        calc (schemeOverStack (Over.mk (Limits.terminal.from Ua))).str
              (cast (congrArg (fun S : Scheme.{u} => ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S)) : Type (u + 1))) hSchemeEq) Qy.fiber)
            = cast (congrArg (fun S : Scheme.{u} => S ⟶ ⊤_ Scheme.{u}) hSchemeEq)
                ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).str Qy.fiber) :=
              cast_str hSchemeEq Qy.fiber
          _ = eqToHom hSchemeEq.symm ≫ Qy.base.hom.hom := by
              rw [Qy.str_eq]; exact cast_hom hSchemeEq Qy.base.hom.hom
          _ = ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
                (Limits.terminal.from T)).hom).obj V).hom.hom :=
              eqToHom_cast_hom hbaseEq⟩ with hyToDef
    set Py := StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB yTo with hPyDef
    have hPy : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.obj Py =
        (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj V :=
      StacksBridge.toCatFiberedInGroupoids_p_obj B (⊤_ Scheme.{u}) hSB yTo
    have hFiberHeq : HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y).fiber Qy.fiber :=
      HEq.rfl
    have hToObjEq : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y =
        incl𝒰.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Py) := by
      have hPyTo : (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Py = yTo :=
        StacksBridge.toCatFiberedInGroupoidsToObj_obj B (⊤_ Scheme.{u}) hSB yTo
      rw [hPyTo, hincl𝒰obj]
      apply toObj_ext
      · calc ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y).base
            = (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p.obj Q.y :=
              (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB' Q.y).symm
          _ = Q.base := Q.hy
          _ = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
                (Limits.terminal.from T)).hom).obj V) := hQbase
          _ = inclTop.obj yTo.base := rfl
      · show HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y).fiber
          (cast (congrArg (fun S : Scheme.{u} => ((schemeOverStack (Over.mk (Limits.terminal.from Ua))).X.toSchPseudofunctor.obj (.mk (op S)) : Type (u + 1))) hSchemeEq) Qy.fiber)
        exact hFiberHeq.trans (heq_cast hSchemeEq Qy.fiber).symm
    have hQy : Q.y = inclTot𝒰.obj Py := by
      calc Q.y = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
            ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Q.y) :=
            (StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' Q.y).symm
        _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
            (incl𝒰.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj Py)) :=
            congrArg _ hToObjEq
        _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
            ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (inclTot𝒰.obj Py)) :=
            congrArg _ (Functor.congr_obj hinclTot𝒰comp Py).symm
        _ = inclTot𝒰.obj Py :=
            StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _
    set QisoP : inclTot𝒳.obj (y0.obj V) ≅ inclTot𝒳.obj (pBmap.obj Py) :=
      (eqToIso (Functor.congr_obj hpt V)).symm.trans
        ((eqToIso (congrArg y'.obj hQx)).symm.trans
          (Q.iso.trans ((eqToIso (congrArg pB'map.obj hQy)).trans
            (eqToIso (Functor.congr_obj hcomm Py))))) with hQisoPdef
    set Piso := hinclTot𝒳FF.preimageIso QisoP with hPisoDef
    have hmapiso : inclTot𝒳.mapIso Piso = QisoP := by
      apply Iso.ext
      simp only [CategoryTheory.Functor.mapIso_hom,
        CategoryTheory.Functor.FullyFaithful.preimageIso_hom]
      exact hinclTot𝒳FF.map_preimage _
    have hmapisoHom : inclTot𝒳.map Piso.hom = QisoP.hom := by
      rw [← CategoryTheory.Functor.mapIso_hom, hmapiso]
    have hmapisoInv : inclTot𝒳.map Piso.inv = QisoP.inv := by
      rw [← CategoryTheory.Functor.mapIso_inv, hmapiso]
    have hPvertical : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p.IsHomLift
        (𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj V))
        Piso.hom := by
      haveI := Q.vertical
      have hcod : (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p.obj
          (pBmap.obj Py) =
          (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj V := by
        apply hinclTop_obj_inj
        calc inclTop.obj ((StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p.obj
              (pBmap.obj Py))
            = (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p.obj
                (inclTot𝒳.obj (pBmap.obj Py)) :=
              (Functor.congr_obj hinclTot𝒳over (pBmap.obj Py)).symm
          _ = (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p.obj
                (pB'map.obj Q.y) :=
              congrArg _ ((Functor.congr_obj hcomm Py).symm.trans (congrArg pB'map.obj hQy.symm))
          _ = Q.base := IsHomLift.codomain_eq _ (𝟙 Q.base) Q.iso.hom
          _ = inclTop.obj ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
                (Limits.terminal.from T)).hom).obj V) := hQbase
      refine IsHomLift.of_fac' (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        (𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj V))
        Piso.hom (Functor.congr_obj hy0 V) hcod ?_
      apply hTopFaithful.map_injective
      have hcong := Functor.congr_hom hinclTot𝒳over Piso.hom
      simp only [Functor.comp_map] at hcong
      calc inclTop.map ((StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p.map
              Piso.hom)
          = eqToHom (Functor.congr_obj hinclTot𝒳over (y0.obj V)).symm ≫
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p.map
                (inclTot𝒳.map Piso.hom) ≫
              eqToHom (Functor.congr_obj hinclTot𝒳over (pBmap.obj Py)) := by
            rw [hcong]
            simp [eqToHom_trans, Category.assoc]
            rfl
        _ = eqToHom (Functor.congr_obj hinclTot𝒳over (y0.obj V)).symm ≫
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p.map
                QisoP.hom ≫
              eqToHom (Functor.congr_obj hinclTot𝒳over (pBmap.obj Py)) := by
            rw [hmapisoHom]
        _ = inclTop.map (eqToHom (Functor.congr_obj hy0 V) ≫
              𝟙 ((Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
                (Limits.terminal.from T)).hom).obj V) ≫ eqToHom hcod.symm) := by
            simp only [hQisoPdef, Iso.trans_hom, eqToIso.hom, eqToIso.inv, Iso.symm_hom,
              Functor.map_comp, eqToHom_map,
              IsHomLift.fac' (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
                (𝟙 Q.base) Q.iso.hom,
              inclTop.map_id, hinclTop, hQbase, eqToHom_trans, eqToHom_trans_assoc, Category.assoc,
              Category.comp_id, Category.id_comp]
    refine ⟨⟨(Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom).obj V, V,
      Py, rfl, hPy, Piso, hPvertical⟩, ?_, rfl⟩
    apply Stacks.CategoryTheory.TwoFibreProductOver.ext_of_heq_iso
    · exact hQbase.symm
    · exact hQx.symm
    · exact hQy.symm
    · apply iso_heq_of_hom_inv_heq (congrArg y'.obj hQx.symm) (congrArg pB'map.obj hQy.symm)
      · rw [hI_iso_hom, hmapisoHom]
        simp [hQisoPdef, eqToHom_trans, Category.assoc]
      · rw [hI_iso_inv, hmapisoInv]
        simp [hQisoPdef, eqToHom_trans, Category.assoc]
  -- The composite of restrictions at the level of categories of elements.
  let θ := E0.inv.functor ⋙ I ⋙ E'.hom.functor
  have hθdef : θ = E0.inv.functor ⋙ I ⋙ E'.hom.functor := rfl
  have hI_fst : I ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst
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
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)) ⋙ inclT :=
    CategoryTheory.Functor.ext (fun P => rfl) (fun P Q φ => rfl)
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
          rw [hI_fst]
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
  have hθbase : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
      (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
      (θ.obj ⟨X.unop, CategoryTheory.Discrete.mk x⟩).base = inclT.obj X.unop :=
    fun X x => Functor.congr_obj hθ ⟨X.unop, CategoryTheory.Discrete.mk x⟩
  have hI_iso_hom' : ∀ P, (I.obj P).iso.hom =
      eqToHom (congrArg y'.obj (hI_x P)) ≫ eqToHom (Functor.congr_obj hpt P.x) ≫
        inclTot𝒳.map P.iso.hom ≫ eqToHom (Functor.congr_obj hcomm P.y).symm ≫
        eqToHom ((congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P)).symm) := by
    intro P
    rw [hI_iso_hom P]
    have hx1 : congrArg y'.obj (hI_x P) = rfl := rfl
    have hy1 : congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)).obj (hI_y P) = rfl := rfl
    simp only [hx1, hy1, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hθdef] at hθbase
  refine ⟨inclTot𝒰, incl𝒰, inclTot𝒳, incl𝒳, I, hpt, hcomm, hI_x, hI_y, hIFF, hinclTot𝒰comp,
    hfiber𝒰, hinclTot𝒳comp, hincl𝒳fiber, hI_iso_hom', hI_fst, ?_, hlift⟩
  intro X x
  exact hθbase X x

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_restrict_g"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaRestrictG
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
      ∃ I : Stacks.CategoryTheory.TwoFibreProductOver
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
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)),
      ∃ hbase : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
          (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
          (E'.hom.functor.obj (I.obj (E0.inv.functor.obj
            ⟨X.unop, CategoryTheory.Discrete.mk x⟩))).base =
            (Stacks.AlgebraicGeometry.inclusionOver hBB' T hT).obj X.unop,
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
          (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
          (g.hom.app X x).1 =
            (Stacks.CategoryTheory.PresheafOfCategories.elementOf
              (StacksBridge.spaceRestriction B' T hT' F q).toFunctor (hbase X x)).1) ∧
      (∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj (I.obj P).y).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj P.y).fiber) ∧
      (∀ P, HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (I.obj P).iso.hom).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map P.iso.hom).fiber) := by
  obtain ⟨inclTot𝒰, incl𝒰, inclTot𝒳, incl𝒳, I, hpt, hcomm, hI_x, hI_y, hIFF, hinclTot𝒰comp,
    hfiber𝒰, hinclTot𝒳comp, hincl𝒳fiber, hI_iso_hom', hI_fst, hθbase, hlift⟩ :=
    fibrePinSigmaRestrictGCore W0 Ua p 𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 F hF q π hπ
      y0 hy0 hylink0 hy0eq E0 B' hSB' hBB' hT' y' hy' hylink' hy'eq E'
  obtain ⟨gHom, hgformula, gInv, gInvElem, hgInvElemEq, hgInvElemProps⟩ :=
    fibrePinSigmaRestrictGStage1 Ua 𝒳 pOver B hSB T hT F q y0 E0 B' hSB' hBB' hT' y' E'
      I hI_x hI_fst hθbase hlift hIFF
  obtain ⟨hgi1, hgi2⟩ :=
    fibrePinSigmaRestrictGStage2 Ua 𝒳 pOver B hSB T hT F q y0 E0 B' hSB' hBB' hT' y' E'
      I hI_x hI_fst hθbase hIFF
      gHom gInv hgformula gInvElem hgInvElemEq hgInvElemProps
  have hIy :=
    fibrePinSigmaRestrictGStage3a Ua 𝒳 pOver B hSB T hT y0 B' hSB' hBB' hT' y'
      I inclTot𝒰 incl𝒰 hinclTot𝒰comp hfiber𝒰 hI_y
  have hIiso :=
    fibrePinSigmaRestrictGStage3b Ua 𝒳 pOver B hSB T hT y0 B' hSB' hBB' hT' y'
      I inclTot𝒳 incl𝒳 hinclTot𝒳comp hincl𝒳fiber inclTot𝒰 hpt hcomm hI_x hI_y hI_iso_hom'
  refine ⟨⟨gHom, gInv, hgi1, hgi2⟩, I, ?_, hgformula, hIy, hIiso⟩
  exact hθbase

end HodgeAtoms.Stack
