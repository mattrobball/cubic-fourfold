module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-! ### Part 2: Finite-limit-preserving extension and uniqueness on slice topoi -/

section SliceLeftExactExtension

/-- Projection functor `E ↦ (E × G, snd)` into `Over G`. -/
def overProdFunctor {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] (G : 𝒞) : 𝒞 ⥤ Over G where
  obj E := Over.mk (Limits.prod.snd : E ⨯ G ⟶ G)
  map f := Over.homMk (Limits.prod.map f (𝟙 G)) (by simp)
  map_id E := by ext; simp
  map_comp f g := by ext; simp

/-- The diagonal section `⊤_(Over G) ⟶ (G × G, snd)`. -/
def overDiagSection {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] (G : 𝒞) :
    ⊤_ (Over G) ⟶ (overProdFunctor G).obj G :=
  Over.mkIdTerminal.from _ ≫ Over.homMk (Limits.prod.lift (𝟙 G) (𝟙 G)) (by simp [overProdFunctor])

/-- Canonical equalizer inclusion `X ⟶ (X.left × G, snd)` in `Over G`. -/
def overFiberIncl {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] {G : 𝒞} (X : Over G) :
    X ⟶ (overProdFunctor G).obj X.left :=
  Over.homMk (Limits.prod.lift (𝟙 X.left) X.hom) (by simp [overProdFunctor])

/-- Tautological map `(E × G, snd) ⟶ (G × G, snd)` via the terminal object and diagonal. -/
def overTautMap {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] (G : 𝒞) (E : 𝒞) :
    (overProdFunctor G).obj E ⟶ (overProdFunctor G).obj G :=
  terminal.from ((overProdFunctor G).obj E) ≫ overDiagSection G

theorem overFiberIncl_cond {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] {G : 𝒞} (X : Over G) :
    overFiberIncl X ≫ (overProdFunctor G).map X.hom =
      overFiberIncl X ≫ overTautMap G X.left := by
  refine Over.OverMorphism.ext ?_
  have hw := Over.w (overFiberIncl X ≫ terminal.from _ ≫ Over.mkIdTerminal.from _)
  apply Limits.prod.hom_ext
  · simp only [Over.comp_left, overFiberIncl, overProdFunctor, overTautMap, overDiagSection,
      Over.homMk_left, Category.assoc, Limits.prod.map_fst, Limits.prod.lift_fst,
      Limits.prod.lift_fst_assoc, Category.id_comp]
    simpa only [Over.comp_left, overFiberIncl, overProdFunctor, Over.homMk_left,
      Over.mk_hom, Category.assoc] using hw.symm
  · simp only [Over.comp_left, overFiberIncl, overProdFunctor, overTautMap, overDiagSection,
      Over.homMk_left, Category.assoc, Limits.prod.map_snd, Limits.prod.lift_snd, Category.comp_id]
    simpa only [Over.comp_left, overFiberIncl, overProdFunctor, Over.homMk_left,
      Over.mk_hom, Category.assoc] using hw.symm

/-- Every object `X : Over G` is the equalizer of `overProdFunctor.map X.hom`
and `overTautMap G X.left`. -/
def isLimitOverFiberFork {𝒞 : Type*} [Category 𝒞] [HasFiniteLimits 𝒞] {G : 𝒞} (X : Over G) :
    IsLimit (Fork.ofι (overFiberIncl X) (overFiberIncl_cond X)) :=
  Fork.IsLimit.mk' _ fun s => by
    have hcond : s.ι.left ≫ Limits.prod.fst ≫ X.hom = s.ι.left ≫ Limits.prod.snd := by
      have hc := congrArg (fun m : s.pt ⟶ (overProdFunctor G).obj G =>
        m.left ≫ Limits.prod.fst) s.condition
      simp only [Over.comp_left] at hc
      dsimp only [overProdFunctor] at hc
      rw [Category.assoc, Category.assoc] at hc
      have hl : ((overProdFunctor G).map X.hom).left ≫ Limits.prod.fst =
          Limits.prod.fst ≫ X.hom := by
        simp [overProdFunctor]
      have hr : (overTautMap G X.left).left ≫ Limits.prod.fst = Limits.prod.snd := by
        dsimp only [overTautMap, overDiagSection]
        simp only [Over.comp_left, Category.assoc, Over.homMk_left, Limits.prod.lift_fst]
        have hw := Over.w (terminal.from ((overProdFunctor G).obj X.left) ≫
          Over.mkIdTerminal.from (⊤_ (Over G)))
        simp [overProdFunctor] at hw ⊢
      dsimp only [overProdFunctor] at hl hr
      rw [hl, hr] at hc
      exact hc
    refine ⟨Over.homMk (s.ι.left ≫ Limits.prod.fst) (by
        dsimp only [Fork.ofι_pt]
        rw [Category.assoc, hcond]
        have hw := Over.w s.ι
        simpa [overProdFunctor] using hw), ?_, ?_⟩
    · refine Over.OverMorphism.ext ?_
      dsimp only [Fork.ι_ofι, overFiberIncl, Over.comp_left, Over.homMk_left]
      apply Limits.prod.hom_ext
      · simp
      · simpa only [Category.assoc, Limits.prod.lift_snd] using hcond
    · intro m hm
      refine Over.OverMorphism.ext ?_
      have h1 := congrArg (fun k : s.pt ⟶ (overProdFunctor G).obj X.left =>
        k.left ≫ Limits.prod.fst) hm
      dsimp only [Fork.ι_ofι, overFiberIncl, Over.comp_left, Over.homMk_left] at h1
      simpa using h1

/-- Two finite-limit-preserving functors `A, B : Over G ⥤ 𝒯` equipped with an isomorphism
`α : overProdFunctor G ⋙ A ≅ overProdFunctor G ⋙ B` preserving the diagonal section
extend uniquely to a natural isomorphism `A ≅ B` restricting to `α`. -/
def overLeftExactExtendIso {𝒞 𝒯 : Type*} [Category 𝒞] [Category 𝒯] [HasFiniteLimits 𝒞]
    (G : 𝒞) (A B : Over G ⥤ 𝒯) [PreservesFiniteLimits A] [PreservesFiniteLimits B]
    (α : overProdFunctor G ⋙ A ≅ overProdFunctor G ⋙ B)
    (hΔ : A.map (overDiagSection G) ≫ α.hom.app G =
      ((terminalIsTerminal.isTerminalObj B).from _) ≫ B.map (overDiagSection G)) :
    A ≅ B := by
  have hTaut : ∀ E : 𝒞,
      A.map (overTautMap G E) ≫ α.hom.app G = α.hom.app E ≫ B.map (overTautMap G E) := by
    intro E
    dsimp only [overTautMap]
    rw [A.map_comp, Category.assoc, hΔ, ← Category.assoc, B.map_comp, ← Category.assoc]
    congr 1
    exact (terminalIsTerminal.isTerminalObj B).hom_ext _ _
  have hTautInv : ∀ E : 𝒞,
      B.map (overTautMap G E) ≫ α.inv.app G = α.inv.app E ≫ A.map (overTautMap G E) := by
    intro E
    rw [← cancel_epi (α.hom.app E), ← Category.assoc, ← hTaut E, Category.assoc,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
    dsimp only [Functor.comp_obj]
    exact Category.comp_id _
  have hMap : ∀ {E E' : 𝒞} (f : E ⟶ E'),
      A.map ((overProdFunctor G).map f) ≫ α.hom.app E' =
        α.hom.app E ≫ B.map ((overProdFunctor G).map f) := fun f => by
    simpa only [Functor.comp_map] using α.hom.naturality f
  have hMapInv : ∀ {E E' : 𝒞} (f : E ⟶ E'),
      B.map ((overProdFunctor G).map f) ≫ α.inv.app E' =
        α.inv.app E ≫ A.map ((overProdFunctor G).map f) := fun f => by
    simpa only [Functor.comp_map] using α.inv.naturality f
  let limA (X : Over G) := isLimitForkMapOfIsLimit A _ (isLimitOverFiberFork X)
  let limB (X : Over G) := isLimitForkMapOfIsLimit B _ (isLimitOverFiberFork X)
  let homObj (X : Over G) : A.obj X ⟶ B.obj X :=
    Fork.IsLimit.lift (limB X) (A.map (overFiberIncl X) ≫ α.hom.app X.left) (by
      simp only [Category.assoc]
      rw [← hMap X.hom, ← hTaut X.left, ← Category.assoc, ← Category.assoc,
        ← A.map_comp, ← A.map_comp, overFiberIncl_cond])
  let invObj (X : Over G) : B.obj X ⟶ A.obj X :=
    Fork.IsLimit.lift (limA X) (B.map (overFiberIncl X) ≫ α.inv.app X.left) (by
      simp only [Category.assoc]
      rw [← hMapInv X.hom, ← hTautInv X.left, ← Category.assoc, ← Category.assoc,
        ← B.map_comp, ← B.map_comp, overFiberIncl_cond])
  have hHomEq (X : Over G) :
      homObj X ≫ B.map (overFiberIncl X) = A.map (overFiberIncl X) ≫ α.hom.app X.left :=
    Fork.IsLimit.lift_ι (limB X)
  have hInvEq (X : Over G) :
      invObj X ≫ A.map (overFiberIncl X) = B.map (overFiberIncl X) ≫ α.inv.app X.left :=
    Fork.IsLimit.lift_ι (limA X)
  refine NatIso.ofComponents (fun X =>
    { hom := homObj X
      inv := invObj X
      hom_inv_id := Fork.IsLimit.hom_ext (limA X) (by
        dsimp only [Fork.ι_ofι]
        rw [Category.assoc, hInvEq, ← Category.assoc (homObj X), hHomEq,
          Category.assoc, Iso.hom_inv_id_app]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id, Category.id_comp])
      inv_hom_id := Fork.IsLimit.hom_ext (limB X) (by
        dsimp only [Fork.ι_ofι]
        rw [Category.assoc, hHomEq, ← Category.assoc (invObj X), hInvEq,
          Category.assoc, Iso.inv_hom_id_app]
        dsimp only [Functor.comp_obj]
        rw [Category.comp_id, Category.id_comp]) })
    (fun {X Y} f => Fork.IsLimit.hom_ext (limB Y) (by
      have hincl : f ≫ overFiberIncl Y = overFiberIncl X ≫ (overProdFunctor G).map f.left := by
        refine Over.OverMorphism.ext ?_
        dsimp only [overFiberIncl, overProdFunctor, Over.comp_left, Over.homMk_left]
        apply Limits.prod.hom_ext <;> simp
      dsimp only [Fork.ι_ofι]
      rw [Category.assoc, hHomEq, ← A.map_comp_assoc, hincl, A.map_comp_assoc, hMap f.left,
        Category.assoc, ← B.map_comp, hincl, B.map_comp, ← Category.assoc (homObj X), hHomEq,
        Category.assoc]))

/-- `overLeftExactExtendIso` restricts along `overProdFunctor G` to `α`. -/
theorem overLeftExactExtendIso_whiskerLeft {𝒞 𝒯 : Type*} [Category 𝒞] [Category 𝒯]
    [HasFiniteLimits 𝒞] (G : 𝒞) (A B : Over G ⥤ 𝒯)
    [PreservesFiniteLimits A] [PreservesFiniteLimits B]
    (α : overProdFunctor G ⋙ A ≅ overProdFunctor G ⋙ B)
    (hΔ : A.map (overDiagSection G) ≫ α.hom.app G =
      ((terminalIsTerminal.isTerminalObj B).from _) ≫ B.map (overDiagSection G)) :
    Functor.isoWhiskerLeft (overProdFunctor G) (overLeftExactExtendIso G A B α hΔ) = α := by
  apply Iso.ext; apply NatTrans.ext; funext E
  let Φ := overLeftExactExtendIso G A B α hΔ
  let X := (overProdFunctor G).obj E
  have hret : overFiberIncl X ≫ (overProdFunctor G).map (Limits.prod.fst : E ⨯ G ⟶ E) = 𝟙 X := by
    refine Over.OverMorphism.ext ?_
    dsimp only [X, overFiberIncl, overProdFunctor, Over.comp_left, Over.homMk_left, Over.id_left]
    apply Limits.prod.hom_ext <;> simp
  have hHom : Φ.hom.app X ≫ B.map (overFiberIncl X) = A.map (overFiberIncl X) ≫ α.hom.app (E ⨯ G) :=
    Fork.IsLimit.lift_ι (isLimitForkMapOfIsLimit B _ (isLimitOverFiberFork X))
  have hnat : α.hom.app (E ⨯ G) ≫ B.map ((overProdFunctor G).map Limits.prod.fst) =
      A.map ((overProdFunctor G).map Limits.prod.fst) ≫ α.hom.app E := by
    simpa only [Functor.comp_map] using (α.hom.naturality (Limits.prod.fst : E ⨯ G ⟶ E)).symm
  calc Φ.hom.app X
      = Φ.hom.app X ≫ B.map (𝟙 X) := by rw [B.map_id, Category.comp_id]
    _ = Φ.hom.app X ≫ B.map (overFiberIncl X) ≫
          B.map ((overProdFunctor G).map Limits.prod.fst) := by
        rw [← B.map_comp, hret]
    _ = A.map (overFiberIncl X) ≫ α.hom.app (E ⨯ G) ≫
          B.map ((overProdFunctor G).map Limits.prod.fst) := by
        rw [← Category.assoc, hHom, Category.assoc]
    _ = A.map (overFiberIncl X) ≫ A.map ((overProdFunctor G).map Limits.prod.fst) ≫
          α.hom.app E := by
        rw [hnat]
    _ = A.map (𝟙 X) ≫ α.hom.app E := by
        rw [← Category.assoc, ← A.map_comp, hret]
    _ = α.hom.app E := by rw [A.map_id, Category.id_comp]

/-- Natural isomorphism `toOver G ≅ overProdFunctor G` on sheaves of sets. -/
private def toOverIsoOverProd {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (G : Sheaf J (Type w)) :
    toOver G ≅ overProdFunctor G :=
  NatIso.ofComponents
    (fun E => Over.isoMk
      (Limits.IsLimit.conePointUniqueUpToIso
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct E G)
        (limit.isLimit _))
      (by ext X s; simp [overProdFunctor, toOver]))
    (by
      intro E E' f
      have h1 : ∀ (A : Sheaf J (Type w)),
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct A G)
            (limit.isLimit _)).hom ≫ Limits.prod.fst =
          CartesianMonoidalCategory.fst A G := by
        intro A
        rw [show Limits.prod.fst = limit.π (pair A G) ⟨WalkingPair.left⟩ from rfl,
          limit.conePointUniqueUpToIso_hom_comp]
        simp
      have h2 : ∀ (A : Sheaf J (Type w)),
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct A G)
            (limit.isLimit _)).hom ≫ Limits.prod.snd =
          CartesianMonoidalCategory.snd A G := by
        intro A
        rw [show Limits.prod.snd = limit.π (pair A G) ⟨WalkingPair.right⟩ from rfl,
          limit.conePointUniqueUpToIso_hom_comp]
        simp
      refine Over.OverMorphism.ext ?_
      apply Limits.prod.hom_ext
      · simp only [Over.comp_left]
        change ((toOver G).map f).left ≫
            (Limits.IsLimit.conePointUniqueUpToIso
              (CartesianMonoidalCategory.tensorProductIsBinaryProduct E' G)
              (limit.isLimit (pair E' G))).hom ≫ Limits.prod.fst =
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct E G)
            (limit.isLimit (pair E G))).hom ≫ Limits.prod.map f (𝟙 G) ≫ Limits.prod.fst
        rw [h1 E', Limits.prod.map_fst, ← Category.assoc, h1 E]
        exact CartesianMonoidalCategory.whiskerRight_fst f G
      · simp only [Over.comp_left]
        change ((toOver G).map f).left ≫
            (Limits.IsLimit.conePointUniqueUpToIso
              (CartesianMonoidalCategory.tensorProductIsBinaryProduct E' G)
              (limit.isLimit (pair E' G))).hom ≫ Limits.prod.snd =
          (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct E G)
            (limit.isLimit (pair E G))).hom ≫ Limits.prod.map f (𝟙 G) ≫ Limits.prod.snd
        rw [h2 E', Limits.prod.map_snd, Category.comp_id, h2 E]
        exact CartesianMonoidalCategory.whiskerRight_snd f G)

/-- Under `sheafFunctorToOver`, the tautological section `t` corresponds to `overDiagSection`. -/
private theorem sliceCanonicalSection {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] (U : C)
    (r : GeometricMorphism J (J.over U))
    (e : r.L ≅ J.overPullback (Type w) U)
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      r.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (hTaut : ∀ (B : Over U) x,
      ((t ≫ e.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hTop : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w))) ≅
      ⊤_ (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) :
    hTop.inv ≫ (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
        (t ≫ e.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
      ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
        toOverIsoOverProd ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      overDiagSection ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) := by
  let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  have : IsIso (⊤_ (Over Uhat)).hom := by
    have h : (⊤_ (Over Uhat)).hom =
        (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal).hom.left := by
      rw [← Over.w (terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal).hom]
      simp
    rw [h]
    infer_instance
  have hinj : ∀ {F G : Sheaf J (Type w)} (i : F ≅ G) (V : Cᵒᵖ) {a b : F.obj.obj V},
      i.hom.hom.app V a = i.hom.hom.app V b → a = b := by
    intro F G i V a b hab
    have h := congrArg (i.inv.hom.app V) hab
    have e1 : ∀ x, i.inv.hom.app V (i.hom.hom.app V x) = x := fun x => by
      have hx : ((i.hom ≫ i.inv).hom.app V) x = x := by rw [Iso.hom_inv_id]; rfl
      exact hx
    rw [e1, e1] at h
    exact h
  have hnat : ∀ {P Q : Cᵒᵖ ⥤ Type w} (φ : P ⟶ Q) (V : Cᵒᵖ) (s : P.obj V),
      ((presheafToSheaf J (Type w)).map φ).hom.app V ((toSheafify J P).app V s) =
        (toSheafify J Q).app V (φ.app V s) := fun φ V s =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J φ) V) s).symm
  have hnat2 : ∀ (F : Sheaf J (Type w)) (V : Cᵒᵖ) (s : F.obj.obj V),
      ((sheafificationAdjunction J (Type w)).counit.app F).hom.app V
        ((toSheafify J F.obj).app V s) = s := fun F V s =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafificationAdjunction J (Type w)).right_triangle_components F) V) s
  have hTopHom : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w)))).hom =
      hTop.hom.left ≫ (⊤_ (Over Uhat)).hom :=
    (Over.w hTop.hom).symm
  have hinvhomleft : hTop.inv.left ≫ hTop.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  refine Over.OverMorphism.ext ?_
  simp only [Over.comp_left, overDiagSection, Over.mkIdTerminal_from_left, Over.homMk_left]
  apply Limits.prod.hom_ext
  · have hκfst : (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
          toOverIsoOverProd Uhat).hom.app Uhat).left ≫ Limits.prod.fst =
      (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
          ((J.overPullback (Type w) U).obj Uhat) ≫
        ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat := by
      have htoFst : ((toOverIsoOverProd Uhat).hom.app Uhat).left ≫ Limits.prod.fst =
          CartesianMonoidalCategory.fst Uhat Uhat := by
        change (Limits.IsLimit.conePointUniqueUpToIso
            (CartesianMonoidalCategory.tensorProductIsBinaryProduct Uhat Uhat)
            (limit.isLimit _)).hom ≫ Limits.prod.fst = _
        rw [show Limits.prod.fst = limit.π (pair Uhat Uhat) ⟨WalkingPair.left⟩ from rfl,
          limit.conePointUniqueUpToIso_hom_comp]
        simp
      calc (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
              toOverIsoOverProd Uhat).hom.app Uhat).left ≫ Limits.prod.fst
          = ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app Uhat).left ≫
              (((toOverIsoOverProd Uhat).hom.app Uhat).left ≫ Limits.prod.fst) := Category.assoc _ _ _
        _ = ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app Uhat).left ≫
              CartesianMonoidalCategory.fst _ _ := by rw [htoFst]
        _ = _ := Stacks.CategoryTheory.OverShriek.left_overPullbackCompSheafFunctorToOverIso_hom_app_comp_fst J _
    simp only [Category.assoc, Limits.prod.lift_fst]
    dsimp only [Uhat] at hκfst ⊢
    rw [hκfst]
    erw [Category.comp_id]
    apply (cancel_epi ((asIso (⊤_ (Over Uhat)).hom).inv)).1
    have hinvhom : (asIso (⊤_ (Over Uhat)).hom).inv ≫ (⊤_ (Over Uhat)).hom = 𝟙 _ := by
      simp
    rw [hinvhom]
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ Uhat.property
    ext V s
    set x := (((asIso (⊤_ (Over Uhat)).hom).inv).hom.app V ((toSheafify J (yoneda.obj U)).app V s)) with hx
    have hhom : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
          (⊤_ (Sheaf (J.over U) (Type w)))).hom =
        (presheafToSheaf J (Type w)).map (Stacks.CategoryTheory.OverShriek.presheafToYoneda
          ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) := by
      simp [Stacks.CategoryTheory.OverShriek.sheafFunctorToOver,
        Stacks.CategoryTheory.OverShriek.presheafFunctorToOver,
        CategoryTheory.Functor.toOver, CategoryTheory.Functor.toCostructuredArrow]
    let ptTop := (terminalIsTerminal.isTerminalObj
      (sheafToPresheaf (J.over U) (Type w) ⋙ (evaluation ((Over U)ᵒᵖ) (Type w)).obj (op (Over.mk s)))
      (⊤_ (Sheaf (J.over U) (Type w)))).from PUnit PUnit.unit
    have hstep1 : hTop.inv.left.hom.app V x =
        (toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf
          ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))))).app V
          ⟨s, ptTop⟩ := by
      haveI : IsIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
          (⊤_ (Sheaf (J.over U) (Type w)))).hom := by rw [hTopHom]; infer_instance
      apply hinj (asIso ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        (⊤_ (Sheaf (J.over U) (Type w)))).hom) V
      have hleft : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
            (⊤_ (Sheaf (J.over U) (Type w)))).hom).hom.app V (hTop.inv.left.hom.app V x) =
          (toSheafify J (yoneda.obj U)).app V s := by
        have hw : ((hTop.hom.left ≫ (⊤_ (Over Uhat)).hom).hom.app V) (hTop.inv.left.hom.app V x) =
            (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
              (⊤_ (Sheaf (J.over U) (Type w)))).hom).hom.app V (hTop.inv.left.hom.app V x) := by
          rw [Over.w hTop.hom]
        have hh : hTop.hom.left.hom.app V (hTop.inv.left.hom.app V x) = x := by
          have h2 : ((hTop.inv.left ≫ hTop.hom.left).hom.app V) x = x := by rw [hinvhomleft]; rfl
          exact h2
        have hi : (⊤_ (Over Uhat)).hom.hom.app V x = (toSheafify J (yoneda.obj U)).app V s := by
          have h3 : ((((asIso (⊤_ (Over Uhat)).hom).inv ≫ (asIso (⊤_ (Over Uhat)).hom).hom).hom.app V)
              ((toSheafify J (yoneda.obj U)).app V s)) = (toSheafify J (yoneda.obj U)).app V s := by
            rw [Iso.inv_hom_id]; rfl
          exact h3
        calc _ = (⊤_ (Over Uhat)).hom.hom.app V (hTop.hom.left.hom.app V (hTop.inv.left.hom.app V x)) := hw.symm
          _ = (⊤_ (Over Uhat)).hom.hom.app V x := by rw [hh]
          _ = (toSheafify J (yoneda.obj U)).app V s := hi
      exact hleft.trans (by
        simp only [hhom]
        exact (hnat (Stacks.CategoryTheory.OverShriek.presheafToYoneda
          ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w))))) V
          ⟨s, ptTop⟩).symm)
    have hmap : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
          (t ≫ e.hom.app Uhat)).left =
        (presheafToSheaf J (Type w)).map ((Stacks.CategoryTheory.OverShriek.presheafFunctor (U := U)).map
          ((sheafToPresheaf (J.over U) (Type w)).map (t ≫ e.hom.app Uhat))) := by
      simp [Stacks.CategoryTheory.OverShriek.sheafFunctorToOver,
        Stacks.CategoryTheory.OverShriek.presheafFunctorToOver,
        CategoryTheory.Functor.toOver, CategoryTheory.Functor.toCostructuredArrow]
    have hstep2 : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
          (t ≫ e.hom.app Uhat)).left).hom.app V
        ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf
          ((sheafToPresheaf (J.over U) (Type w)).obj (⊤_ (Sheaf (J.over U) (Type w)))))).app V
          ⟨s, ptTop⟩) =
        (toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf ((sheafToPresheaf (J.over U) (Type w)).obj
          ((J.overPullback (Type w) U).obj Uhat)))).app V ⟨s, (toSheafify J (yoneda.obj U)).app V s⟩ := by
      rw [hmap]
      have hpair : ((Stacks.CategoryTheory.OverShriek.presheafFunctor (U := U)).map
            ((sheafToPresheaf (J.over U) (Type w)).map (t ≫ e.hom.app Uhat))).app V ⟨s, ptTop⟩ =
          ⟨s, (toSheafify J (yoneda.obj U)).app V s⟩ :=
        congrArg (Sigma.mk s) (hTaut (Over.mk s) ptTop)
      exact (hnat _ V _).trans (congrArg (ConcreteCategory.hom ((toSheafify J
        (Stacks.CategoryTheory.OverShriek.presheaf
          ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj Uhat)))).app V)) hpair)
    have hcomp : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
          ((J.overPullback (Type w) U).obj Uhat) ≫
        ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat =
      ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := U)).comp
        (sheafificationAdjunction J (Type w))).counit.app Uhat := by
      have step1 : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
            ((J.overPullback (Type w) U).obj Uhat) ≫
          ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat =
        (Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app
            ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj Uhat)) ≫
          (((sheafificationAdjunction (J.over U) (Type w)).comp
            ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J)).counit.app Uhat) := by
        change ((Stacks.CategoryTheory.OverShriek.sheafifyNatIso J).inv.app _ ≫ _) ≫ _ = _
        simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, asIso_hom, Category.assoc]
        rw [Adjunction.comp_counit_app]
      rw [step1]
      simp only [Stacks.CategoryTheory.OverShriek.sheafifyNatIso, Adjunction.leftAdjointUniq_inv_app]
      exact Adjunction.leftAdjointUniq_hom_app_counit _ _ _
    have hstep3 : ∀ y : (Stacks.CategoryTheory.OverShriek.presheaf
          ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj Uhat))).obj V,
        y.2 = (toSheafify J (yoneda.obj U)).app V s →
        (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat).hom.app V
          (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
            ((J.overPullback (Type w) U).obj Uhat)).hom.app V
            ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf
              ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj Uhat)))).app V y)) =
          (toSheafify J (yoneda.obj U)).app V s := by
      intro y hy
      have h2 := congrArg (fun α => α.hom.app V ((toSheafify J
        (Stacks.CategoryTheory.OverShriek.presheaf
          ((sheafToPresheaf (J.over U) (Type w)).obj ((J.overPullback (Type w) U).obj Uhat)))).app V y)) hcomp
      refine h2.trans ?_
      rw [Adjunction.comp_counit_app]
      refine (congrArg (fun z => ((sheafificationAdjunction J (Type w)).counit.app Uhat).hom.app V z)
        (hnat _ V y)).trans ?_
      show ((sheafificationAdjunction J (Type w)).counit.app Uhat).hom.app V
          (((toSheafify J ((sheafToPresheaf J (Type w)).obj Uhat)).app V) y.2) =
        (toSheafify J (yoneda.obj U)).app V s
      rw [hy]
      exact hnat2 Uhat V _
    exact (congrArg (fun y => (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
        (t ≫ e.hom.app Uhat)).left ≫
      (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
        ((J.overPullback (Type w) U).obj Uhat) ≫
      ((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat).hom.app V y)
        hstep1).trans
      ((congrArg (fun y => (((Over.forget U).sheafAdjunctionContinuous (Type w) (J.over U) J).counit.app Uhat).hom.app V
        (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso J).hom.app
          ((J.overPullback (Type w) U).obj Uhat)).hom.app V y)) hstep2).trans
        (hstep3 _ rfl))
  · have hsnd : (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
          toOverIsoOverProd Uhat).hom.app Uhat).left ≫ Limits.prod.snd =
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).obj
        ((J.overPullback (Type w) U).obj Uhat)).hom :=
      Over.w (((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J) ≪≫
        toOverIsoOverProd Uhat).hom.app Uhat)
    simp only [Category.assoc, Limits.prod.lift_snd]
    dsimp only [Uhat] at hsnd hTopHom ⊢
    rw [hsnd, Over.w ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).map
      (t ≫ e.hom.app Uhat)), hTopHom, ← Category.assoc, hinvhomleft, Category.id_comp]
    exact (Category.comp_id _).symm

/-- Extension of an isomorphism of finite-limit-preserving functors out of `Sheaf (J.over U) (Type w)`
from their restriction along `r.L` and compatibility on the tautological section `t`. -/
theorem sliceLeftExactExtendIso {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)] (U : C)
    (r : GeometricMorphism J (J.over U))
    (e : r.L ≅ J.overPullback (Type w) U)
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      r.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (hTaut : ∀ (B : Over U) x,
      ((t ≫ e.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    {𝒯 : Type*} [Category 𝒯]
    (A B : Sheaf (J.over U) (Type w) ⥤ 𝒯)
    [PreservesFiniteLimits A] [PreservesFiniteLimits B]
    (α : r.L ⋙ A ≅ r.L ⋙ B)
    (hτ : A.map t ≫ α.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      (terminalIsTerminal.isTerminalObj B).from _ ≫ B.map t) :
    ∃ Φ : A ≅ B, Functor.isoWhiskerLeft r.L Φ = α := by
  let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  let E := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence
  let κ : J.overPullback (Type w) U ⋙ E.functor ≅ overProdFunctor Uhat :=
    Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J ≪≫
      toOverIsoOverProd Uhat
  let hTop : E.functor.obj (⊤_ (Sheaf (J.over U) (Type w))) ≅ ⊤_ (Over Uhat) :=
    (terminalIsTerminal.isTerminalObj E.functor).uniqueUpToIso terminalIsTerminal
  have hCan := sliceCanonicalSection U r e t hTaut hTop
  let A' : Over Uhat ⥤ 𝒯 := E.inverse ⋙ A
  let B' : Over Uhat ⥤ 𝒯 := E.inverse ⋙ B
  let _ : PreservesFiniteLimits A' := comp_preservesFiniteLimits E.inverse A
  let _ : PreservesFiniteLimits B' := comp_preservesFiniteLimits E.inverse B
  -- Equivalence bridge `σ : overProdFunctor Uhat ⋙ E.inverse ≅ r.L`
  let σ : overProdFunctor Uhat ⋙ E.inverse ≅ r.L :=
    Functor.isoWhiskerRight κ.symm E.inverse ≪≫
      Functor.associator (J.overPullback (Type w) U) E.functor E.inverse ≪≫
      Functor.isoWhiskerLeft (J.overPullback (Type w) U) E.unitIso.symm ≪≫
      Functor.rightUnitor (J.overPullback (Type w) U) ≪≫ e.symm
  let α' : overProdFunctor Uhat ⋙ A' ≅ overProdFunctor Uhat ⋙ B' :=
    (Functor.associator (overProdFunctor Uhat) E.inverse A).symm ≪≫
      Functor.isoWhiskerRight σ A ≪≫ α ≪≫
      Functor.isoWhiskerRight σ.symm B ≪≫
      Functor.associator (overProdFunctor Uhat) E.inverse B
  have hσ_diag : E.inverse.map (overDiagSection Uhat) ≫ σ.hom.app Uhat =
      terminal.from (E.inverse.obj (⊤_ (Over Uhat))) ≫ t := by
    rw [← hCan]
    simp only [σ, κ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Functor.map_comp, Category.id_comp, Category.assoc]
    dsimp only [Uhat]
    rw [← E.inverse.map_comp_assoc
        ((toOverIsoOverProd ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        ((toOverIsoOverProd ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).inv.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), Iso.hom_inv_id_app,
      E.inverse.map_id, Category.id_comp,
      ← E.inverse.map_comp_assoc
        ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
        ((Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso J).inv.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))), Iso.hom_inv_id_app,
      E.inverse.map_id, Category.id_comp]
    have hnat := E.unitIso.inv.naturality (t ≫ e.hom.app Uhat)
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    simp only [Category.assoc, ← E.inverse.map_comp_assoc,
      ← (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver J).map_comp, Category.id_comp]
    simp only [Category.assoc, E.inverse.map_comp]
    rw [← Category.assoc (E.inverse.map
      ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver J).map (t ≫ e.hom.app Uhat)))]
    change E.inverse.map hTop.inv ≫
      (E.inverse.map (E.functor.map (t ≫ e.hom.app Uhat)) ≫
        E.unitIso.inv.app ((J.overPullback (Type w) U).obj Uhat)) ≫ e.inv.app Uhat = _
    simp only [hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  have hΔ : A'.map (overDiagSection Uhat) ≫ α'.hom.app Uhat =
      (terminalIsTerminal.isTerminalObj B').from _ ≫ B'.map (overDiagSection Uhat) := by
    dsimp only [A', B', α', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj]
    simp only [Category.id_comp, Category.comp_id]
    apply (cancel_mono (B.map (σ.hom.app Uhat))).mp
    simp only [Category.assoc, ← B.map_comp, Iso.inv_hom_id_app, B.map_id, Category.comp_id]
    rw [← A.map_comp_assoc, hσ_diag, A.map_comp_assoc, hτ, B.map_comp,
      ← Category.assoc, ← Category.assoc]
    congr 1
    exact (terminalIsTerminal.isTerminalObj B).hom_ext _ _
  let Φ' : A' ≅ B' := overLeftExactExtendIso Uhat A' B' α' hΔ
  let Φ : A ≅ B :=
    (Functor.leftUnitor A).symm ≪≫
      Functor.isoWhiskerRight E.unitIso A ≪≫
      Functor.associator E.functor E.inverse A ≪≫
      Functor.isoWhiskerLeft E.functor Φ' ≪≫
      (Functor.associator E.functor E.inverse B).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm B ≪≫
      Functor.leftUnitor B
  refine ⟨Φ, ?_⟩
  have hΦ' := overLeftExactExtendIso_whiskerLeft Uhat A' B' α' hΔ
  apply Iso.ext; apply NatTrans.ext; funext X
  have hΦ'X : Φ'.hom.app ((overProdFunctor Uhat).obj X) = α'.hom.app X :=
    congrArg (fun η : overProdFunctor Uhat ⋙ A' ≅ overProdFunctor Uhat ⋙ B' =>
      η.hom.app X) hΦ'
  dsimp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Φ, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.id_comp]
  -- Move `E.functor.obj (r.L.obj X)` to `(overProdFunctor Uhat).obj X` using `e` and `κ`
  let fX : E.functor.obj (r.L.obj X) ≅ (overProdFunctor Uhat).obj X :=
    E.functor.mapIso (e.app X) ≪≫ κ.app X
  have hnatΦ' := Φ'.hom.naturality fX.hom
  have hΦ'eq : Φ'.hom.app (E.functor.obj (r.L.obj X)) =
      A'.map fX.hom ≫ Φ'.hom.app ((overProdFunctor Uhat).obj X) ≫ B'.map fX.inv := by
    rw [← Category.assoc, hnatΦ', Category.assoc, ← B'.map_comp, Iso.hom_inv_id, B'.map_id,
      Category.comp_id]
  rw [hΦ'eq]
  dsimp only [A', B', Functor.comp_map, Functor.comp_obj]
  simp only [Category.assoc, Category.id_comp]
  rw [hΦ'X]
  have hσ_eq : E.unitIso.hom.app (r.L.obj X) ≫ E.inverse.map fX.hom = σ.inv.app X := by
    simp only [fX, σ, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
      NatTrans.comp_app, Functor.mapIso_hom, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Functor.map_comp,
      Category.id_comp, Category.assoc]
    have hnat := E.unitIso.hom.naturality (e.hom.app X)
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    dsimp only [Iso.app_hom]
    rw [← Category.assoc, ← hnat, Category.assoc]
  have hσ_eq_inv : E.inverse.map fX.inv ≫ E.unitIso.inv.app (r.L.obj X) = σ.hom.app X := by
    apply (cancel_epi (E.unitIso.hom.app (r.L.obj X) ≫ E.inverse.map fX.hom)).mp
    rw [hσ_eq, Iso.inv_hom_id_app]
    rw [← hσ_eq, Category.assoc, ← E.inverse.map_comp_assoc fX.hom fX.inv, Iso.hom_inv_id,
      E.inverse.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  dsimp only [α', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.comp_obj]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← A.map_comp_assoc, hσ_eq, ← A.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [Category.assoc, Functor.map_id, Category.id_comp, Category.comp_id,
    ← B.map_comp_assoc, hσ_eq_inv, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  have hfin : A.map (𝟙 (r.L.obj X)) ≫ α.hom.app X ≫ B.map (𝟙 (r.L.obj X)) ≫
      𝟙 (B.obj (r.L.obj X)) = α.hom.app X := by
    simp only [A.map_id, B.map_id, Category.id_comp]
    exact (congrArg (fun u => α.hom.app X ≫ u) (Category.id_comp _)).trans
      (Category.comp_id _)
  exact hfin

end SliceLeftExactExtension

/-! ### Part 3: Chart-slice transition square and exact pasting coherence -/

section ChartSliceTransitionSquare

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Pulling back the tautological section `t_U` along `sliceMapRingedMorphism R a`
gives `t_{U'}` composed with `yoneda.map a`. -/
theorem sliceMap_tautological
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U)
    (rU : Sheaf.RingedToposMorphism R (R.over U))
    (rU' : Sheaf.RingedToposMorphism R (R.over U'))
    (eU : rU.geometric.L ≅ J.overPullback (Type w) U)
    (eU' : rU'.geometric.L ≅ J.overPullback (Type w) U')
    (hStructU : (underlyingInverseImageIdentification rU.geometric).hom.app R ≫
        (sheafCompose (J.over U) (forget CommRingCat.{w})).map rU.structureMap =
      eU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hStructU' : (underlyingInverseImageIdentification rU'.geometric).hom.app R ≫
        (sheafCompose (J.over U') (forget CommRingCat.{w})).map rU'.structureMap =
      eU'.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (tU : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rU.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (tU' : ⊤_ (Sheaf (J.over U') (Type w)) ⟶
      rU'.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')))
    (hTautU : ∀ (B : Over U) x,
      ((tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hTautU' : ∀ (B : Over U') x,
      ((tU' ≫ eU'.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U'))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U')).app (op B.left) B.hom) :
    let gA := sliceMapRingedMorphism R a
    let proj := sliceProjTwoIso R a rU rU' eU eU' hStructU hStructU'
    gA.geometric.L.map tU ≫
        proj.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      terminal.from _ ≫ tU' ≫
        rU'.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) := by
  intro gA proj
  apply (cancel_mono (eU'.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))).mp
  have hproj := sliceProjTwoIso_alpha R a rU rU' eU eU' hStructU hStructU'
  have heqL : J.overPullback (Type w) U ⋙ (sliceMapRingedMorphism R a).geometric.L =
      J.overPullback (Type w) U' := by
    rw [sliceMapRingedMorphism_geometric_L]
    exact (Stacks.inverseImage_eq J a (Type w)).symm
  have hα : proj.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      eU'.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      gA.geometric.L.map (eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        (eqToIso heqL).hom.app _ := by
    dsimp only [proj, gA]
    rw [hproj]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  change (gA.geometric.L.map tU ≫
      proj.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
      eU'.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) = _
  rw [Category.assoc, hα, ← Category.assoc, ← gA.geometric.L.map_comp]
  have heU'nat := eU'.hom.naturality ((presheafToSheaf J (Type w)).map (yoneda.map a))
  rw [Category.assoc, Category.assoc, heU'nat, ← Category.assoc tU']
  apply Sheaf.hom_ext
  ext B x
  have hL : (((gA.geometric.L.map (tU ≫ eU.hom.app _) ≫
      (eqToIso heqL).hom.app _).hom.app B) x) =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.unop.left)
        (B.unop.hom ≫ a) := by
    have hfun : gA.geometric.L =
        (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) :=
      sliceMapRingedMorphism_geometric_L R a
    have htype : (gA.geometric.L.obj (⊤_ (Sheaf (J.over U) (Type w)))).obj.obj B =
        (⊤_ (Sheaf (J.over U) (Type w))).obj.obj (op ((Over.map a).obj B.unop)) :=
      (congrArg (fun G : Sheaf (J.over U) (Type w) ⥤ Sheaf (J.over U') (Type w) =>
        (G.obj (⊤_ (Sheaf (J.over U) (Type w)))).obj.obj B) hfun).trans rfl
    have h1 := hTautU ((Over.map a).obj B.unop) (htype ▸ x)
    have hclaim : ∀ (F : Sheaf (J.over U) (Type w) ⥤ Sheaf (J.over U') (Type w))
        (hF : J.overPullback (Type w) U ⋙ F = J.overPullback (Type w) U')
        (hFeq : F = (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U))
        (y : (F.obj (⊤_ (Sheaf (J.over U) (Type w)))).obj.obj B),
        ((F.map (tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            (eqToIso hF).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app B) y =
          ((tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app
              (op ((Over.map a).obj B.unop)))
            (((congrArg (fun G : Sheaf (J.over U) (Type w) ⥤ Sheaf (J.over U') (Type w) =>
              (G.obj (⊤_ (Sheaf (J.over U) (Type w)))).obj.obj B) hFeq).trans rfl) ▸ y) := by
      intro F hF hFeq y
      subst hFeq
      have hId : (eqToIso hF).hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
          𝟙 (((J.overPullback (Type w) U ⋙
            (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).obj
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) :=
        eqToHom_refl _ (congrFun (congrArg Functor.obj hF) _)
      rw [hId]
      simp only [Category.comp_id]
      rfl
    exact (hclaim gA.geometric.L heqL hfun x).trans h1
  have hR : (((terminal.from _ ≫ (tU' ≫ eU'.hom.app _) ≫
      (J.overPullback (Type w) U').map ((presheafToSheaf J (Type w)).map (yoneda.map a))).hom.app B) x) =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.unop.left)
        (B.unop.hom ≫ a) := by
    have h1 := hTautU' B.unop
      ((terminal.from (gA.geometric.L.obj (⊤_ (Sheaf (J.over U) (Type w))))).hom.app B x)
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map a))
        (op B.unop.left)) B.unop.hom
    dsimp only [NatTrans.comp_app, Functor.id_map, Functor.comp_map, yoneda_map_app,
      types_comp_apply] at h2
    exact (congrArg _ h1).trans h2.symm
  exact hL.trans hR.symm

/-- Given chart-slice data at `(U, V)` and `(U', V')` and morphisms `a : U' ⟶ U`, `b : V' ⟶ V`
intertwining `chartMap` and `chartMap'`, there exists a ringed 2-isomorphism
`sq : comp (sliceMapRingedMorphism R a) dat'.vA ≅ comp dat.vA (sliceMapRingedMorphism T b)`
whose inverse-image isomorphism satisfies the exact pasting coherence with `dat.square`,
`dat'.square`, `projEt`, and `projFl`. -/
theorem chartSliceTransitionSquare_exists
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    let gEt := sliceMapRingedMorphism R a
    let gFl := sliceMapRingedMorphism T b
    let projEt := sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt dat.hStructEt dat'.hStructEt
    let projFl := sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl
    ∃ sq : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp gEt dat'.vA)
        (Sheaf.RingedToposMorphism.comp dat.vA gFl),
      Functor.isoWhiskerLeft dat.rEt.geometric.L sq.toGeometricIso.alpha =
        (Functor.associator dat.rEt.geometric.L gEt.geometric.L dat'.vA.geometric.L).symm ≪≫
          Functor.isoWhiskerRight projEt.toGeometricIso.alpha dat'.vA.geometric.L ≪≫
          dat'.square.toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm ≪≫
          (Functor.associator v.geometric.L dat.rFl.geometric.L gFl.geometric.L).symm ≪≫
          Functor.isoWhiskerRight dat.square.toGeometricIso.alpha.symm gFl.geometric.L ≪≫
          Functor.associator dat.rEt.geometric.L dat.vA.geometric.L gFl.geometric.L := by
  intro gEt gFl projEt projFl
  let A := gEt.geometric.L ⋙ dat'.vA.geometric.L
  let B := dat.vA.geometric.L ⋙ gFl.geometric.L
  let _ : PreservesFiniteLimits gEt.geometric.L := gEt.geometric.preservesFiniteLimits
  let _ : PreservesFiniteLimits dat'.vA.geometric.L := dat'.vA.geometric.preservesFiniteLimits
  let _ : PreservesFiniteLimits dat.vA.geometric.L := dat.vA.geometric.preservesFiniteLimits
  let _ : PreservesFiniteLimits gFl.geometric.L := gFl.geometric.preservesFiniteLimits
  let _ : PreservesFiniteLimits A := comp_preservesFiniteLimits _ _
  let _ : PreservesFiniteLimits B := comp_preservesFiniteLimits _ _
  let α : dat.rEt.geometric.L ⋙ A ≅ dat.rEt.geometric.L ⋙ B :=
    (Functor.associator dat.rEt.geometric.L gEt.geometric.L dat'.vA.geometric.L).symm ≪≫
      Functor.isoWhiskerRight projEt.toGeometricIso.alpha dat'.vA.geometric.L ≪≫
      dat'.square.toGeometricIso.alpha ≪≫
      Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm ≪≫
      (Functor.associator v.geometric.L dat.rFl.geometric.L gFl.geometric.L).symm ≪≫
      Functor.isoWhiskerRight dat.square.toGeometricIso.alpha.symm gFl.geometric.L ≪≫
      Functor.associator dat.rEt.geometric.L dat.vA.geometric.L gFl.geometric.L
  let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  let U'hat := (presheafToSheaf J (Type w)).obj (yoneda.obj U')
  let Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj V)
  let V'hat := (presheafToSheaf K (Type w)).obj (yoneda.obj V')
  have htEt := sliceMap_tautological R a dat.rEt dat'.rEt dat.eEt dat'.eEt
    dat.hStructEt dat'.hStructEt dat.tEt dat'.tEt dat.hTautEt dat'.hTautEt
  have htFl := sliceMap_tautological T b dat.rFl dat'.rFl dat.eFl dat'.eFl
    dat.hStructFl dat'.hStructFl dat.tFl dat'.tFl dat.hTautFl dat'.hTautFl
  have hτ : A.map dat.tEt ≫ α.hom.app Uhat =
      (terminalIsTerminal.isTerminalObj B).from _ ≫ B.map dat.tEt := by
    dsimp only [A, B, α, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.comp_map,
      Functor.comp_obj]
    simp only [Category.id_comp]
    have : IsIso (dat.square.toGeometricIso.alpha.hom.app Uhat) :=
      NatIso.isIso_app_of_isIso _ _
    have : IsIso (projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat)) :=
      NatIso.isIso_app_of_isIso _ _
    have : IsIso (dat'.rFl.geometric.L.map chartMap) := Functor.map_isIso _ _
    have : IsIso (gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
        projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) ≫
        dat'.rFl.geometric.L.map chartMap) := inferInstance
    apply (cancel_mono (gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
      projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) ≫
      dat'.rFl.geometric.L.map chartMap)).mp
    simp only [Category.assoc, Category.id_comp]
    -- (cancellation of the projFl/square pair is done below, after `htEt`)
    -- Simplify LHS
    rw [← dat'.vA.geometric.L.map_comp_assoc, htEt,
      dat'.vA.geometric.L.map_comp_assoc, dat'.vA.geometric.L.map_comp_assoc]
    have hnat_sq' : dat'.vA.geometric.L.map (dat'.rEt.geometric.L.map
          ((presheafToSheaf J (Type w)).map (yoneda.map a))) ≫
        dat'.square.toGeometricIso.alpha.hom.app Uhat =
      dat'.square.toGeometricIso.alpha.hom.app U'hat ≫
        dat'.rFl.geometric.L.map (v.geometric.L.map
          ((presheafToSheaf J (Type w)).map (yoneda.map a))) :=
      dat'.square.toGeometricIso.alpha.hom.naturality _
    have hcancel : projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
        𝟙 (gFl.geometric.L.obj (dat.rFl.geometric.L.obj (v.geometric.L.obj Uhat))) ≫
        gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat) ≫
        𝟙 (gFl.geometric.L.obj (dat.vA.geometric.L.obj (dat.rEt.geometric.L.obj Uhat))) ≫
        gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
        projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) =
      𝟙 (dat'.rFl.geometric.L.obj (v.geometric.L.obj Uhat)) := by
      calc projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            𝟙 (gFl.geometric.L.obj (dat.rFl.geometric.L.obj (v.geometric.L.obj Uhat))) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat) ≫
            𝟙 (gFl.geometric.L.obj (dat.vA.geometric.L.obj (dat.rEt.geometric.L.obj Uhat))) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat)
          = projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat) ≫
            𝟙 (gFl.geometric.L.obj (dat.vA.geometric.L.obj (dat.rEt.geometric.L.obj Uhat))) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) :=
            congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫ u)
              (Category.id_comp _)
        _ = projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) :=
            congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
              gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat) ≫ u)
              (Category.id_comp _)
        _ = projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            gFl.geometric.L.map (dat.square.toGeometricIso.alpha.inv.app Uhat ≫
              dat.square.toGeometricIso.alpha.hom.app Uhat) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) :=
            congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫ u)
              (gFl.geometric.L.map_comp_assoc _ _ _).symm
        _ = projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            gFl.geometric.L.map (𝟙 _) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) :=
            congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
              gFl.geometric.L.map u ≫
              projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat))
              (Iso.inv_hom_id_app dat.square.toGeometricIso.alpha Uhat)
        _ = projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
            projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) :=
            (congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫
              u ≫ projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat))
              (gFl.geometric.L.map_id _)).trans
              (congrArg (fun u => projFl.toGeometricIso.alpha.inv.app (v.geometric.L.obj Uhat) ≫ u)
                (Category.id_comp _))
        _ = 𝟙 (dat'.rFl.geometric.L.obj (v.geometric.L.obj Uhat)) :=
            Iso.inv_hom_id_app projFl.toGeometricIso.alpha (v.geometric.L.obj Uhat)
    rw [reassoc_of% hnat_sq']
    refine Eq.trans ((congrArg (fun u => dat'.vA.geometric.L.map
        (terminal.from ((sliceMapRingedMorphism R a).geometric.L.obj
          (⊤_ (Sheaf (J.over U) (Type w))))) ≫
      dat'.vA.geometric.L.map dat'.tEt ≫
      dat'.square.toGeometricIso.alpha.hom.app U'hat ≫
      dat'.rFl.geometric.L.map (v.geometric.L.map
        ((presheafToSheaf J (Type w)).map (yoneda.map a))) ≫ u ≫
      dat'.rFl.geometric.L.map chartMap) hcancel).trans
      (congrArg (fun u => dat'.vA.geometric.L.map
        (terminal.from ((sliceMapRingedMorphism R a).geometric.L.obj
          (⊤_ (Sheaf (J.over U) (Type w))))) ≫
      dat'.vA.geometric.L.map dat'.tEt ≫
      dat'.square.toGeometricIso.alpha.hom.app U'hat ≫
      dat'.rFl.geometric.L.map (v.geometric.L.map
        ((presheafToSheaf J (Type w)).map (yoneda.map a))) ≫ u) (Category.id_comp _))) ?_
    rw [← dat'.rFl.geometric.L.map_comp, hnat, dat'.rFl.geometric.L.map_comp]
    have hSec : dat'.vA.geometric.L.map dat'.tEt ≫
        dat'.square.toGeometricIso.alpha.hom.app U'hat ≫
        dat'.rFl.geometric.L.map chartMap' = terminal.from _ ≫ dat'.tFl := dat'.hSection
    rw [← Category.assoc (dat'.vA.geometric.L.map dat'.tEt),
      ← Category.assoc (dat'.vA.geometric.L.map dat'.tEt ≫
        dat'.square.toGeometricIso.alpha.hom.app U'hat),
      Category.assoc (dat'.vA.geometric.L.map dat'.tEt)
        (dat'.square.toGeometricIso.alpha.hom.app U'hat) (dat'.rFl.geometric.L.map chartMap'),
      hSec, Category.assoc]
    -- Simplify RHS
    have hnat_pFl : gFl.geometric.L.map (dat.rFl.geometric.L.map chartMap) ≫
        projFl.toGeometricIso.alpha.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
      projFl.toGeometricIso.alpha.hom.app (v.geometric.L.obj Uhat) ≫
        dat'.rFl.geometric.L.map chartMap :=
      projFl.toGeometricIso.alpha.hom.naturality chartMap
    rw [← hnat_pFl, ← gFl.geometric.L.map_comp_assoc, ← gFl.geometric.L.map_comp_assoc,
      Category.assoc (dat.vA.geometric.L.map dat.tEt), dat.hSection,
      gFl.geometric.L.map_comp_assoc, htFl]
    simp only [← Category.assoc]
    congr 2
    haveI : PreservesFiniteLimits dat'.rFl.geometric.L :=
      dat'.rFl.geometric.preservesFiniteLimits
    exact terminal.hom_ext _ _
  obtain ⟨sqAlpha, hsqAlpha⟩ := sliceLeftExactExtendIso U dat.rEt.geometric dat.eEt dat.tEt
    dat.hTautEt A B α hτ
  let gIso : GeometricMorphism.Iso
      (Sheaf.RingedToposMorphism.comp gEt dat'.vA).geometric
      (Sheaf.RingedToposMorphism.comp dat.vA gFl).geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage sqAlpha
  -- Check `structure_compat` for `gIso` by precomposing with the isomorphism `dat.rEt.structureMap`.
  have hβ'compat : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
          (Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm))).hom.app R ≫
      (Sheaf.RingedToposMorphism.comp v (Sheaf.RingedToposMorphism.comp dat.rFl gFl)).structureMap =
    (Sheaf.RingedToposMorphism.comp v dat'.rFl).structureMap := by
    rw [← ringedToposIsoSymm_alpha]
    dsimp [Sheaf.RingedToposMorphism.comp]
    rw [← Category.assoc,
      Sheaf.RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft
        (f := v.geometric) (g := dat'.rFl.geometric)
        (g' := GeometricMorphism.comp dat.rFl.geometric gFl.geometric)
        (ringedToposIsoSymm projFl).toGeometricIso R,
      Category.assoc]
    have hnat2 : (Sheaf.ringedInverseImage dat'.rFl.geometric).map v.structureMap ≫
        (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
            (ringedToposIsoSymm projFl).toGeometricIso).hom.app T ≫
        (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
            dat.rFl.geometric gFl.geometric).hom.app T ≫
        (Sheaf.ringedInverseImage gFl.geometric).map dat.rFl.structureMap ≫ gFl.structureMap =
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
            (ringedToposIsoSymm projFl).toGeometricIso).hom.app
          ((Sheaf.ringedInverseImage v.geometric).obj R) ≫
        (Sheaf.ringedInverseImage (GeometricMorphism.comp dat.rFl.geometric
          gFl.geometric)).map v.structureMap ≫
        (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
            dat.rFl.geometric gFl.geometric).hom.app T ≫
        (Sheaf.ringedInverseImage gFl.geometric).map dat.rFl.structureMap ≫ gFl.structureMap :=
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        (ringedToposIsoSymm projFl).toGeometricIso).hom.naturality_assoc v.structureMap
        ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
            dat.rFl.geometric gFl.geometric).hom.app T ≫
          (Sheaf.ringedInverseImage gFl.geometric).map dat.rFl.structureMap ≫ gFl.structureMap)
    have hcompat2 : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
          (ringedToposIsoSymm projFl).toGeometricIso).hom.app T ≫
        ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
            dat.rFl.geometric gFl.geometric).hom.app T ≫
          (Sheaf.ringedInverseImage gFl.geometric).map dat.rFl.structureMap ≫
          gFl.structureMap) =
      dat'.rFl.structureMap :=
      (ringedToposIsoSymm projFl).structureMap_compat
    rw [← hnat2, hcompat2]
  let pastedRinged : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp dat.rEt (Sheaf.RingedToposMorphism.comp gEt dat'.vA))
      (Sheaf.RingedToposMorphism.comp dat.rEt (Sheaf.RingedToposMorphism.comp dat.vA gFl)) :=
    (ringedToposIsoSymm (Sheaf.RingedToposMorphism.associator dat.rEt gEt dat'.vA)).trans
      ((ringedToposIsoWhiskerRight projEt dat'.vA).trans
        (dat'.square.trans
          (((⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
              (Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm),
            hβ'compat⟩ : Sheaf.RingedToposMorphism.Iso
              (Sheaf.RingedToposMorphism.comp v dat'.rFl)
              (Sheaf.RingedToposMorphism.comp v
                (Sheaf.RingedToposMorphism.comp dat.rFl gFl))).trans
            ((ringedToposIsoSymm (Sheaf.RingedToposMorphism.associator v dat.rFl gFl)).trans
              ((ringedToposIsoWhiskerRight (ringedToposIsoSymm dat.square) gFl).trans
                (Sheaf.RingedToposMorphism.associator dat.rEt dat.vA gFl)))))))
  have hpastedAlpha : pastedRinged.toGeometricIso.alpha = α := by
    simp only [pastedRinged, α, Sheaf.RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
      ringedToposIsoWhiskerRight_alpha, Sheaf.RingedToposMorphism.associator]
    rw [(Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  have hStruct :
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIso).hom.app (R.over U) ≫
        (Sheaf.RingedToposMorphism.comp dat.vA gFl).structureMap =
      (Sheaf.RingedToposMorphism.comp gEt dat'.vA).structureMap := by
    let f₁ := Sheaf.RingedToposMorphism.comp gEt dat'.vA
    let f₂ := Sheaf.RingedToposMorphism.comp dat.vA gFl
    have hEtIso : IsIso dat.rEt.structureMap := by
      haveI h1 : IsIso ((underlyingInverseImageIdentification dat.rEt.geometric).hom.app R ≫
          (sheafCompose (J.over U) (forget CommRingCat.{w})).map dat.rEt.structureMap) := by
        rw [dat.hStructEt]
        exact NatIso.isIso_app_of_isIso dat.eEt.hom _
      have : IsIso ((sheafCompose (J.over U) (forget CommRingCat.{w})).map dat.rEt.structureMap) :=
        IsIso.of_isIso_comp_left
          ((underlyingInverseImageIdentification dat.rEt.geometric).hom.app R)
          ((sheafCompose (J.over U) (forget CommRingCat.{w})).map dat.rEt.structureMap)
      exact isIso_of_reflects_iso dat.rEt.structureMap
        (sheafCompose (J.over U) (forget CommRingCat.{w}))
    have := hEtIso
    apply (cancel_epi ((Sheaf.ringedInverseImage f₁.geometric).map dat.rEt.structureMap)).mp
    apply (cancel_epi ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
      dat.rEt.geometric f₁.geometric).hom.app R)).mp
    have hWL := Sheaf.RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft
      (f := dat.rEt.geometric) gIso R
    have hnat_two := (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIso).hom.naturality
      dat.rEt.structureMap
    let gIsoWL : GeometricMorphism.Iso
        (Sheaf.RingedToposMorphism.comp dat.rEt f₁).geometric
        (Sheaf.RingedToposMorphism.comp dat.rEt f₂).geometric :=
      Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
        (Functor.isoWhiskerLeft dat.rEt.geometric.L gIso.alpha)
    have heq_two : (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIsoWL).hom.app R =
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
        pastedRinged.toGeometricIso).hom.app R := by
      apply (sheafCompose (K.over V') (forget CommRingCat.{w})).map_injective
      rw [Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison_hom_app gIsoWL R,
        Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison_hom_app pastedRinged.toGeometricIso R]
      have hα1 : gIsoWL.alpha = α := hsqAlpha
      rw [hα1, hpastedAlpha]
    calc (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
            dat.rEt.geometric f₁.geometric).hom.app R ≫
          (Sheaf.ringedInverseImage f₁.geometric).map dat.rEt.structureMap ≫
          (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIso).hom.app (R.over U) ≫
          f₂.structureMap
        = ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
              dat.rEt.geometric f₁.geometric).hom.app R ≫
            (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison gIso).hom.app
              ((Sheaf.ringedInverseImage dat.rEt.geometric).obj R)) ≫
            (Sheaf.ringedInverseImage f₂.geometric).map dat.rEt.structureMap ≫ f₂.structureMap := by
          simp only [Category.assoc]
          rw [← Category.assoc ((Sheaf.ringedInverseImage f₁.geometric).map _), hnat_two,
            Category.assoc]
      _ = (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
            pastedRinged.toGeometricIso).hom.app R ≫
          (Sheaf.RingedToposMorphism.comp dat.rEt f₂).structureMap := by
          rw [← hWL, heq_two, Category.assoc]
          rfl
      _ = (Sheaf.RingedToposMorphism.comp dat.rEt f₁).structureMap :=
          pastedRinged.structureMap_compat
      _ = _ := rfl
  exact ⟨⟨gIso, hStruct⟩, hsqAlpha⟩

/-- The sealed ringed transition square along `(a, b)` for chart-slice data
`dat` and `dat'`: the chosen witness of
`chartSliceTransitionSquare_exists`. -/
def chartSliceTransitionSquare
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (sliceMapRingedMorphism R a) dat'.vA)
      (Sheaf.RingedToposMorphism.comp dat.vA (sliceMapRingedMorphism T b)) :=
  (chartSliceTransitionSquare_exists v a b chartMap chartMap' dat dat' hnat).choose

/-- The pasting coherence of the sealed ringed transition square
`chartSliceTransitionSquare`: its inverse-image isomorphism whiskered by
`dat.rEt` equals the pasting of the two chart squares and the slice
projection isomorphisms. -/
theorem chartSliceTransitionSquare_spec
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    let gEt := sliceMapRingedMorphism R a
    let gFl := sliceMapRingedMorphism T b
    let projEt := sliceProjTwoIso R a dat.rEt dat'.rEt dat.eEt dat'.eEt dat.hStructEt dat'.hStructEt
    let projFl := sliceProjTwoIso T b dat.rFl dat'.rFl dat.eFl dat'.eFl dat.hStructFl dat'.hStructFl
    Functor.isoWhiskerLeft dat.rEt.geometric.L
        (chartSliceTransitionSquare v a b chartMap chartMap' dat dat' hnat).toGeometricIso.alpha =
      (Functor.associator dat.rEt.geometric.L gEt.geometric.L dat'.vA.geometric.L).symm ≪≫
        Functor.isoWhiskerRight projEt.toGeometricIso.alpha dat'.vA.geometric.L ≪≫
        dat'.square.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft v.geometric.L projFl.toGeometricIso.alpha.symm ≪≫
        (Functor.associator v.geometric.L dat.rFl.geometric.L gFl.geometric.L).symm ≪≫
        Functor.isoWhiskerRight dat.square.toGeometricIso.alpha.symm gFl.geometric.L ≪≫
        Functor.associator dat.rEt.geometric.L dat.vA.geometric.L gFl.geometric.L :=
  (chartSliceTransitionSquare_exists v a b chartMap chartMap' dat dat' hnat).choose_spec

end ChartSliceTransitionSquare

end HodgeAtoms.Stack

