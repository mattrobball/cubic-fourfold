module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_proj_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_proj_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_proj_smooth.atlasMapSecondProjection
public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The base change of an atlas chart can be refined to a smooth atlas whose chart is a scheme
pullback and whose structure map to the new base factors through a smooth map. -/
@[blueprint "stack_base_change_lft_atlas_chart"]
theorem stack_base_change_lft_atlas_chart
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S) :
    ∃ (A' : SmoothAtlas (twoFibreProductStack p t).toSchPseudofunctor)
      (Z : Scheme.{u}) (q : Z ⟶ T) (v : Z ⟶ V.U)
      (a : A'.U ⟶ A.U) (r : A'.U ⟶ Z),
      IsPullback a r
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)
        v ∧
      Smooth q ∧
      ((⟨twoFibreProductStack p t,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).atlasStr A' = r ≫ q) := by
  -- A scheme chart over `T` for the surjective projection `h_{V.U} ×_S h_T ⟶ h_T`, transported
  -- to the smooth projection: its structure map is smooth and surjective.
  obtain ⟨R₀, hR₀⟩ := V.isSmooth.2.2 T t
  obtain ⟨R₁, hR₁⟩ := V.isSurjective.2.2 T t
  obtain ⟨π₁, hπ₁⟩ := hR₁
  have hSm₁ : HoldsViaSome @Smooth R₁.toBase :=
    (representation_invariance (Or.inl rfl) R₀ R₁).mp hR₀
  have hEvery :=
    (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) R₁.isAlgebraicSpace R₁.toBase).mp hSm₁
  classical
  set Z := π₁.U with hZ
  set q : Z ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase) with hq
  have hqSmooth : Smooth q := hEvery π₁
  have hqSurj : Surjective q := hπ₁
  set v : Z ⟶ V.U := yoneda.preimage (π₁.a ≫ SpaceRep.toSource R₁) with hv
  -- The chart of the refined atlas is the scheme pullback of `atlasStr A` along `v`.
  set atlasA : A.U ⟶ V.U :=
    (⟨twoFibreProductStack p V.map,
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A with hatlasA
  set A'U := pullback atlasA v with hA'U
  set a : A'U ⟶ A.U := pullback.fst atlasA v with ha
  set r : A'U ⟶ Z := pullback.snd atlasA v with hr
  have hPull : IsPullback a r atlasA v := IsPullback.of_hasPullback atlasA v
  -- The atlas of the 2-fibre product `X ×_S h_T`: chart to `A.map`, base to `r ≫ q`.
  set A₀ : (schemeStack A'U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    ofPresheafHom (yoneda.map a) ≫
      (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map) with hA₀
  set B₀ : (schemeStack A'U).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor :=
    ofPresheafHom (yoneda.map (r ≫ q)) with hB₀
  have hAmapSnd := atlasMapSecondProjection p V A
  -- The equivalence realising `R₁` respects the projection to `h_{V.U}` (the missing mirror of
  -- `SpaceRep.bicategoricalEquivalenceToBase`).
  have eToSource : R₁.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t ≅
      HodgeAtoms.Stack.ofPresheafHom R₁.toSource := by
    have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack V.U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj V.U).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj V.U).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let ev := R₁.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t
    let w := HodgeAtoms.Stack.ofPresheafHom R₁.toSource
    have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space).obj b) :
        (ev.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
    exact Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
        (by intros; exact thin b _ _ _ _)))
      (by intros; ext x; exact thin _ _ _ _ _)
  have hvmap : yoneda.map v = π₁.a ≫ SpaceRep.toSource R₁ :=
    Functor.map_preimage yoneda _
  have hqmap : yoneda.map q = π₁.a ≫ R₁.toBase :=
    Functor.map_preimage yoneda _
  -- The maps of presheaves induced by `v` (resp. `q`) and the atlas map `π₁.a`, compared via the
  -- equivalence `R₁.bicategoricalEquivalence`.
  have eV : ofPresheafHom (yoneda.map v) ≅ ofPresheafHom π₁.a ≫
      R₁.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.map t := by
    rw [hvmap]
    exact Pseudofunctor.ofPresheafMapComp π₁.a (SpaceRep.toSource R₁) ≪≫
      whiskerLeftIso _ eToSource.symm
  have eQ : ofPresheafHom (yoneda.map q) ≅ ofPresheafHom π₁.a ≫
      R₁.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.map t := by
    rw [hqmap]
    exact Pseudofunctor.ofPresheafMapComp π₁.a R₁.toBase ≪≫
      whiskerLeftIso _ R₁.bicategoricalEquivalenceToBase.symm
  -- The 2-cell exhibiting the `V.map`-side as isomorphic to the `t`-side.
  have KEY2 : ofPresheafHom (yoneda.map v) ≫ V.map ≅ ofPresheafHom (yoneda.map q) ≫ t :=
    whiskerRightIso eV V.map ≪≫
      (α_ _ _ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (twoFibreProductComm.{u, u + 1} V.map t)) ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso eQ.symm t
  have hPullCond : a ≫ atlasA = r ≫ v := hPull.w
  let hRq : ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map q) ≅
      ofPresheafHom (yoneda.map (r ≫ q)) :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map r) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg Pseudofunctor.ofPresheafMap (yoneda.map_comp r q).symm)
  have wPull : yoneda.map a ≫ yoneda.map atlasA = yoneda.map r ≫ yoneda.map v :=
    (yoneda.map_comp a atlasA).symm.trans
      ((congrArg yoneda.map hPullCond).trans (yoneda.map_comp r v))
  let hPullIso : (ofPresheafHom (yoneda.map a) ≫ ofPresheafHom (yoneda.map atlasA)) ≅
      (ofPresheafHom (yoneda.map r) ≫ ofPresheafHom (yoneda.map v)) :=
    Pseudofunctor.ofPresheafMapCompIsoOfEq wPull
  -- This is the cell forced by the atlas square, KEY2, and Yoneda composition.
  let θ₀ : A₀ ≫ p ≅ B₀ ≫ t := by
    let Amap : (schemeStack A.U).toSchPseudofunctor ⟶
        (twoFibreProductStack p V.map).toSchPseudofunctor := A.map
    let Fst : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶ X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map
    let Snd : TauCeti.Stack.twoFiberProduct.{u + 1, u} p V.map ⟶
        (schemeStack V.U).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map
    let ofA : (schemeStack A'U).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
      ofPresheafHom (yoneda.map a)
    let ofAtlas : (schemeStack A.U).toSchPseudofunctor ⟶
        (schemeStack V.U).toSchPseudofunctor := ofPresheafHom (yoneda.map atlasA)
    let ofR : (schemeStack A'U).toSchPseudofunctor ⟶
        (schemeStack Z).toSchPseudofunctor := ofPresheafHom (yoneda.map r)
    let ofV : (schemeStack Z).toSchPseudofunctor ⟶
        (schemeStack V.U).toSchPseudofunctor := ofPresheafHom (yoneda.map v)
    let ofQ : (schemeStack Z).toSchPseudofunctor ⟶
        (schemeStack T).toSchPseudofunctor := ofPresheafHom (yoneda.map q)
    calc A₀ ≫ p
        ≅ (ofA ≫ (Amap ≫ Fst)) ≫ p :=
          eqToIso (congrArg (· ≫ p) hA₀)
      _ ≅ ofA ≫ ((Amap ≫ Fst) ≫ p) :=
          α_ ofA (Amap ≫ Fst) p
      _ ≅ ofA ≫ (Amap ≫ (Fst ≫ p)) :=
          whiskerLeftIso ofA (α_ Amap Fst p)
      _ ≅ ofA ≫ (Amap ≫ (Snd ≫ V.map)) :=
          whiskerLeftIso ofA (whiskerLeftIso Amap (twoFibreProductComm.{u, u + 1} p V.map))
      _ ≅ ofA ≫ ((Amap ≫ Snd) ≫ V.map) :=
          whiskerLeftIso ofA (α_ Amap Snd V.map).symm
      _ ≅ ofA ≫ (ofAtlas ≫ V.map) :=
          whiskerLeftIso ofA (whiskerRightIso (eqToIso hAmapSnd) V.map)
      _ ≅ (ofA ≫ ofAtlas) ≫ V.map :=
          (α_ ofA ofAtlas V.map).symm
      _ ≅ (ofR ≫ ofV) ≫ V.map :=
          whiskerRightIso hPullIso V.map
      _ ≅ ofR ≫ (ofV ≫ V.map) :=
          α_ ofR ofV V.map
      _ ≅ ofR ≫ (ofQ ≫ t) :=
          whiskerLeftIso ofR KEY2
      _ ≅ (ofR ≫ ofQ) ≫ t :=
          (α_ ofR ofQ t).symm
      _ ≅ ofPresheafHom (yoneda.map (r ≫ q)) ≫ t :=
          whiskerRightIso hRq t
      _ ≅ B₀ ≫ t :=
          eqToIso (congrArg (· ≫ t) hB₀).symm

  -- ================= Stage D =================
  -- The refined atlas map `h_{A'U} ⟶ X ×_S h_T`, as a lift from the scheme pullback chart.
  let L : (schemeStack A'U).toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor :=
    twoFibreProductLift p t
      (ofPresheafHom (yoneda.map a) ≫
        (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
      (ofPresheafHom (yoneda.map (r ≫ q))) θ₀
  -- Representability of the lift, via the children of this decomposition.
  have hsRep := atlas_chart_lift_space_rep p V A t a (r ≫ q) θ₀
  have hsSmooth := atlas_chart_lift_proj_smooth p V A t Z q hqSmooth v KEY2 a r hPull
    hAmapSnd A₀ hA₀ B₀ hB₀ hPullIso (by dsimp [hPullIso]) hRq (by dsimp [hRq]) θ₀ (by
      apply Iso.ext
      dsimp [θ₀])
  have hsSurj := atlas_chart_lift_proj_surjective p V A t Z q hqSurj v KEY2 a r hPull
    hAmapSnd A₀ hA₀ B₀ hB₀ hPullIso (by dsimp [hPullIso]) hRq (by dsimp [hRq]) θ₀ (by
      apply Iso.ext
      dsimp [θ₀])
  let A' : SmoothAtlas (twoFibreProductStack p t).toSchPseudofunctor :=
    { U := A'U
      map := L
      isSmooth := ⟨(schemeStack A'U).isGroupoid, (twoFibreProductStack p t).isGroupoid,
        fun T' t' => ⟨Classical.choice (hsRep T' t'), hsSmooth T' t' (Classical.choice (hsRep T' t'))⟩⟩
      isSurjective := ⟨(schemeStack A'U).isGroupoid, (twoFibreProductStack p t).isGroupoid,
        fun T' t' => ⟨Classical.choice (hsRep T' t'), hsSurj T' t' (Classical.choice (hsRep T' t'))⟩⟩ }
  -- The structure map of the refined atlas is the composite `A'U ⟶ Z ⟶ T`.
  have hatlas :
      ((⟨twoFibreProductStack p t,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).atlasStr A') =
        r ≫ q := by
    show pt (yoneda.obj T)
        ((((⟨twoFibreProductStack p t,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).toBase).app
            (.mk (op A'U))).toFunctor.obj
          ((A'.map.app (.mk (op A'U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A'U ⟶ A'U)) from ⟨⟨𝟙 A'U⟩⟩))) = r ≫ q
    rw [show A'.map = L from rfl]
    have e0 :
        ((((⟨twoFibreProductStack p t,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t⟩ : StackOver T).toBase).app
            (.mk (op A'U))).toFunctor.obj
          ((L.app (.mk (op A'U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A'U ⟶ A'U)) from ⟨⟨𝟙 A'U⟩⟩))) =
          ((ofPresheafHom (yoneda.map (r ≫ q))).app (.mk (op A'U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A'U ⟶ A'U)) from ⟨⟨𝟙 A'U⟩⟩) :=
      twoFibreProductLift_app_obj_snd.{u, u + 1} p t
        (ofPresheafHom (yoneda.map a) ≫
          (A.map ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p V.map))
        (ofPresheafHom (yoneda.map (r ≫ q))) θ₀ (.mk (op A'U)) _
    have h2 : pt (yoneda.obj T)
        (((ofPresheafHom (yoneda.map (r ≫ q))).app (.mk (op A'U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A'U ⟶ A'U)) from ⟨⟨𝟙 A'U⟩⟩)) = r ≫ q := by
      show (𝟙 A'U) ≫ (r ≫ q) = r ≫ q
      exact Category.id_comp _
    exact (congrArg (pt (yoneda.obj T)) e0).trans h2
  exact ⟨A', Z, q, v, a, r, hPull, hqSmooth, hatlas⟩

end HodgeAtoms.Stack
