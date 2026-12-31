module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_isom_glue_etale_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.UniversallyInjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_coarse_common_open

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Generic bicategory overlap isomorphism: from `u ≫ A` to `v ≫ A`, where
`e1 : m ≫ fst ≅ u`, `e2 : m ≫ snd ≅ v` and `t : fst ≫ A ≅ snd ≫ A`, built by
whiskering `e1.symm`, the associator, `t`, the inverse associator and `e2`. -/
def aux_beta {B : Type*} [Bicategory B] {X Y Z W : B}
    {m : X ⟶ Y} {fst snd : Y ⟶ Z} {A : Z ⟶ W} {u v : X ⟶ Z}
    (e1 : m ≫ fst ≅ u) (e2 : m ≫ snd ≅ v) (t : fst ≫ A ≅ snd ≫ A) :
    (u ≫ A) ≅ (v ≫ A) :=
  Bicategory.whiskerRightIso e1.symm A ≪≫
    (α_ m fst A) ≪≫
    Bicategory.whiskerLeftIso m t ≪≫
    (α_ m snd A).symm ≪≫
    Bicategory.whiskerRightIso e2 A

/-- Unfolding equation for the generic bicategory overlap isomorphism `aux_beta`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_def {B : Type*} [Bicategory B] {X Y Z W : B}
    {m : X ⟶ Y} {fst snd : Y ⟶ Z} {A : Z ⟶ W} {u v : X ⟶ Z}
    (e1 : m ≫ fst ≅ u) (e2 : m ≫ snd ≅ v) (t : fst ≫ A ≅ snd ≫ A) :
    aux_beta e1 e2 t =
      Bicategory.whiskerRightIso e1.symm A ≪≫
        (α_ m fst A) ≪≫
        Bicategory.whiskerLeftIso m t ≪≫
        (α_ m snd A).symm ≪≫
        Bicategory.whiskerRightIso e2 A := by rfl

/-- Generic bicategory alpha2 chain: from `((s₂ ≫ ψ) ≫ ι) ≫ ν` to `s₁ ≫ (A ≫ nn)`,
given `αU : ((ψ ≫ ι) ≫ ν) ≅ (A ≫ nn)` and `β : (s₂ ≫ A) ≅ (s₁ ≫ A)`. -/
def aux_alpha2 {B : Type*} [Bicategory B] (P Q R S T U : B)
    (s₁ s₂ : P ⟶ Q) (ψ : Q ⟶ R) (ι : R ⟶ S) (ν : S ⟶ T) (A : Q ⟶ U) (nn : U ⟶ T)
    (αU : ((ψ ≫ ι) ≫ ν) ≅ (A ≫ nn)) (β : (s₂ ≫ A) ≅ (s₁ ≫ A)) :
    (((s₂ ≫ ψ) ≫ ι) ≫ ν) ≅ (s₁ ≫ (A ≫ nn)) :=
  Bicategory.whiskerRightIso (α_ s₂ ψ ι) ν ≪≫
    (α_ s₂ (ψ ≫ ι) ν) ≪≫
    Bicategory.whiskerLeftIso s₂ αU ≪≫
    (α_ s₂ A nn).symm ≪≫
    Bicategory.whiskerRightIso β nn ≪≫
    (α_ s₁ A nn)

/-- Overlap compatibility for a local iso that is the `πQ`-component of a global
isomorphism `φ : xT ≅ yT` over `T` (equivalently, the component of
`toDescentData.map φ.hom` along the one-arrow family `{πQ}`). The
`DescentData.iso` comparison square along `pr₁, pr₂` holds by
`DescentData.Hom.comm`. For a general local `eQ` the square need not commute
(it is the cocycle condition for gluing); the parent reduces its `ηR0`-fibre
construction to this global form on a common refinement via `huniq` and
StrongTrans naturality of the classifying transports.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_theta_overlap_compat
    {F : StackInGroupoids.{u}} {Q T R : Scheme.{u}}
    (πQ : Q ⟶ T) (pr₁ pr₂ : R ⟶ Q)
    (hcond : pr₁ ≫ πQ = pr₂ ≫ πQ)
    (xT yT : F.toSchPseudofunctor.obj (.mk (op T)))
    (φ : xT ≅ yT)
    (eQ : (F.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj xT ≅
      (F.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj yT)
    (heQ : eQ =
      (F.toSchPseudofunctor.map πQ.op.toLoc).toFunctor.mapIso φ) :
    let fam := fun _ : PUnit.{u + 1} => πQ
    let Dx := (F.toSchPseudofunctor.toDescentData fam).obj xT
    let Dy := (F.toSchPseudofunctor.toDescentData fam).obj yT
    let cmpX :=
      Dx.iso (pr₁ ≫ πQ) (i₁ := ⟨⟩) (i₂ := ⟨⟩) pr₁ pr₂ rfl hcond.symm
    let cmpY :=
      Dy.iso (pr₁ ≫ πQ) (i₁ := ⟨⟩) (i₂ := ⟨⟩) pr₁ pr₂ rfl hcond.symm
    (F.toSchPseudofunctor.map pr₁.op.toLoc).toFunctor.mapIso eQ ≪≫ cmpY =
      cmpX ≪≫ (F.toSchPseudofunctor.map pr₂.op.toLoc).toFunctor.mapIso eQ := by
  intro fam Dx Dy cmpX cmpY
  subst heQ
  -- Hom.comm of toDescentData.map φ.hom at (pr₁, pr₂), rewritten as Iso equality.
  let ψHom := (F.toSchPseudofunctor.toDescentData fam).map φ.hom
  have hcomm :=
    ψHom.comm (Y := R) (pr₁ ≫ πQ) (i₁ := (⟨⟩ : PUnit)) (i₂ := (⟨⟩ : PUnit))
      pr₁ pr₂ rfl hcond.symm
  apply Iso.ext
  -- Unfold local abbreviations so the goal is definitionally Hom.comm.
  dsimp only [cmpX, cmpY, Dx, Dy, fam, Iso.trans, Functor.mapIso,
    Pseudofunctor.DescentData.iso] at hcomm ⊢
  exact hcomm

set_option backward.isDefEq.respectTransparency false in
/-- The lift isomorphism `αU` derived from `κ`: whiskering `αU` by the inclusion of `W`
and then by the `hfZiso` comparison gives `κ` on components. Here `hfZiso` is the
isomorphism `(fZ ≫ inclW) ≅ (inclZ ≫ f)` of strong transformations over the source
closed substack. Step of
`flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alphaU_of_kappa
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack Y} {ν : normalizationDatum Y W}
    {Z : IntegralClosedSubstack X} {N : normalizationDatum X Z}
    {f : StackOver.Hom X Y}
    {fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y)}
    {A : SmoothAtlas N.source.X.toSchPseudofunctor}
    {ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor}
    {κ : (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left) ≫
        (ClosedSubstack.inclusionOver Y W.W).left :
        (schemeStack A.U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left)}
    (hfZiso : ((fZ.left ≫ (ClosedSubstack.inclusionOver Y W.W).left) :
        (Z.W.toStackOver X).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver X Z.W).left ≫ f.left)) :
    ∃ αU : (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left) :
        (schemeStack A.U).toSchPseudofunctor ⟶ (W.W.toStackOver Y).X.toSchPseudofunctor) ≅
      (A.map ≫ N.nu.left ≫ fZ.left),
    ∀ {T : Scheme.{u}} (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      (((αU.hom ▷ (ClosedSubstack.inclusionOver Y W.W).left).as.app (.mk (op T))).toNatTrans.app a) =
        (((κ.hom.as.app (.mk (op T))).toNatTrans.app a) ≫
          ((hfZiso.inv.as.app (.mk (op T))).toNatTrans.app
            ((N.nu.left.app (.mk (op T))).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj a)))) ≫
        𝟙 (((ClosedSubstack.inclusionOver Y W.W).left.app (.mk (op T))).toFunctor.obj
          ((fZ.left.app (.mk (op T))).toFunctor.obj
            ((N.nu.left.app (.mk (op T))).toFunctor.obj
              ((A.map.app (.mk (op T))).toFunctor.obj a)))) := by
  let ιW : (W.W.toStackOver Y).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver Y W.W).left
  let gZ : N.source.X.toSchPseudofunctor ⟶ (W.W.toStackOver Y).X.toSchPseudofunctor :=
    N.nu.left ≫ fZ.left
  let hstep1 := Bicategory.whiskerLeftIso A.map (Bicategory.whiskerLeftIso N.nu.left hfZiso.symm)
  let hstep2 := Bicategory.whiskerLeftIso A.map (α_ N.nu.left fZ.left ιW).symm
  let hstep3 := (α_ A.map gZ ιW).symm
  let ηY := κ ≪≫ hstep1 ≪≫ hstep2 ≪≫ hstep3
  obtain ⟨αU, hαUwhisk⟩ := liftModification_closedSubstack Y W.W
    (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left))
    (A.map ≫ N.nu.left ≫ fZ.left) ηY
  refine ⟨αU, fun {T} a => ?_⟩
  have h := congrArg (fun μ => (μ.as.app (.mk (op T))).toNatTrans.app a) hαUwhisk
  rw [show (((αU.hom ▷ (ClosedSubstack.inclusionOver Y W.W).left).as.app (.mk (op T))).toNatTrans.app a) =
      (((ClosedSubstack.inclusionOver Y W.W).left.app (.mk (op T))).toFunctor.map
        ((αU.hom.as.app (.mk (op T))).toNatTrans.app a)) from rfl]
  simpa [ηY, hstep1, hstep2, hstep3, gZ, ιW] using h

/-- A strong-transformation isomorphism over the stack of a scheme `S` is determined
by its fibre at the identity point of `S`: every other fibre is pulled back from the
identity fibre along the classifying map of the point, and modification naturality
transports the identity fibre back. Step of
`flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_iso_eq_of_idpt {S : Scheme.{u}} {P : SchPseudofunctor.{u}}
    {Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶ P}
    (η₁ η₂ : Φ₁ ≅ Φ₂)
    (hid : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η₁ (.mk (op S)))).app
        (((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S) :
          (schemeStack S).toSchPseudofunctor.obj (.mk (op S)))) =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η₂ (.mk (op S)))).app
        (((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S) :
          (schemeStack S).toSchPseudofunctor.obj (.mk (op S))))) :
    η₁ = η₂ := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  ext pt
  obtain ⟨U, rfl⟩ : ∃ U, b = .mk (op U) := ⟨b.as.unop, rfl⟩
  let idptS : (schemeStack S).toSchPseudofunctor.obj (.mk (op S)) :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S)
  let fpt : U ⟶ S := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op U)) pt
  have hid' : (η₁.hom.as.app (.mk (op S))).toNatTrans.app idptS =
      (η₂.hom.as.app (.mk (op S))).toNatTrans.app idptS := by
    have h' : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η₁ (.mk (op S)))).hom.app idptS) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η₂ (.mk (op S)))).hom.app idptS) :=
      congrArg Iso.hom hid
    rw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_hom] at h'
    exact h'
  have hN2 : ((Φ₂.naturality fpt.op.toLoc).hom.toNatTrans.app idptS) ≫
        ((Φ₂.naturality fpt.op.toLoc).inv.toNatTrans.app idptS) = 𝟙 _ := by
    have h := congrArg (fun τ => τ.toNatTrans.app idptS)
      (Φ₂.naturality fpt.op.toLoc).hom_inv_id
    simpa using h
  have hcomp : ∀ μ : Φ₁ ⟶ Φ₂,
      (μ.as.app (.mk (op U))).toNatTrans.app pt ≫
          ((Φ₂.naturality fpt.op.toLoc).hom.toNatTrans.app idptS) =
        ((Φ₁.naturality fpt.op.toLoc).hom.toNatTrans.app idptS) ≫
          ((P.map fpt.op.toLoc).toFunctor.map ((μ.as.app (.mk (op S))).toNatTrans.app idptS)) := by
    intro μ
    have hnat := congrArg (fun τ => τ.toNatTrans.app idptS) (μ.as.naturality fpt.op.toLoc)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
    exact hnat
  have h1 := hcomp η₁.hom
  have h2 := hcomp η₂.hom
  rw [hid'] at h1
  exact (cancel_mono ((Φ₂.naturality fpt.op.toLoc).hom.toNatTrans.app idptS)).mp (h1.trans h2.symm)


/-- Universal context for the descent identification `θ`: the atlas, the universal
presentation scheme `R0 = π.U` with its two projections, the universal lift isomorphism
`ηR0` from uniqueness of lifts, and the generic-point hypothesis. Bundled so that
`aux_theta_hcompat` and the property lemmas can refer to this context without
re-elaborating every type. Step of
`flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
structure AuxUniverseCtx (K : Type u) [Field K] where
  X : StackOver (Spec (CommRingCat.of K))
  Y : StackOver (Spec (CommRingCat.of K))
  W : IntegralClosedSubstack Y
  ν : normalizationDatum Y W
  Z : IntegralClosedSubstack X
  N : normalizationDatum X Z
  f : StackOver.Hom X Y
  fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y)
  A : SmoothAtlas N.source.X.toSchPseudofunctor
  ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans
    (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor
  αU : (((ψ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left) :
      (schemeStack A.U).toSchPseudofunctor ⟶ (W.W.toStackOver Y).X.toSchPseudofunctor) ≅
    (A.map ≫ N.nu.left ≫ fZ.left)
  R : SpaceRep A.map A.map
  π : EtalePresentation R.space
  ρ1 : π.U ⟶ A.U
  ρ2 : π.U ⟶ A.U
  m : (schemeStack π.U).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} A.map A.map
  hm : m = HodgeAtoms.Stack.ofPresheafHom π.a ≫ R.bicategoricalEquivalence.hom
  e1 : (m ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.map A.map) ≅ HodgeAtoms.schemeStackMap ρ2
  e2 : (m ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} A.map A.map) ≅ HodgeAtoms.schemeStackMap ρ1
  β : ((HodgeAtoms.schemeStackMap ρ2 ≫ A.map) : (schemeStack π.U).toSchPseudofunctor ⟶
      N.source.X.toSchPseudofunctor) ≅
    ((HodgeAtoms.schemeStackMap ρ1 ≫ A.map) : (schemeStack π.U).toSchPseudofunctor ⟶
      N.source.X.toSchPseudofunctor)
  hβdef : β = aux_beta e1 e2 (TauCeti.Stack.twoFiberProduct.iso A.map A.map)
  ηR0 : ((HodgeAtoms.schemeStackMap ρ1 ≫ ψ) : (schemeStack π.U).toSchPseudofunctor ⟶
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor) ≅
    ((HodgeAtoms.schemeStackMap ρ2 ≫ ψ) : (schemeStack π.U).toSchPseudofunctor ⟶
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
  hηR0eq : Bicategory.whiskerRightIso
      (Bicategory.whiskerRightIso ηR0 (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      ν.nu.left ≪≫
      aux_alpha2 (schemeStack π.U).toSchPseudofunctor (schemeStack A.U).toSchPseudofunctor
        (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor
        ν.source.X.toSchPseudofunctor (W.W.toStackOver Y).X.toSchPseudofunctor
        N.source.X.toSchPseudofunctor
        (HodgeAtoms.schemeStackMap ρ1) (HodgeAtoms.schemeStackMap ρ2) ψ
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ν.nu.left A.map
        (N.nu.left ≫ fZ.left) αU β =
    aux_alpha2 (schemeStack π.U).toSchPseudofunctor (schemeStack A.U).toSchPseudofunctor
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor
      ν.source.X.toSchPseudofunctor (W.W.toStackOver Y).X.toSchPseudofunctor
      N.source.X.toSchPseudofunctor
      (HodgeAtoms.schemeStackMap ρ1) (HodgeAtoms.schemeStackMap ρ1) ψ
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ν.nu.left A.map
      (N.nu.left ≫ fZ.left) αU (Iso.refl _)
  hgen : ∀ η : genericPoints A.U,
    StackPoints.ofScheme (A.map ≫ N.nu.left ≫ fZ.left) η.val ∈
      Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
        ν.birationalOpenMap.left))
  hρ1sm : Smooth ρ1
  hR0norm : IsNormalScheme π.U
  hR0loc : IsLocallyNoetherian π.U
  hρ1map : yoneda.map ρ1 = π.a ≫ R.toBase
  hρ2map : yoneda.map ρ2 = π.a ≫ R.toSource

/-- Cover context for one descent datum `(T, a, b, e)`: the étale classifiers
`Q, φQ, πQ`, the fibre of `ηR0` transported to a local isomorphism `eQ`, and the
classifying square data. Step of
`flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
structure AuxCoverCtx {K : Type u} [Field K] (U : AuxUniverseCtx K) where
  T : Scheme.{u}
  a : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))
  b : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))
  e : (U.A.map.app (.mk (op T))).toFunctor.obj a ≅ (U.A.map.app (.mk (op T))).toFunctor.obj b
  Q : Scheme.{u}
  φQ : Q ⟶ U.π.U
  πQ : Q ⟶ T
  etπQ : Etale πQ
  surjπQ : Surjective πQ
  ptR0 : (schemeStack U.π.U).toSchPseudofunctor.obj (.mk (op Q))
  hptR0 : ptR0 = ((HodgeAtoms.schemeStackMap φQ).app (.mk (op Q))).toFunctor.obj
    (((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op Q)).symm (𝟙 Q) :
      (schemeStack Q).toSchPseudofunctor.obj (.mk (op Q))))
  isoE1 : ((U.m ≫ TauCeti.Stack.twoFiberProduct.fst U.A.map U.A.map).app
      (.mk (op Q))).toFunctor.obj ptR0 ≅
    ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0
  isoE2 : ((U.m ≫ TauCeti.Stack.twoFiberProduct.snd U.A.map U.A.map).app
      (.mk (op Q))).toFunctor.obj ptR0 ≅
    ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0
  rho2_to_aQ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0 ≅
    ((schemeStack U.A.U).toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj a
  rho1_to_bQ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0 ≅
    ((schemeStack U.A.U).toSchPseudofunctor.map πQ.op.toLoc).toFunctor.obj b
  fA : T ⟶ U.A.U
  fB : T ⟶ U.A.U
  hφρ2 : φQ ≫ U.ρ2 = πQ ≫ fA
  hφρ1 : φQ ≫ U.ρ1 = πQ ≫ fB
  pR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} U.R.space).obj (.mk (op T))
  hpR : (U.R.bicategoricalEquivalence.inv.app (.mk (op T))).toFunctor.obj ⟨a, b, e⟩ = pR
  hwa : yoneda.map φQ ≫ U.π.a = yoneda.map πQ ≫ yonedaEquiv.symm pR.down.as
  transX : (U.ψ.app (.mk (op Q))).toFunctor.obj
      (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ptR0) ≅
    ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
      πQ.op.toLoc).toFunctor.obj ((U.ψ.app (.mk (op T))).toFunctor.obj a)
  transY : (U.ψ.app (.mk (op Q))).toFunctor.obj
      (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ptR0) ≅
    ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
      πQ.op.toLoc).toFunctor.obj ((U.ψ.app (.mk (op T))).toFunctor.obj b)
  htransX : transX =
    ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE1.symm) ≪≫
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (isoE1 ≪≫ rho2_to_aQ)) ≪≫
      (Cat.Hom.toNatIso (U.ψ.naturality πQ.op.toLoc)).app a
  htransY : transY =
    ((U.ψ.app (.mk (op Q))).toFunctor.mapIso isoE2.symm) ≪≫
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso (isoE2 ≪≫ rho1_to_bQ)) ≪≫
      (Cat.Hom.toNatIso (U.ψ.naturality πQ.op.toLoc)).app b
  eQ : ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
      πQ.op.toLoc).toFunctor.obj ((U.ψ.app (.mk (op T))).toFunctor.obj a) ≅
    ((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
      πQ.op.toLoc).toFunctor.obj ((U.ψ.app (.mk (op T))).toFunctor.obj b)
  heQ : eQ = transX.symm ≪≫
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app ptR0).symm ≪≫
    transY
  hcond : Limits.pullback.fst πQ πQ ≫ πQ = Limits.pullback.snd πQ πQ ≫ πQ



instance liftHom₂EqToHomOfEquality {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (h : f = g) :
    Mathlib.Tactic.BicategoryCoherence.LiftHom₂ (eqToHom h) where
  lift := eqToHom (congrArg (CategoryTheory.FreeBicategory.of.map) h)

/-- The point of the stack of `S` over `Q` classified by `φ : Q ⟶ S`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
def aux_ptφ {S Q : Scheme.{u}} (φ : Q ⟶ S) :
    (schemeStack S).toSchPseudofunctor.obj (.mk (op Q)) :=
  ((HodgeAtoms.schemeStackMap φ).app (.mk (op Q))).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op Q)).symm (𝟙 Q))

/-- Unfolding equation for the point of the stack of `S` over `Q` classified by
`φ : Q ⟶ S`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_ptφ_def {S Q : Scheme.{u}} (φ : Q ⟶ S) :
    aux_ptφ φ =
      ((HodgeAtoms.schemeStackMap φ).app (.mk (op Q))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op Q)).symm (𝟙 Q)) := by rfl

/-- Faithfulness of pullback of isomorphisms along an étale surjection, via uniqueness
in `stack_isom_glue_etale_surjective` (the descent datum of a global isomorphism is
`aux_theta_overlap_compat`).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_iso_faithful_etale_surj {F : StackInGroupoids.{u}}
    {Q T : Scheme.{u}} (q : Q ⟶ T) [Etale q] [Surjective q]
    {x y : F.toSchPseudofunctor.obj (.mk (op T))} (φ₁ φ₂ : x ≅ y)
    (h : (F.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso φ₁ =
      (F.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso φ₂) :
    φ₁ = φ₂ := by
  let pr₁ : Limits.pullback q q ⟶ Q := Limits.pullback.fst q q
  let pr₂ : Limits.pullback q q ⟶ Q := Limits.pullback.snd q q
  have hR : IsPullback pr₁ pr₂ q q := IsPullback.of_hasPullback q q
  have hcompat := aux_theta_overlap_compat q pr₁ pr₂ hR.w x y φ₁
    ((F.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso φ₁) rfl
  exact (stack_isom_glue_etale_surjective F q x y
    ((F.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso φ₁) pr₁ pr₂ hR hcompat).unique
    rfl h.symm

/-- Modification naturality at a point, in `app`-component form: the square relating
the fibre of `μ` at `x` and at its restriction along `f`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_fibre_nat {S : Scheme.{u}} {P₂ : SchPseudofunctor.{u}}
    {Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶ P₂}
    (μ : Φ₁ ⟶ Φ₂) {U V : Scheme.{u}} (f : U ⟶ V)
    (x : (schemeStack S).toSchPseudofunctor.obj (.mk (op V))) :
    ((μ.as.app (.mk (op U))).toNatTrans.app
        (((schemeStack S).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)) ≫
        ((Φ₂.naturality f.op.toLoc).hom.toNatTrans.app x) =
      ((Φ₁.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        ((P₂.map f.op.toLoc).toFunctor.map ((μ.as.app (.mk (op V))).toNatTrans.app x)) := by
  have hnat := congrArg (fun τ => τ.toNatTrans.app x) (μ.as.naturality f.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  exact hnat

/-- The transported fibre of the universal lift isomorphism `ηR0` at a classifying
morphism `φ : Q ⟶ R0`, between the values of `ψ` at two points over `Q` identified
with the `ρ2`- and `ρ1`-transports of the `φ`-point.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_eta_tr {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ)
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    (U.ψ.app (.mk (op Q))).toFunctor.obj aQ ≅
      (U.ψ.app (.mk (op Q))).toFunctor.obj bQ :=
  ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA).symm ≪≫
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
      (aux_ptφ φ)).symm ≪≫
    ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB)

/-- Unfolding equation for the transported `ηR0` fibre `aux_eta_tr`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_tr_def {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ)
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    aux_eta_tr U φ clsA clsB =
      ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA).symm ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ)).symm ≪≫
        ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB) := by rfl

/-- Pullback of a transported `ηR0` fibre along a morphism of test schemes is the
transported fibre at the composite classifying morphism (naturality of `ηR0` and `ψ`).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_pullback {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q Q' : Scheme.{u}} (h : Q' ⟶ Q) (φ : Q ⟶ U.π.U)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ)
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    ∃ clsA' : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj
          (aux_ptφ (h ≫ φ)) ≅
        (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj aQ),
      ∃ clsB' : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj
          (aux_ptφ (h ≫ φ)) ≅
        (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj bQ),
      (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app aQ ≪≫
          (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
            h.op.toLoc).toFunctor.mapIso (aux_eta_tr U φ clsA clsB)) =
        aux_eta_tr U (h ≫ φ) clsA' clsB' ≪≫
          (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app bQ := by
  classical
  have hpt : aux_ptφ φ =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op Q)).symm φ := by
    simp only [aux_ptφ]
    simpa using (schemeStackMap_app_obj_point φ (ψ := 𝟙 Q) (b := op Q)).trans
      (by rw [Category.id_comp])
  have hpt' : aux_ptφ (h ≫ φ) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op Q')).symm (h ≫ φ) := by
    simp only [aux_ptφ]
    simpa using (schemeStackMap_app_obj_point (h ≫ φ) (ψ := 𝟙 Q') (b := op Q')).trans
      (by rw [Category.id_comp])
  have hobj3 : aux_ptφ (h ≫ φ) =
      ((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ) := by
    rw [hpt', hpt]
    symm
    refine (Equiv.eq_symm_apply _).mpr ?_
    exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      (P := yoneda.obj U.π.U) h.op.toLoc _
  have hobjρ : ∀ {ρ : U.π.U ⟶ U.A.U},
      ((HodgeAtoms.schemeStackMap ρ).app (.mk (op Q'))).toFunctor.obj (aux_ptφ (h ≫ φ)) =
      (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
        (((HodgeAtoms.schemeStackMap ρ).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) := by
    intro ρ
    have e1 : ((HodgeAtoms.schemeStackMap ρ).app (.mk (op Q'))).toFunctor.obj
          (aux_ptφ (h ≫ φ)) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q')).symm
          ((h ≫ φ) ≫ ρ) := by
      rw [hpt', schemeStackMap_app_obj_point]
    have e2' : ((HodgeAtoms.schemeStackMap ρ).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q)).symm (φ ≫ ρ) := by
      rw [hpt, schemeStackMap_app_obj_point]
    have e2 : (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          (((HodgeAtoms.schemeStackMap ρ).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.A.U) (op Q')).symm
          ((h ≫ φ) ≫ ρ) := by
      rw [e2', Category.assoc]
      refine (Equiv.eq_symm_apply _).mpr ?_
      exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U.A.U) h.op.toLoc _
    rw [e1, e2]
  haveI : CategoryTheory.IsDiscrete ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q'))) := by
    rw [schemeStack]
    infer_instance
  refine ⟨eqToIso (hobjρ) ≪≫
      (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso clsA),
    eqToIso (hobjρ) ≪≫
      (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso clsB), ?_⟩
  have hnatA : (U.ψ.app (.mk (op Q'))).toFunctor.map
        (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.map clsA.inv) ≫
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
          (aux_ptφ φ))).hom =
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app aQ).hom ≫
        (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsA.inv)) :=
    (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).hom.naturality clsA.inv
  have hnatB : (U.ψ.app (.mk (op Q'))).toFunctor.map
        (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.map clsB.hom) ≫
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app bQ).hom =
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
        (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
          (aux_ptφ φ))).hom ≫
        (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsB.hom)) :=
    (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).hom.naturality clsB.hom
  have hηfibnat := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).hom.naturality (eqToHom hobj3)
  simp only [CategoryTheory.eqToHom_map] at hηfibnat
  have hηnat := aux_fibre_nat U.ηR0.inv h (aux_ptφ φ)
  simp only [← Pseudofunctor.StrongTrans.isoApp_inv] at hηnat
  have hss1iso : (Cat.Hom.toNatIso
        ((HodgeAtoms.schemeStackMap U.ρ1).naturality h.op.toLoc)).app (aux_ptφ φ) =
      eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y)
        hobj3.symm) ≪≫ eqToIso (hobjρ) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hss2iso : (Cat.Hom.toNatIso
        ((HodgeAtoms.schemeStackMap U.ρ2).naturality h.op.toLoc)).app (aux_ptφ φ) =
      eqToIso (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y)
        hobj3.symm) ≪≫ eqToIso (hobjρ) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hΦ1 : ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality h.op.toLoc).hom.toNatTrans.app
        (aux_ptφ φ) =
      ((U.ψ.app (.mk (op Q'))).toFunctor.map
        (((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1).naturality h.op.toLoc)).app
          (aux_ptφ φ)).hom)) ≫
        ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
          (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
            (aux_ptφ φ))).hom := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    rfl
  have hΦ2 : ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality h.op.toLoc).hom.toNatTrans.app
        (aux_ptφ φ) =
      ((U.ψ.app (.mk (op Q'))).toFunctor.map
        (((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2).naturality h.op.toLoc)).app
          (aux_ptφ φ)).hom)) ≫
        ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
          (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
            (aux_ptφ φ))).hom := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    rfl
  have hηinv : (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
        h.op.toLoc).toFunctor.map
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
          (aux_ptφ φ)).inv)) =
      (((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ)).inv) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            (aux_ptφ φ))).inv) ≫
        ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).hom).app (aux_ptφ φ) := by
    have hSiso : (Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ) ≪≫
        (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
            (aux_ptφ φ))) =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            (aux_ptφ φ))) ≪≫
        (Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ) := by
      apply Iso.ext
      simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
      show ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
            h.op.toLoc)).hom).app (aux_ptφ φ) ≫
          (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
            h.op.toLoc).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
              (.mk (op Q)))).hom).app (aux_ptφ φ))) =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0
            (.mk (op Q')))).hom).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            (aux_ptφ φ))) ≫
          ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
            h.op.toLoc)).hom).app (aux_ptφ φ)
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact (aux_fibre_nat U.ηR0.hom h (aux_ptφ φ)).symm
    have hSinv' : (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
            (aux_ptφ φ))).symm ≪≫
        ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ)).symm =
      ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ)).symm ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            (aux_ptφ φ))).symm := congrArg Iso.symm hSiso
    have hSinvhom := congrArg Iso.hom hSinv'
    simp only [Iso.trans_hom, Iso.symm_hom] at hSinvhom
    rw [show (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
            (aux_ptφ φ)).inv)) =
        ((((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map
          h.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app
            (aux_ptφ φ))).inv) from rfl, ← Category.assoc]
    rw [← hSinvhom]
    simp only [Category.assoc]
    rw [show ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).hom).app (aux_ptφ φ) =
        ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).app (aux_ptφ φ)).hom from rfl,
      Iso.inv_hom_id, Category.comp_id]
  apply Iso.ext
  simp only [aux_eta_tr, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, ← Category.assoc]
  rw [show ((U.ψ.app (.mk (op Q))).toFunctor.mapIso clsA).inv =
      ((U.ψ.app (.mk (op Q))).toFunctor.map clsA.inv) from by simp, ← hnatA]
  have hfactor2 : (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map
        ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app (aux_ptφ φ))).symm ≪≫ (U.ψ.app (.mk (op Q))).toFunctor.mapIso clsB).hom) =
      (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app (aux_ptφ φ))).inv)) ≫
        (((U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.map h.op.toLoc).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsB.hom)) := by
    erw [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.mapIso_hom]
  have hfactor2' : ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (aux_ptφ (h ≫ φ)))).symm ≪≫ (U.ψ.app (.mk (op Q'))).toFunctor.mapIso (eqToIso (hobjρ) ≪≫ (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso clsB))).hom =
      ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (aux_ptφ (h ≫ φ)))).inv) ≫ (U.ψ.app (.mk (op Q'))).toFunctor.map ((eqToIso (hobjρ) ≪≫ (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso clsB))).hom := by
    erw [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
    rfl
  erw [hfactor2, hfactor2', hηinv]
  have hΦ2iso : (Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
        h.op.toLoc)).app (aux_ptφ φ) =
      (U.ψ.app (.mk (op Q'))).toFunctor.mapIso
        ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2).naturality h.op.toLoc)).app
          (aux_ptφ φ)) ≪≫
        (Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
          (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
            (aux_ptφ φ)) := by
    apply Iso.ext
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
    show ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
          h.op.toLoc)).hom).app (aux_ptφ φ) =
      (U.ψ.app (.mk (op Q'))).toFunctor.map
        (((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2).naturality
          h.op.toLoc)).hom).app (aux_ptφ φ)) ≫
        ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).hom).app
          (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
            (aux_ptφ φ))
    simp only [Cat.Hom.toNatIso_hom]
    exact hΦ2
  have hΦ2inv : ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
        h.op.toLoc)).app (aux_ptφ φ)).inv =
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).inv).app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) ≫
        (U.ψ.app (.mk (op Q'))).toFunctor.map
          (((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2).naturality
            h.op.toLoc)).inv).app (aux_ptφ φ)) := by
    have h2 := congrArg Iso.inv hΦ2iso
    simp at h2 ⊢
    exact h2
  have hηfibinvnat := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp U.ηR0.symm (.mk (op Q')))).hom.naturality (eqToHom hobj3)
  simp only [CategoryTheory.eqToHom_map] at hηfibinvnat
  have hss1homApp : ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1).naturality
        h.op.toLoc)).app (aux_ptφ φ)).hom =
      eqToHom (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm) ≫ eqToHom (hobjρ (ρ := U.ρ1)) := by
    have hcc := congrArg Iso.hom hss1iso
    simpa using hcc
  have hss2inv : ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ2).naturality
        h.op.toLoc)).inv).app (aux_ptφ φ) =
      eqToHom (hobjρ (ρ := U.ρ2)).symm ≫ eqToHom (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm).symm := by
    have hcc := congrArg Iso.inv hss2iso
    simpa using hcc
  have hcancelψ : ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).app
        (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))).hom ≫
      ((Cat.Hom.toNatIso (U.ψ.naturality h.op.toLoc)).inv).app (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) = 𝟙 _ := by
    simp
  have hcancel1 : eqToHom (congrArg
        (fun y => (((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).app (.mk (op Q'))).toFunctor.obj y))
        hobj3) ≫
      eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)) = 𝟙 _ := by
    have htr := eqToHom_trans (congrArg (fun y => (((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).app (.mk (op Q'))).toFunctor.obj y)) hobj3)
      (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm))
    rw [htr, ← eqToHom_refl]
    congr 1
    rfl
  have hbracket : eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm).symm) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) ≫
        eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (aux_ptφ (h ≫ φ))).inv) := by
    have h2 := congrArg (fun τ => τ ≫ eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)))
      hηfibinvnat
    have h2' : eqToHom (congrArg (((HodgeAtoms.schemeStackMap U.ρ2 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).app (.mk (op Q'))).toFunctor.obj) hobj3) ≫
          ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0.symm (.mk (op Q')))).hom).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))) ≫ eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm))) =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0.symm (.mk (op Q')))).hom).app (aux_ptφ (h ≫ φ))) := by
      erw [← Category.assoc, h2, Category.assoc, hcancel1, Category.comp_id]
    erw [show ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0.symm (.mk (op Q')))).hom).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ)) =
        ((U.ηR0.inv.as.app (.mk (op Q'))).toNatTrans.app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))) from by
          simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_hom]] at h2'
    rw [show (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) =
        ((Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q'))).inv).toNatTrans.app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ)) from rfl,
      show (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app
          (aux_ptφ (h ≫ φ))).inv) =
        ((Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q'))).inv).toNatTrans.app
          (aux_ptφ (h ≫ φ)) from rfl]
    erw [show ((Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q'))).inv).toNatTrans.app
          (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ)) =
        ((U.ηR0.inv.as.app (.mk (op Q'))).toNatTrans.app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))) from by
          simp [Pseudofunctor.StrongTrans.isoApp_inv]]
    exact h2'
  have hbracket3 : eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm).symm) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) ≫
        eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)) =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (aux_ptφ (h ≫ φ))).inv) := hbracket
  have hbracket : ∀ {Z : (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor.obj (.mk (op Q'))}
      (f : (((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).app (.mk (op Q'))).toFunctor.obj
        (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))) ⟶ Z),
      eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm).symm) ≫
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) ≫
          eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)) ≫
          f =
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (aux_ptφ (h ≫ φ))).inv) ≫
          f := by
    intro Z f
    erw [← Category.assoc (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) (eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm))) f, ← Category.assoc (eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm).symm)) ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q')))).app (((schemeStack U.π.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (aux_ptφ φ))).inv) ≫ (eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (congrArg (fun y => ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q'))).toFunctor.obj y) hobj3.symm)))) f, hbracket3]
    rfl
  rw [hΦ2inv, hss2inv]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, ← Category.assoc]
  rw [show ((Cat.Hom.toNatIso ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
        h.op.toLoc)).hom).app (aux_ptφ φ) =
      ((HodgeAtoms.schemeStackMap U.ρ1 ≫ U.ψ : (schemeStack U.π.U).toSchPseudofunctor ⟶ (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor).naturality
        h.op.toLoc).hom.toNatTrans.app (aux_ptφ φ) from by
        simp only [Cat.Hom.toNatIso_hom], hΦ1, hss1homApp]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map, Category.assoc]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hbracket, ← hnatB]
  simp [Category.assoc, CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map,
    CategoryTheory.Functor.mapIso_hom, Iso.trans_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
  erw [show (U.ψ.app (.mk (op Q'))).toFunctor.map
        (eqToHom (hobjρ (ρ := U.ρ1)) ≫
          (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.map
            clsB.hom)) =
      eqToHom (congrArg (U.ψ.app (.mk (op Q'))).toFunctor.obj (hobjρ (ρ := U.ρ1))) ≫
        (U.ψ.app (.mk (op Q'))).toFunctor.map
          (((schemeStack U.A.U).toSchPseudofunctor.map h.op.toLoc).toFunctor.map
            clsB.hom) from by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map]]
  simp only [Category.assoc]

/-- Fibre of `e.inv ≫ e.hom = 𝟙` for a strong-transformation isomorphism between
`Cat`-valued pseudofunctors on a bicategory.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_iso_fibre_inv_hom {B : Type*} [Bicategory B]
    {P₀ P : B ⥤ᵖ Cat} {Φ₁ Φ₂ : P₀ ⟶ P} (e : Φ₁ ≅ Φ₂)
    {b : B} (y : P₀.obj b) :
    ((e.inv.as.app b).toNatTrans.app y) ≫
      ((e.hom.as.app b).toNatTrans.app y) = 𝟙 _ := by
  exact congrArg (fun μ => (μ.as.app b).toNatTrans.app y) e.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_alpha2` with the reflexivity `β`: the associator factors are
identities, leaving the `αU` fibre at the `ρ1`-point.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alpha2_fibre_refl {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    ((aux_alpha2 (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor U.N.source.X.toSchPseudofunctor (HodgeAtoms.schemeStackMap U.ρ1) (HodgeAtoms.schemeStackMap U.ρ1) U.ψ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map (U.N.nu.left ≫ U.fZ.left) U.αU (Iso.refl _)).hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ) =
      (U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) := by
  simp only [aux_alpha2, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]
  simp [Pseudofunctor.StrongTrans.whiskerRight_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerRight_app, Cat.whiskerLeft_app, Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]

set_option backward.isDefEq.respectTransparency false in
/-- Fibre of `aux_alpha2` with the universal `β`: the associator factors are
identities, leaving the `αU` fibre at the `ρ2`-point followed by the `β` fibre.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alpha2_fibre_beta {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    ((aux_alpha2 (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor U.N.source.X.toSchPseudofunctor (HodgeAtoms.schemeStackMap U.ρ1) (HodgeAtoms.schemeStackMap U.ρ2) U.ψ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map (U.N.nu.left ≫ U.fZ.left) U.αU U.β).hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ) =
      (U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) ≫ ((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
  simp only [aux_alpha2, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans, CategoryTheory.Functor.associator_hom_app, CategoryTheory.Functor.associator_inv_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- `αU` naturality at `clsB.hom`, transported to `Y` by the inclusion.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_alphaUnatB {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsB.hom) ≫ ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app bQ) =
      ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) ≫ ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom)) := by
    have h := congrArg (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map) ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.naturality clsB.hom)
    simp only [CategoryTheory.Functor.map_comp] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- Composite-functor maps are the whiskered `ψ`-maps (definitionally).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_PhiB {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsB.hom) = ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫ U.ν.nu.left).app (.mk (op Q))).toFunctor.map clsB.hom) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composite-functor maps are the whiskered `ψ`-maps (definitionally).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_PhiAinv {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {aQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ) :
    (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsA.inv) = ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫ U.ν.nu.left).app (.mk (op Q))).toFunctor.map clsA.inv) := rfl

/-- The whiskered `ηR0` fibre inverse, as a composite-functor map.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_PhiEta {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ηR0.inv.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) = ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0.symm (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left).hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `κ` naturality at `clsB.hom`, in composite-functor form.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_natB {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {κ : (((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫
        U.ν.nu.left) ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left :
        (schemeStack U.A.U).toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      (U.A.map ≫ U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsB.hom) ≫ (κ.hom.as.app (.mk (op Q))).toNatTrans.app bQ =
      (κ.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) ≫ ((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom) :=
  (κ.hom.as.app (.mk (op Q))).toNatTrans.naturality clsB.hom

set_option backward.isDefEq.respectTransparency false in
/-- `hfZiso.hom` naturality at `ν(A(clsB.hom))`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_hfZnatB {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom)) ≫ ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj bQ))) =
      ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))))) ≫ ((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom) :=
  (hfZiso.hom.as.app (.mk (op Q))).toNatTrans.naturality ((U.N.nu.left.app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom))

set_option backward.isDefEq.respectTransparency false in
/-- `hfZiso.hom` naturality at `ν(β fibre)`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_hfZnatβ {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ))) ≫ ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))))) =
      ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))))) ≫ ((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left).app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) :=
  (hfZiso.hom.as.app (.mk (op Q))).toNatTrans.naturality ((U.N.nu.left.app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)))

set_option backward.isDefEq.respectTransparency false in
/-- `hfZiso.hom` naturality at `ν(A(clsA.inv))`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_hfZnatAinv {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {aQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ) :
    ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsA.inv)) ≫ ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))))) =
      ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj aQ))) ≫ ((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsA.inv) :=
  (hfZiso.hom.as.app (.mk (op Q))).toNatTrans.naturality ((U.N.nu.left.app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsA.inv))

/-- The `κ`-relation from `hαUκ`: whiskered `αU` fibre equals `κ` fibre followed
by the `hfZiso` inverse fibre.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_rel {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {κ : (((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫
        U.ν.nu.left) ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left :
        (schemeStack U.A.U).toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      (U.A.map ≫ U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    (hαUκ : ∀ {T : Scheme.{u}}
      (a : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))),
      (((U.αU.hom ▷ (ClosedSubstack.inclusionOver U.Y U.W.W).left).as.app
          (.mk (op T))).toNatTrans.app a) =
        (((κ.hom.as.app (.mk (op T))).toNatTrans.app a) ≫
          ((hfZiso.inv.as.app (.mk (op T))).toNatTrans.app
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))) ≫
        𝟙 (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op T))).toFunctor.obj
          ((U.fZ.left.app (.mk (op T))).toFunctor.obj
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))))
    {Q : Scheme.{u}} :
    ∀ x : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q)),
      ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app x) = (κ.hom.as.app (.mk (op Q))).toNatTrans.app x ≫ ((hfZiso.inv.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj x))) := by
  intro x
  have h := hαUκ x
  rw [show (((U.αU.hom ▷ (ClosedSubstack.inclusionOver U.Y U.W.W).left).as.app (.mk (op Q))).toNatTrans.app x) =
      (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app x)) from rfl] at h
  erw [Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The `κ` fibre expressed through the whiskered `αU` fibre and `hfZiso.hom`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_kappa_fib_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {κ : (((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫
        U.ν.nu.left) ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left :
        (schemeStack U.A.U).toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      (U.A.map ≫ U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    (hαUκ : ∀ {T : Scheme.{u}}
      (a : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))),
      (((U.αU.hom ▷ (ClosedSubstack.inclusionOver U.Y U.W.W).left).as.app
          (.mk (op T))).toNatTrans.app a) =
        (((κ.hom.as.app (.mk (op T))).toNatTrans.app a) ≫
          ((hfZiso.inv.as.app (.mk (op T))).toNatTrans.app
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))) ≫
        𝟙 (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op T))).toFunctor.obj
          ((U.fZ.left.app (.mk (op T))).toFunctor.obj
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))))
    {Q : Scheme.{u}} :
    ∀ x : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q)),
      (κ.hom.as.app (.mk (op Q))).toNatTrans.app x = ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app x) ≫ ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj x))) := by
  intro x
  have hκrel := aux_kappa_rel U hαUκ x
  rw [← Category.comp_id ((κ.hom.as.app (.mk (op Q))).toNatTrans.app x)]
  erw [← aux_iso_fibre_inv_hom hfZiso ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj x))]
  erw [← Category.assoc ((κ.hom.as.app (.mk (op Q))).toNatTrans.app x) ((hfZiso.inv.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj x))) ((hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj x)))]
  rw [← hκrel]

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of `hηeq` at the `φ`-point, with both alpha routes decomposed.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_kappa_hfib2 {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    (((Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0.symm (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left).hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) ≫ (U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) = (U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) ≫ ((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
  have hηeq : Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0.symm
        (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left ≪≫
        aux_alpha2 (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
          U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor
          U.N.source.X.toSchPseudofunctor
          (HodgeAtoms.schemeStackMap U.ρ1) (HodgeAtoms.schemeStackMap U.ρ1) U.ψ
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map
          (U.N.nu.left ≫ U.fZ.left) U.αU (Iso.refl _) =
      aux_alpha2 (schemeStack U.π.U).toSchPseudofunctor (schemeStack U.A.U).toSchPseudofunctor
          (U.ν.sourceWhole.W.toStackOver U.ν.source).X.toSchPseudofunctor
          U.ν.source.X.toSchPseudofunctor (U.W.W.toStackOver U.Y).X.toSchPseudofunctor
          U.N.source.X.toSchPseudofunctor
          (HodgeAtoms.schemeStackMap U.ρ1) (HodgeAtoms.schemeStackMap U.ρ2) U.ψ
          (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left U.ν.nu.left U.A.map
          (U.N.nu.left ≫ U.fZ.left) U.αU U.β := by
    have e1 : Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0.symm
        (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left =
      (Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0
        (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left).symm := rfl
    rw [e1, ← U.hηR0eq]
    erw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  rw [← aux_alpha2_fibre_refl U φ, ← aux_alpha2_fibre_beta U φ]
  exact congrArg (fun η => (η.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) hηeq



set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for the generic bicategory alpha2 chain `aux_alpha2`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_alpha2_def {B : Type*} [Bicategory B] (P Q R S T U : B)
    (s₁ s₂ : P ⟶ Q) (ψ : Q ⟶ R) (ι : R ⟶ S) (ν : S ⟶ T) (A : Q ⟶ U) (nn : U ⟶ T)
    (αU : ((ψ ≫ ι) ≫ ν) ≅ (A ≫ nn)) (β : (s₂ ≫ A) ≅ (s₁ ≫ A)) :
    aux_alpha2 P Q R S T U s₁ s₂ ψ ι ν A nn αU β =
      Bicategory.whiskerRightIso (α_ s₂ ψ ι) ν ≪≫
        (α_ s₂ (ψ ≫ ι) ν) ≪≫
        Bicategory.whiskerLeftIso s₂ αU ≪≫
        (α_ s₂ A nn).symm ≪≫
        Bicategory.whiskerRightIso β nn ≪≫
        (α_ s₁ A nn) := by rfl

/-- Associativity transport for a two-factor equality, used as a rewrite rule with a
trailing morphism: `f \u226b g \u226b w = a \u226b b \u226b w` from `f \u226b g = a \u226b b`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_assoc_rw {C : Type*} [Category C] {X Y Y' Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {a : X ⟶ Y'} {b : Y' ⟶ Z} {W : C} {w : Z ⟶ W}
    (h : f ≫ g = a ≫ b) : f ≫ g ≫ w = a ≫ b ≫ w := by
  simp only [← Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
/-- κ-compatibility of a transported `ηR0` fibre: the `κ`-derived lift isomorphism
`αU` identifies both whiskered alphas with `κ` fibres, and the `β` fibre (the universal
isomorphism in the atlas source) is the RHS isomorphism.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_eta_kappa {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {κ : (((U.ψ ≫ (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) ≫
        U.ν.nu.left) ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left :
        (schemeStack U.A.U).toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      (U.A.map ≫ U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    {hfZiso : ((U.fZ.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left) :
        (U.Z.W.toStackOver U.X).X.toSchPseudofunctor ⟶ U.Y.X.toSchPseudofunctor) ≅
      ((ClosedSubstack.inclusionOver U.X U.Z.W).left ≫ U.f.left)}
    (hαUκ : ∀ {T : Scheme.{u}}
      (a : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))),
      (((U.αU.hom ▷ (ClosedSubstack.inclusionOver U.Y U.W.W).left).as.app
          (.mk (op T))).toNatTrans.app a) =
        (((κ.hom.as.app (.mk (op T))).toNatTrans.app a) ≫
          ((hfZiso.inv.as.app (.mk (op T))).toNatTrans.app
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))) ≫
        𝟙 (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op T))).toFunctor.obj
          ((U.fZ.left.app (.mk (op T))).toFunctor.obj
            ((U.N.nu.left.app (.mk (op T))).toFunctor.obj
              ((U.A.map.app (.mk (op T))).toFunctor.obj a)))))
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ)
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ) :
    ((((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫
          (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.mapIso
          (aux_eta_tr U φ clsA clsB)).hom ≫
        (κ.hom.as.app (.mk (op Q))).toNatTrans.app bQ =
      (κ.hom.as.app (.mk (op Q))).toNatTrans.app aQ ≫
        ((((U.N.nu.left ≫ (ClosedSubstack.inclusionOver U.X U.Z.W).left ≫
            U.f.left).app (.mk (op Q))).toFunctor.mapIso
          (((U.A.map.app (.mk (op Q))).toFunctor.mapIso clsA).symm ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.β (.mk (op Q)))).app
              (aux_ptφ φ)) ≪≫
            ((U.A.map.app (.mk (op Q))).toFunctor.mapIso clsB)))).hom := by
  classical
  have hηfib2 := aux_eta_kappa_hfib2 U φ
  have hκrel := aux_kappa_rel (Q := Q) U hαUκ
  have hκfib_eq := aux_kappa_fib_eq (Q := Q) U hαUκ
  have hαUnatAinv :
      (((ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left ≫ U.ν.nu.left ≫ (ClosedSubstack.inclusionOver U.Y U.W.W).left).app (.mk (op Q))).toFunctor.map ((U.ψ.app (.mk (op Q))).toFunctor.map clsA.inv) ≫ ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) =
        ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app aQ) ≫ ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.A.map.app (.mk (op Q))).toFunctor.map clsA.inv)) :=
    (CategoryTheory.Functor.whiskerRight ((U.αU.hom.as.app (.mk (op Q))).toNatTrans)
      ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor).naturality clsA.inv
  have hΦψAinv := aux_kappa_PhiAinv U φ clsA
  have hΦη := aux_kappa_PhiEta U φ
  have hκnatB := aux_kappa_natB (κ := κ) U φ clsB
  have hfZnatβ := aux_kappa_hfZnatβ (hfZiso := hfZiso) U φ
  have hfZnatAinv := aux_kappa_hfZnatAinv (hfZiso := hfZiso) U φ clsA
  have hmap := congrArg (((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map) hηfib2
  simp only [CategoryTheory.Functor.map_comp] at hmap
  have hηκ : ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((Bicategory.whiskerRightIso (Bicategory.whiskerRightIso U.ηR0.symm (ClosedSubstack.inclusionOver U.ν.source U.ν.sourceWhole.W).left) U.ν.nu.left).hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) ≫ (κ.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) =
      ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map ((U.αU.hom.as.app (.mk (op Q))).toNatTrans.app (((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) ≫ ((ClosedSubstack.inclusionOver U.Y U.W.W).left.app (.mk (op Q))).toFunctor.map (((U.N.nu.left ≫ U.fZ.left).app (.mk (op Q))).toFunctor.map ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ))) ≫ (hfZiso.hom.as.app (.mk (op Q))).toNatTrans.app ((U.N.nu.left.app (.mk (op Q))).toFunctor.obj ((U.A.map.app (.mk (op Q))).toFunctor.obj (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)))) := by
    rw [hκfib_eq (((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))]
    exact aux_assoc_rw hmap
  have hβfibhom : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.β (.mk (op Q)))).app (aux_ptφ φ)).hom =
      ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hηfibinv : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.ηR0 (.mk (op Q)))).app (aux_ptφ φ)).inv =
      ((U.ηR0.inv.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
    simp only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  rw [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_hom]
  simp only [aux_eta_tr_def, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp,
    hβfibhom, hηfibinv]
  rw [CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [hκnatB, hΦη, hΦψAinv, ← aux_kappa_PhiAinv U φ clsA, reassoc_of% hηκ,
    aux_assoc_rw hαUnatAinv, aux_assoc_rw hfZnatβ, aux_assoc_rw hfZnatAinv,
    reassoc_of% (hκfib_eq aQ).symm]

/-- The object of the composite `m \u226b fst` at a classifying point is the `fst`-object
of the classifying point of `m` (definitional equality of composite functors).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
def aux_fstObj_comp_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (χ : Q ⟶ U.π.U) :
    (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app
          (.mk (op Q))).toFunctor.obj (aux_ptφ χ)) =
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map) ≫ U.A.map).app
        (.mk (op Q))).toFunctor.obj ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ)) :=
  rfl

/-- The object of the composite `m \u226b snd` at a classifying point is the `snd`-object
of the classifying point of `m` (definitional equality of composite functors).
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
def aux_sndObj_comp_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (χ : Q ⟶ U.π.U) :
    (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≫ U.A.map).app
        (.mk (op Q))).toFunctor.obj ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ)) =
      (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app
          (.mk (op Q))).toFunctor.obj (aux_ptφ χ)) :=
  rfl

/-- Fibre of the universal `β` at a classifying point: the `e1`-fibre inverse, the
isomorphism component of the classifying point of the two-fibre product, and the
`e2`-fibre.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_fibre_hom {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ : Q ⟶ U.π.U) :
    ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) =
      (U.A.map.app (.mk (op Q))).toFunctor.map
          ((U.e1.inv.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) ≫
        eqToHom (aux_fstObj_comp_eq U φ) ≫
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) ≫
        eqToHom (by exact Eq.refl _ : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map) ≫ U.A.map).app (.mk (op Q))).toFunctor.obj ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) = (U.A.map.app (.mk (op Q))).toFunctor.obj (((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) ≫
        (U.A.map.app (.mk (op Q))).toFunctor.map
          ((U.e2.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) := by
  rw [U.hβdef]
  simp [aux_beta_def, Pseudofunctor.StrongTrans.associator_hom_as_app,
    Cat.associator_hom_toNatTrans, CategoryTheory.Functor.associator_hom_app, aux_fstObj_comp_eq, aux_sndObj_comp_eq]
  erw [show eqToHom (aux_sndObj_comp_eq U φ) = 𝟙 _ from rfl, Category.id_comp]
  rfl

/-- Two classifying morphisms to the universal presentation scheme with the same
composite to the representing space classify the same point of the two-fibre product
under `m`.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_m_obj_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ ψ : Q ⟶ U.π.U)
    (hπa : yoneda.map φ ≫ U.π.a = yoneda.map ψ ≫ U.π.a) :
    ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) =
      ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ)) := by
  classical
  have hpt : ∀ χ : Q ⟶ U.π.U, aux_ptφ χ =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op Q)).symm χ := by
    intro χ
    simp only [aux_ptφ_def]
    simpa using (schemeStackMap_app_obj_point χ (ψ := 𝟙 Q) (b := op Q)).trans
      (by rw [Category.id_comp])
  have hspace : ∀ χ : Q ⟶ U.π.U,
      ((HodgeAtoms.Stack.ofPresheafHom U.π.a).app (.mk (op Q))).toFunctor.obj (aux_ptφ χ) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op Q)).symm
          (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a)) := by
    intro χ
    refine (Equiv.eq_symm_apply _).mpr ?_
    rw [hpt χ, Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  have key : ∀ χ : Q ⟶ U.π.U, ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ χ)) =
      ((U.R.bicategoricalEquivalence.hom.app (.mk (op Q))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op Q)).symm
          (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a)))) := by
    intro χ
    rw [U.hm]
    exact congrArg _ (hspace χ)
  rw [key φ, key ψ, hπa]

/-- Transport of the `β` fibre between two classifying morphisms with the same
composite to the representing space: after transporting by classifying isomorphisms
to common points, the `β` fibres agree, since the classifying two-fibre-product
points and their isomorphism components agree and the scheme-stack fibres are
discrete.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_beta_fibre_transport {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {Q : Scheme.{u}} (φ ψ : Q ⟶ U.π.U)
    (hπa : yoneda.map φ ≫ U.π.a = yoneda.map ψ ≫ U.π.a)
    {aQ bQ : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
    (clsA : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ aQ)
    (clsB : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ φ) ≅ bQ)
    (clsA' : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ ψ) ≅ aQ)
    (clsB' : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj
        (aux_ptφ ψ) ≅ bQ) :
    (U.A.map.app (.mk (op Q))).toFunctor.map clsA.inv ≫
        ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ φ)) ≫
        (U.A.map.app (.mk (op Q))).toFunctor.map clsB.hom =
      (U.A.map.app (.mk (op Q))).toFunctor.map clsA'.inv ≫
        ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ ψ)) ≫
        (U.A.map.app (.mk (op Q))).toFunctor.map clsB'.hom := by
  classical
  have hz : ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) =
      ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ)) := aux_m_obj_eq U φ ψ hπa
  haveI : CategoryTheory.IsDiscrete ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))) := by
    rw [schemeStack]
    infer_instance
  have hzFst : ((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ) =
      ((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ) :=
    congrArg (fun z => (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj z) hz
  have hzSnd : ((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ) =
      ((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ) :=
    congrArg (fun z => (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj z) hz
  have hkAinv : (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app
        (aux_ptφ φ)) ≪≫ clsA).inv =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app
        (aux_ptφ ψ)) ≪≫ clsA').inv ≫
        eqToHom hzFst.symm :=
    Subsingleton.elim _ _
  have hkBhom : (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app
        (aux_ptφ φ)) ≪≫ clsB).hom =
      eqToHom hzSnd ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app
          (aux_ptφ ψ)) ≪≫ clsB').hom :=
    Subsingleton.elim _ _
  have hziso : ∀ (z1 z2 : (((TauCeti.Stack.twoFiberProduct.{u + 1, u} U.A.map U.A.map)).obj
        (.mk (op Q)))) (h : z1 = z2),
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app z1 =
        eqToHom (congrArg (fun z => (U.A.map.app (.mk (op Q))).toFunctor.obj
          ((((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app
            (.mk (op Q))).toFunctor.obj z)) h) ≫
          ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app
            (.mk (op Q))).toNatTrans.app z2 ≫
          eqToHom (congrArg (fun z => (U.A.map.app (.mk (op Q))).toFunctor.obj
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app
              (.mk (op Q))).toFunctor.obj z)) h).symm := by
    intro z1 z2 h
    subst h
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    erw [eqToHom_refl, Category.comp_id]
  have hzFstA : (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) =
      (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ)) :=
    congrArg _ hzFst
  have hzSndA : (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ φ)) =
      (U.A.map.app (.mk (op Q))).toFunctor.obj
        (((U.m ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.A.map U.A.map)).app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ)) :=
    congrArg _ hzSnd
  have hziso' : (eqToHom (aux_fstObj_comp_eq U φ) ≫
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ φ))) ≫
        eqToHom (aux_sndObj_comp_eq U φ) =
      eqToHom hzFstA ≫
        eqToHom (aux_fstObj_comp_eq U ψ) ≫
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj (aux_ptφ ψ)) ≫
        eqToHom (aux_sndObj_comp_eq U ψ) ≫
        eqToHom hzSndA.symm := by
    erw [hziso _ _ hz]
    erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have e1inv : ∀ χ : Q ⟶ U.π.U,
      (U.e1.inv.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ χ) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app
          (aux_ptφ χ)).inv := by
    intro χ
    simp only [CategoryTheory.Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv]
  have e2hom : ∀ χ : Q ⟶ U.π.U,
      (U.e2.hom.as.app (.mk (op Q))).toNatTrans.app (aux_ptφ χ) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app
          (aux_ptφ χ)).hom := by
    intro χ
    simp only [CategoryTheory.Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
  have hsplitB' : (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ((aux_ptφ φ))) ≪≫ clsB).hom =
      eqToHom hzSndA ≫ (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ((aux_ptφ ψ))) ≪≫ clsB').hom := by
    rw [hkBhom, CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map]
  have h1c : eqToHom (congrArg (U.A.map.app (.mk (op Q)) |>.toFunctor.obj) hzFst.symm) ≫
      eqToHom hzFstA = 𝟙 _ := by
    rw [eqToHom_trans]
    rfl
  have h2c : eqToHom hzSndA.symm ≫ eqToHom hzSndA = 𝟙 _ := by
    rw [eqToHom_trans]
    rfl
  have stepA : ∀ (χ : Q ⟶ U.π.U)
      {aQ' bQ' : (schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op Q))}
      (clsAχ : ((HodgeAtoms.schemeStackMap U.ρ2).app (.mk (op Q))).toFunctor.obj ((aux_ptφ χ)) ≅ aQ')
      (clsBχ : ((HodgeAtoms.schemeStackMap U.ρ1).app (.mk (op Q))).toFunctor.obj ((aux_ptφ χ)) ≅ bQ'),
      (U.A.map.app (.mk (op Q))).toFunctor.map clsAχ.inv ≫
          ((U.β.hom.as.app (.mk (op Q))).toNatTrans.app ((aux_ptφ χ))) ≫
          (U.A.map.app (.mk (op Q))).toFunctor.map clsBχ.hom =
        (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app ((aux_ptφ χ))) ≪≫ clsAχ).inv ≫
          eqToHom (aux_fstObj_comp_eq U χ) ≫
          ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj ((aux_ptφ χ))) ≫
          eqToHom (aux_sndObj_comp_eq U χ) ≫
          (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ((aux_ptφ χ))) ≪≫ clsBχ).hom := by
    intro χ aQ' bQ' clsAχ clsBχ
    rw [aux_beta_fibre_hom U χ, e1inv χ, e2hom χ]
    repeat erw [Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc _ clsAχ.inv]
    repeat erw [Category.assoc]
    erw [← CategoryTheory.Functor.map_comp, ← Iso.trans_inv, ← Iso.trans_hom]
  have stepB : (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app ((aux_ptφ φ))) ≪≫ clsA).inv ≫
        eqToHom (aux_fstObj_comp_eq U φ) ≫
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj ((aux_ptφ φ))) ≫
        eqToHom (aux_sndObj_comp_eq U φ) ≫
        (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ((aux_ptφ φ))) ≪≫ clsB).hom =
      (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app ((aux_ptφ ψ))) ≪≫ clsA').inv ≫
        eqToHom (aux_fstObj_comp_eq U ψ) ≫
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} U.A.map U.A.map).hom.as.app (.mk (op Q))).toNatTrans.app ((U.m.app (.mk (op Q))).toFunctor.obj ((aux_ptφ ψ))) ≫
        eqToHom (aux_sndObj_comp_eq U ψ) ≫
        (U.A.map.app (.mk (op Q))).toFunctor.map (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e2 (.mk (op Q)))).app ((aux_ptφ ψ))) ≪≫ clsB').hom := by
    conv_lhs =>
      arg 2
      rw [← Category.assoc, ← Category.assoc, hziso']
    rw [hkAinv,
      CategoryTheory.Functor.map_comp _
        ((((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.e1 (.mk (op Q)))).app (aux_ptφ ψ)) ≪≫ clsA').inv)
        (eqToHom hzFst.symm), CategoryTheory.eqToHom_map, hsplitB']
    repeat erw [Category.assoc]
    rw [reassoc_of% h1c, reassoc_of% h2c]
  exact (stepA φ clsA clsB).trans (stepB.trans (stepA ψ clsA' clsB').symm)






/-- The defining equality of `m` as an isomorphism: `U.m` is the composite of the
presentation atlas map and the bicategorical equivalence.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_hmIso {K : Type u} [Field K] (U : AuxUniverseCtx K) :
    (U.m ≅ HodgeAtoms.Stack.ofPresheafHom U.π.a ≫
      U.R.bicategoricalEquivalence.hom) :=
  eqToIso U.hm

/-- Generalised object equality for `m`: for a point of the presentation scheme
classified by `\u03b1 \u226b q`, its image under `m` equals the image of the point classified
by `\u03b1 \u226b p`, when `p` and `q` have the same composite to the representing space.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
theorem aux_m_obj_eq_gen {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S T : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) (α : T ⟶ S) :
    (U.m.app (.mk (op T))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap q).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op T)).symm α)) =
      (U.m.app (.mk (op T))).toFunctor.obj
        (((HodgeAtoms.schemeStackMap p).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op T)).symm α)) := by
  classical
  have hptq : ((HodgeAtoms.schemeStackMap q).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op T)).symm α) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op T)).symm (α ≫ q) :=
    schemeStackMap_app_obj_point q (ψ := α) (b := op T)
  have hptp : ((HodgeAtoms.schemeStackMap p).app (.mk (op T))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op T)).symm α) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op T)).symm (α ≫ p) :=
    schemeStackMap_app_obj_point p (ψ := α) (b := op T)
  have hspace : ∀ χ : T ⟶ U.π.U,
      ((HodgeAtoms.Stack.ofPresheafHom U.π.a).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op T)).symm χ) =
        (Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op T)).symm
          (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a)) := by
    intro χ
    refine (Equiv.eq_symm_apply _).mpr ?_
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
      Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  have key : ∀ χ : T ⟶ U.π.U,
      (U.m.app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.π.U) (op T)).symm χ) =
        (U.R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op T)).symm
            (CategoryTheory.yonedaEquiv (yoneda.map χ ≫ U.π.a))) := by
    intro χ
    rw [U.hm]
    exact congrArg _ (hspace χ)
  have hchi : yoneda.map (α ≫ q) ≫ U.π.a = yoneda.map (α ≫ p) ≫ U.π.a := by
    simp only [Functor.map_comp, Category.assoc, ← hw]
  rw [hptq, hptp, key (α ≫ q), key (α ≫ p)]
  exact congrArg (fun z => (U.R.bicategoricalEquivalence.hom.app (.mk (op T))).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := U.R.space) (op T)).symm
      (CategoryTheory.yonedaEquiv z))) hchi

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the classifying morphism `m` along two classifying morphisms with
the same composite to the representing space: `schemeStackMap q` followed by `m`
and `schemeStackMap p` followed by `m` are isomorphic, via the presentation square.
Step of `flat_pullback_normalized_divisor_local_orders_lift_g_theta_of_unique`. -/
noncomputable def aux_m_eq {K : Type u} [Field K] (U : AuxUniverseCtx K)
    {S : Scheme.{u}} (p q : S ⟶ U.π.U)
    (hw : yoneda.map p ≫ U.π.a = yoneda.map q ≫ U.π.a) :
    (HodgeAtoms.schemeStackMap q ≫ U.m) ≅ (HodgeAtoms.schemeStackMap p ≫ U.m) := by
  refine Pseudofunctor.StrongTrans.isoMk
    (fun b : LocallyDiscrete Scheme.{u}ᵒᵖ => Cat.Hom.isoMk (NatIso.ofComponents
      (fun pt => eqToIso (aux_m_obj_eq_gen U p q hw
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b.as pt))) ?_)) ?_
  · intro X Y f
    have thin : ∀ (x y : (schemeStack S).toSchPseudofunctor.obj b) (k l : x ⟶ y), k = l := by
      intro x y k l
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj S).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj S).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have hXY : X = Y := by
      let X' : ULift.{u + 1} (Discrete ((yoneda.obj S).obj b.as)) := X
      let Y' : ULift.{u + 1} (Discrete ((yoneda.obj S).obj b.as)) := Y
      have hdown : X'.down = Y'.down := Discrete.ext (Discrete.eq_of_hom (show X'.down ⟶ Y'.down from f))
      exact ULift.ext_iff.mpr hdown
    subst hXY
    have hf : f = 𝟙 X := thin X X f (𝟙 X)
    subst hf
    simp
  · intro b b' f
    ext pt
    obtain ⟨T, rfl⟩ : ∃ T, b' = LocallyDiscrete.mk (op T) := ⟨b'.as.unop, rfl⟩
    haveI : CategoryTheory.IsDiscrete
        ((schemeStack U.A.U).toSchPseudofunctor.obj (.mk (op T))) := by
      rw [schemeStack_toSchPseudofunctor]
      infer_instance
    apply Limits.CategoricalPullback.hom_ext <;> exact Subsingleton.elim _ _


end HodgeAtoms.Stack
