module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentedTwoFibreProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactPointRepresentative
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.ClosureImageValuativePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.scheme_stack_points_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.scheme_stack_two_cells
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.small_field_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_homeomorph_of_factors
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianPointsAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.ValuativeExistenceUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.ChowSectionIsomExtension
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- For a map `a` into a two-fibre product of stacks whose common target has discrete fibres
(an algebraic space stack), an isomorphism between the objects `a(k₁)`, `a(k₂)` in the fibre
over `L` is the same as an isomorphism between the first components `A(k₁)`, `A(k₂)` together
with equality of the second components `B(k₁) = B(k₂)`, where `A` and `B` are the components of
`a` under the two projections: the compatibility in the common target is automatic because its
fibres are discrete. -/
private theorem twoFibreProductStack_obj_iso_iff_of_modifications
    {W U : Scheme.{u}} {Xst Mst : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom Xst Mst)
    (tL : StackInGroupoids.Hom (schemeStack U) Mst)
    (a : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack pL tL))
    (Am : StackInGroupoids.Hom (schemeStack W) Xst)
    (Bm : StackInGroupoids.Hom (schemeStack W) (schemeStack U))
    (haF : Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp a (TauCeti.Stack.twoFiberProduct.fst pL tL)) Am)
    (haS : Pseudofunctor.StrongTrans.Modification
      (Pseudofunctor.StrongTrans.vcomp a (TauCeti.Stack.twoFiberProduct.snd pL tL)) Bm)
    (hM : ∀ (L : Scheme.{u}) (y₁ y₂ : Mst.toSchPseudofunctor.obj (.mk (op L)))
      (φ ψ : y₁ ⟶ y₂), φ = ψ)
    (L : Scheme.{u})
    (k₁ k₂ : (schemeStack W).toSchPseudofunctor.obj (.mk (op L))) :
    Nonempty ((a.app (.mk (op L))).toFunctor.obj k₁ ≅
        (a.app (.mk (op L))).toFunctor.obj k₂) ↔
      Nonempty ((Am.app (.mk (op L))).toFunctor.obj k₁ ≅
          (Am.app (.mk (op L))).toFunctor.obj k₂) ∧
        (Bm.app (.mk (op L))).toFunctor.obj k₁ =
          (Bm.app (.mk (op L))).toFunctor.obj k₂ := by
  have hobj : ∀ {Z T' : Scheme.{u}}
      {M N : (schemeStack Z).toSchPseudofunctor.obj ⟨Opposite.op T'⟩},
      (M ⟶ N) → M = N := by
    intro Z T' M N φ
    rcases M with ⟨⟨m⟩⟩
    rcases N with ⟨⟨n⟩⟩
    have h : m = n := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom φ
    subst h
    rfl
  let φi : ∀ k : (schemeStack W).toSchPseudofunctor.obj (.mk (op L)),
      ((Pseudofunctor.StrongTrans.vcomp a
        (TauCeti.Stack.twoFiberProduct.fst pL tL)).app (.mk (op L))).toFunctor.obj k ≅
        (Am.app (.mk (op L))).toFunctor.obj k :=
    fun k => asIso ((haF.app (.mk (op L))).toNatTrans.app k)
  let ψi : ∀ k : (schemeStack W).toSchPseudofunctor.obj (.mk (op L)),
      ((Pseudofunctor.StrongTrans.vcomp a
        (TauCeti.Stack.twoFiberProduct.snd pL tL)).app (.mk (op L))).toFunctor.obj k ≅
        (Bm.app (.mk (op L))).toFunctor.obj k :=
    fun k => asIso ((haS.app (.mk (op L))).toNatTrans.app k)
  constructor
  · rintro ⟨e⟩
    have efst : ((a.app (.mk (op L))).toFunctor.obj k₁).fst ≅
        ((a.app (.mk (op L))).toFunctor.obj k₂).fst := asIso e.hom.fst
    have esnd : ((a.app (.mk (op L))).toFunctor.obj k₁).snd ≅
        ((a.app (.mk (op L))).toFunctor.obj k₂).snd := asIso e.hom.snd
    refine ⟨⟨(φi k₁).symm ≪≫ efst ≪≫ φi k₂⟩, ?_⟩
    exact hobj ((ψi k₁).symm ≪≫ esnd ≪≫ ψi k₂).hom
  · rintro ⟨⟨α⟩, hB⟩
    refine ⟨Limits.CategoricalPullback.mkIso (φi k₁ ≪≫ α ≪≫ (φi k₂).symm)
      (ψi k₁ ≪≫ eqToIso hB ≪≫ (ψi k₂).symm) (hM L _ _ _ _)⟩

/-- Given the common atlas data of
`def.stack_layer.stacks_bridge.proper_map_to_space_common_atlas`, the point spaces of the
two fibre products in `def.stack_layer.stacks_bridge.proper_map_to_space_points` are
homeomorphic, by the homeomorphism carrying the atlas points of the restricted fibre
product to the corresponding atlas points of the all-schemes fibre product. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_atlas_homeomorph"]
theorem exists_homeomorph_of_common_atlas_to_space {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (hf : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
        x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS _
        (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM)) :
    let F := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
    let ξ := Stacks.AlgebraicGeometry.Stack.representingMap B S hS _ _ (yoneda.obj U) F
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver.{u} U)
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom
    let t : StackInGroupoids.Hom (schemeStack U.left.obj) (StackOver.ofAlgSpace M).X :=
      ofPresheafHom (yonedaEquiv.symm (yonedaEquiv ξ).val)
    let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
      ⟨toCatFiberedInGroupoids B S hS X,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS X hXalg hAX⟩
    let fb : Xb ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F
        (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM) :=
      Bicategory.InducedBicategory.mkHom f
    let Q := Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g fb
    let P := twoFibreProductStack p.left t
    ∀ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U)
      (atlasB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A)) ⟶ Xb)
      (WB : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (r : WB ⟶ U)
      (projA : WB ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A))
      (aB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB ⟶ Q.pt)
      (a : StackInGroupoids.Hom (schemeStack WB.left.obj) P),
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS aB →
      Function.Surjective (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB) →
      Nonempty (aB ≫ Q.fst ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r) →
      Nonempty (aB ≫ Q.snd ≅
        Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA ≫ atlasB) →
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (s₁ s₂ : T ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (X.atlasStr A)),
        Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₁ ≫ atlasB ≅
            Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₂ ≫ atlasB) ↔
          Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₁⟩⟩) ≅
            (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₂⟩⟩))) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp a
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t))
        ((HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA) :
            (schemeStack WB.left.obj).toSchPseudofunctor ⟶
              (schemeStack A.U).toSchPseudofunctor) ≫ A.map)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp a
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))
        (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r))) →
      @Continuous WB.left.obj (dmFiniteTypeProperStacks.points P) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology P)
        (fun s : WB.left.obj =>
          dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) →
      @IsOpenMap WB.left.obj (dmFiniteTypeProperStacks.points P) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology P)
        (fun s : WB.left.obj =>
          dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) →
      Function.Surjective (fun s : WB.left.obj =>
        dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s) →
      ∃ φ : @Homeomorph (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS Q.pt)
          (dmFiniteTypeProperStacks.points P)
          (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS Q.pt.val)
          (dmFiniteTypeProperStacks.pointsTopology P),
        ∀ y, φ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y) =
          dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a
            (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y) := by
  intro F ξ t Xb fb Q P A R π hAU hπU atlasB WB r projA aB a hsm hsurj hfst hsnd
    hatlas haFst haSnd hcont hopen hsurjP
  obtain ⟨haBfst⟩ := hfst
  obtain ⟨haBsnd⟩ := hsnd
  obtain ⟨haF⟩ := haFst
  obtain ⟨haS⟩ := haSnd
  have hQ : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct Q :=
    Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS g fb
  have hM : ∀ (L : Scheme.{u})
      (y₁ y₂ : (StackOver.ofAlgSpace M).X.toSchPseudofunctor.obj (.mk (op L)))
      (φ ψ : y₁ ⟶ y₂), φ = ψ := by
    intro L y₁ y₂ φ ψ
    exact Subsingleton.elim (α := y₁.down ⟶ y₂.down) φ ψ
  have ψWBex : ∃ e : @Homeomorph (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB)) ↥WB.left.obj
        (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB).val) inferInstance,
      ∀ p, e p = Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB p :=
    ⟨Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme B S hS WB,
      fun p => Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme_eq_schemePoint B S hS WB p⟩
  obtain ⟨ψWB, heψ⟩ := ψWBex
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB).val
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS Q.pt.val
  let fQ : ↥WB.left.obj → Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS Q.pt :=
    fun s => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB (ψWB.symm s)
  let gP : ↥WB.left.obj → dmFiniteTypeProperStacks.points P :=
    fun s => dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s
  have hfQcont : Continuous fQ :=
    (Stacks.AlgebraicGeometry.Stack.continuous_pointsMap B S hS _ _ aB.hom.hom).comp
      ψWB.symm.continuous
  have hfQopen : IsOpenMap fQ :=
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isOpenMap_pointsMap_of_isSmooth B S hS aB
      hsm).comp ψWB.symm.isOpenMap
  have hfQsurj : Function.Surjective fQ :=
    hsurj.comp ψWB.symm.surjective
  have hfibre : ∀ s₁ s₂ : ↥WB.left.obj, fQ s₁ = fQ s₂ ↔ gP s₁ = gP s₂ := by
    intro s₁ s₂
    have hspt : ∀ s : ↥WB.left.obj,
        Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB (ψWB.symm s) = s := by
      intro s
      rw [← heψ]
      exact ψWB.apply_symm_apply s
    let Am : (schemeStack WB.left.obj).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA) :
        (schemeStack WB.left.obj).toSchPseudofunctor ⟶
          (schemeStack A.U).toSchPseudofunctor) ≫ A.map
    let Bm : (schemeStack WB.left.obj).toSchPseudofunctor ⟶
        (schemeStack U.left.obj).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
    constructor
    · intro h
      obtain ⟨T, K, hKf, eK, l, t₁, t₂, ht₁, ht₂, ⟨his⟩⟩ :=
        (pointsMap_schemeStack_eq_iff B S hS aB (ψWB.symm s₁) (ψWB.symm s₂)).mp h
      letI := hKf
      have ht₁' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ l = s₁ := ht₁.trans (hspt s₁)
      have ht₂' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ l = s₂ := ht₂.trans (hspt s₂)
      obtain ⟨⟨his_fst⟩, ⟨his_snd⟩⟩ :=
        (nonempty_iso_iff_of_isTwoFibreProduct Q hQ
          (fun e e' => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hom₂_eq_of_algebraicSpaceStack
            _ e e')
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≫ aB)
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂ ≫ aB)).mp ⟨his⟩
      have hfstiso : Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁ ≫
            Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS r ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂ ≫
            Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS r :=
        Bicategory.whiskerLeftIso _ haBfst.symm ≪≫ (α_ _ _ _).symm ≪≫ his_fst ≪≫
          α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBfst
      have htU : t₁ ≫ r = t₂ ≫ r := by
        have h1 : Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (t₁ ≫ r) ≅
            Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (t₂ ≫ r)) := by
          rw [← Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp,
            ← Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp]
          exact ⟨hfstiso⟩
        exact (nonempty_schemeStackMap_iso_iff B S hS (t₁ ≫ r) (t₂ ≫ r)).mp h1
      have hprU : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r := by
        have h2 := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map htU
        rwa [Functor.map_comp, Functor.map_comp] at h2
      have hsndiso' : Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁ ≫ projA) ≫ atlasB ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂ ≫ projA) ≫ atlasB :=
        eqToIso (congrArg (· ≫ atlasB)
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp B S hS t₁ projA).symm) ≪≫
          α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBsnd.symm ≪≫ (α_ _ _ _).symm ≪≫
          his_snd ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBsnd ≪≫ (α_ _ _ _).symm ≪≫
          eqToIso (congrArg (· ≫ atlasB)
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp B S hS t₂ projA))
      have hAiso := (hatlas T (t₁ ≫ projA) (t₂ ≫ projA)).mp ⟨hsndiso'⟩
      have e1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁ ≫ projA) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA := Functor.map_comp _ _ _
      have e2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂ ≫ projA) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA := Functor.map_comp _ _ _
      rw [e1, e2] at hAiso
      have hBmEq : (Bm.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ WB.left.obj))
              from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁⟩⟩) =
          (Bm.app
            (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ WB.left.obj))
              from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂⟩⟩) :=
        congrArg
          (fun h : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ U.left.obj =>
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ U.left.obj))
              from ⟨⟨h⟩⟩)) hprU
      have hPiso : Nonempty ((a.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ WB.left.obj))
              from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁⟩⟩) ≅
          (a.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ WB.left.obj))
              from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂⟩⟩)) :=
        (twoFibreProductStack_obj_iso_iff_of_modifications p.left t a Am Bm
          haF haS hM _ _ _).mpr ⟨hAiso, hBmEq⟩
      show dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s₁ =
        dmFiniteTypeProperStacks.pointOfScheme P WB.left.obj a s₂
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
      exact (StackPoints.ofScheme_eq_iff a s₁ s₂).mpr
        ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, ⟨CommRingCat.of K, hKf.toIsField, ⟨eK⟩⟩, l,
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂,
          ht₁', ht₂', hPiso⟩
    · intro h
      have h' : StackPoints.ofScheme a s₁ = StackPoints.ofScheme a s₂ := by
        rw [← dmFiniteTypeProperStacks_pointOfScheme a s₁,
          ← dmFiniteTypeProperStacks_pointOfScheme a s₂]
        exact h
      obtain ⟨L, hL, l, τ₁, τ₂, hτ₁, hτ₂, ⟨hPiso⟩⟩ :=
        (StackPoints.ofScheme_eq_iff a s₁ s₂).mp h'
      obtain ⟨hAisoL, hpr2L⟩ :=
        (twoFibreProductStack_obj_iso_iff_of_modifications p.left t a Am Bm haF haS hM L
          (show ULift.{u + 1} (Discrete (L ⟶ WB.left.obj)) from ⟨⟨τ₁⟩⟩)
          (show ULift.{u + 1} (Discrete (L ⟶ WB.left.obj)) from ⟨⟨τ₂⟩⟩)).mp ⟨hPiso⟩
      have hpr : τ₁ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r =
          τ₂ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r :=
        congrArg (fun x : ULift.{u + 1} (Discrete (L ⟶ U.left.obj)) => (ULift.down x).as)
          hpr2L
      let Z : Scheme.{u} := Limits.pullback ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
      have hZ : B.Contains Z := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ WB.left.property WB.left.property
      let b₁ : Z ⟶ A.U := Limits.pullback.fst _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA
      let b₂ : Z ⟶ A.U := Limits.pullback.snd _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA
      let z : L ⟶ Z := Limits.pullback.lift τ₁ τ₂ hpr
      have hz1 : z ≫ b₁ = τ₁ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA := by
        show z ≫ (Limits.pullback.fst _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA) = _
        rw [← Category.assoc, Limits.pullback.lift_fst]
      have hz2 : z ≫ b₂ = τ₂ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA := by
        show z ≫ (Limits.pullback.snd _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA) = _
        rw [← Category.assoc, Limits.pullback.lift_snd]
      obtain ⟨K, hKf, hKspec, z', hz'hit, ⟨hAisoK⟩⟩ :=
        exists_small_field_iso B A R π hπU hZ b₁ b₂ hL z l (by
          rw [hz1, hz2]
          exact hAisoL)
      letI := hKf
      have hc1 : Limits.pullback.fst ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r =
        Limits.pullback.snd ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r :=
        Limits.pullback.condition
      have hrw : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom = WB.hom.hom :=
        congrArg (fun f => f.hom) (Over.w r)
      let T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hKspec
        (z' ≫ Limits.pullback.fst ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r) ≫
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom)
      let t₁' : T' ⟶ WB := Over.homMk (ObjectProperty.homMk (z' ≫ Limits.pullback.fst _ _))
        (ObjectProperty.hom_ext _ (by
          calc (z' ≫ Limits.pullback.fst _ _) ≫ WB.hom.hom
              = (z' ≫ Limits.pullback.fst _ _) ≫
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom) := by rw [hrw]
            _ = z' ≫ Limits.pullback.fst _ _ ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom :=
                Category.assoc _ _ _))
      let t₂' : T' ⟶ WB := Over.homMk (ObjectProperty.homMk (z' ≫ Limits.pullback.snd _ _))
        (ObjectProperty.hom_ext _ (by
          calc (z' ≫ Limits.pullback.snd _ _) ≫ WB.hom.hom
              = (z' ≫ Limits.pullback.snd _ _) ≫
                  ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom) := by rw [hrw]
            _ = z' ≫ Limits.pullback.snd _ _ ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom :=
                Category.assoc _ _ _
            _ = z' ≫ Limits.pullback.fst _ _ ≫
                  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r ≫ U.hom.hom :=
                congrArg (fun h => z' ≫ h ≫ U.hom.hom) hc1.symm))
      have ht₁'' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁' (IsLocalRing.closedPoint K) = s₁ := by
        show (z' ≫ (Limits.pullback.fst _ _ : Z ⟶ WB.left.obj))
            (IsLocalRing.closedPoint K) = s₁
        calc (z' ≫ (Limits.pullback.fst _ _ : Z ⟶ WB.left.obj))
              (IsLocalRing.closedPoint K)
            = (Limits.pullback.fst _ _ : Z ⟶ WB.left.obj)
                (z' (IsLocalRing.closedPoint K)) :=
              AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _
          _ = (Limits.pullback.fst _ _ : Z ⟶ WB.left.obj) (z l) := by rw [hz'hit]
          _ = τ₁ l := by
              rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, Limits.pullback.lift_fst]
          _ = s₁ := hτ₁
      have ht₂'' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂' (IsLocalRing.closedPoint K) = s₂ := by
        show (z' ≫ (Limits.pullback.snd _ _ : Z ⟶ WB.left.obj))
            (IsLocalRing.closedPoint K) = s₂
        calc (z' ≫ (Limits.pullback.snd _ _ : Z ⟶ WB.left.obj))
              (IsLocalRing.closedPoint K)
            = (Limits.pullback.snd _ _ : Z ⟶ WB.left.obj)
                (z' (IsLocalRing.closedPoint K)) :=
              AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _
          _ = (Limits.pullback.snd _ _ : Z ⟶ WB.left.obj) (z l) := by rw [hz'hit]
          _ = τ₂ l := by
              rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, Limits.pullback.lift_snd]
          _ = s₂ := hτ₂
      have htU' : t₁' ≫ r = t₂' ≫ r := by
        apply Over.OverMorphism.ext
        apply CategoryTheory.ObjectProperty.hom_ext
        show (z' ≫ Limits.pullback.fst _ _) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r =
          (z' ≫ Limits.pullback.snd _ _) ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r
        simp only [Category.assoc, hc1]
      have hiso' : Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁' ≫ aB ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂' ≫ aB) := by
        apply (nonempty_iso_iff_of_isTwoFibreProduct Q hQ
          (fun e e' => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.hom₂_eq_of_algebraicSpaceStack
            _ e e') _ _).mpr
        constructor
        · refine ⟨?_⟩
          calc (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ aB) ≫ Q.fst
              ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ (aB ≫ Q.fst) :=
                α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS r :=
                Bicategory.whiskerLeftIso _ haBfst
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁' ≫ r) :=
                Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp B S hS t₁' r
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂' ≫ r) := by rw [htU']
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS r :=
                (Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp B S hS t₂' r).symm
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ (aB ≫ Q.fst) :=
                Bicategory.whiskerLeftIso _ haBfst.symm
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ aB) ≫ Q.fst :=
                (α_ _ _ _).symm
        · have eA1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁' ≫ projA) = z' ≫ b₁ := by
            show (z' ≫ Limits.pullback.fst _ _) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA =
              z' ≫ (Limits.pullback.fst _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA)
            exact Category.assoc _ _ _
          have eA2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂' ≫ projA) = z' ≫ b₂ := by
            show (z' ≫ Limits.pullback.snd _ _) ≫
                (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA =
              z' ≫ (Limits.pullback.snd _ _ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA)
            exact Category.assoc _ _ _
          have hAiso' : Nonempty ((A.map.app
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U))
                  from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁' ≫ projA)⟩⟩) ≅
              (A.map.app (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U))
                  from ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂' ≫ projA)⟩⟩)) := by
            rw [eA1, eA2]
            exact ⟨hAisoK⟩
          refine ⟨?_⟩
          calc (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ aB) ≫ Q.snd
              ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ (aB ≫ Q.snd) :=
                α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA ≫ atlasB) :=
                Bicategory.whiskerLeftIso _ haBsnd
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA) ≫ atlasB :=
                (α_ _ _ _).symm
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁' ≫ projA) ≫ atlasB := by
                rw [Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp]
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂' ≫ projA) ≫ atlasB :=
                ((hatlas T' (t₁' ≫ projA) (t₂' ≫ projA)).mpr hAiso').some
            _ = (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA) ≫ atlasB := by
                rw [Stacks.AlgebraicGeometry.Stack.schemeStackMap_comp]
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA ≫ atlasB) :=
                α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ (aB ≫ Q.snd) :=
                Bicategory.whiskerLeftIso _ haBsnd.symm
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ aB) ≫ Q.snd :=
                (α_ _ _ _).symm
      exact (pointsMap_schemeStack_eq_iff B S hS aB (ψWB.symm s₁) (ψWB.symm s₂)).mpr
        ⟨T', K, hKf, Iso.refl _, IsLocalRing.closedPoint K, t₁', t₂',
          ht₁''.trans (hspt s₁).symm, ht₂''.trans (hspt s₂).symm, hiso'⟩
  letI := dmFiniteTypeProperStacks.pointsTopology P
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_factors hfQcont hfQopen hfQsurj
    hcont hopen hsurjP hfibre
  refine ⟨φ, ?_⟩
  intro y
  have h1 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y =
      fQ (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y) := by
    show Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB y =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB
        (ψWB.symm (Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB y))
    rw [← heψ y]
    exact congrArg _ (ψWB.symm_apply_apply y).symm
  rw [h1]
  exact hφ _

end HodgeAtoms.Stack.StacksBridge
