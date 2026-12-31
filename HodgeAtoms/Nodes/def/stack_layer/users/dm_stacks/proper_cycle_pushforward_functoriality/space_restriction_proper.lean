module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStackMapProperties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.EquivalencePrecomposition
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteTypePointsMorphism
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app

/-!
# The restriction of a proper morphism of algebraic spaces over a field is proper

One-morphism step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
let `M, M'` be algebraic spaces over `Spec K` (over objects in `AlgSpace` over `Spec K`), with
étale presentations in a big fppf site `B` containing `Spec K`, and `g : M ⟶ M'` over `Spec K`
an algebraic-space morphism whose associated stack morphism is proper as a morphism of
Deligne-Mumford stacks. Then the restriction of `g` to the big fppf site of `Spec K` is proper
in the sense of algebraic spaces on a site. The proof takes the restricted morphism to be
`toSpaceRestrictionFunctor` (for the source space) followed by the associated map of the
restriction of `g`, checks its object clause directly, applies
`isProper_restrictionMap_to_space` (with the smooth atlas built from `πM` and its
self-pullback relation scheme, which lies in `B` by `contains_of_mono`), cancels the
equivalence `toSpaceRestrictionFunctor` bicategorically, and converts by
`isProper_algebraicSpaceStackMap_iff`. Applied to the induced coarse
morphisms `fM, gM, fM ≫ gM` (proper by `coarseSquare_isProper` from properness of `p, q` and of
the coarse maps) in `space_coarse_core_data`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The restriction of a proper morphism of algebraic spaces over `Spec K` whose presentations
lie in `B` is proper on the big fppf site: see the file docstring. -/
@[blueprint "space_restriction_proper"]
theorem spaceRestrictionProper {K : Type u} [Field K] (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hk : B.Contains (Spec (CommRingCat.of K)))
    {M M' : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (πM' : EtalePresentation M'.left.obj) (hπM' : B.Contains πM'.U)
    (g : M ⟶ M')
    (hg : IsProperMorphismDMStacks hM hM' (StackOver.ofAlgSpaceMap g)) :
    Stacks.AlgebraicGeometry.Space.IsProper B (Spec (CommRingCat.of K)) hk
      (StacksBridge.spaceRestrictionMap g.left.hom
        (congrArg (fun φ => φ.hom) g.w)) := by
  classical
  set γ : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M.left.obj M.hom.hom).toFunctor ⟶
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M'.left.obj M'.hom.hom).toFunctor :=
    StacksBridge.spaceRestrictionMap g.left.hom (congrArg (fun φ => φ.hom) g.w) with hγdef
  have hrep := etalePresentation_representable πM
  let A : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
    { U := πM.U
      map := Pseudofunctor.ofPresheafMap.{u + 1} πM.a
      isSmooth := repEtale_to_repSmooth _ hrep.1
      isSurjective := hrep.2 }
  let hr := πM.isEtaleAtlas.relativelyRepresentable
  let W : Scheme.{u} := hr.pullback πM.a
  let pU : W ⟶ πM.U := hr.fst' πM.a
  let pS : W ⟶ πM.U := hr.snd πM.a
  have hpb : IsPullback (yoneda.map pU) (yoneda.map pS) πM.a πM.a := hr.isPullback' πM.a
  have hhom : homOfStrongTrans A.map = πM.a := by
    ext b x
    show (homOfStrongTrans (Pseudofunctor.ofPresheafMap.{u + 1} πM.a)).app b x =
      πM.a.app b x
    rw [homOfStrongTrans_app]
    rfl
  obtain ⟨R, hRspace, -⟩ := exists_spaceRep_toBase_eq
    (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj πM.U) (Y := M.left)
    (m := A.map) (t := A.map)
    (P := yoneda.obj W) (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj W).property
    (p₁ := yoneda.map pU) (p₂ := yoneda.map pS) (by rw [hhom]; exact hpb)
  have hWcontains : B.Contains W := by
    let m : W ⟶ Limits.pullback (Limits.terminal.from πM.U) (Limits.terminal.from πM.U) :=
      Limits.pullback.lift pU pS (Subsingleton.elim _ _)
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ pU = k' ≫ pU := by
        simpa [m] using congrArg (· ≫ Limits.pullback.fst _ _) hk
      have e₂ : k ≫ pS = k' ≫ pS := by
        simpa [m] using congrArg (· ≫ Limits.pullback.snd _ _) hk
      exact CategoryTheory.Limits.Types.ext_of_isPullback (hpb.map ((evaluation _ _).obj (op Z))) (x₁ := k)
        (y₁ := k') e₁ e₂⟩
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B m (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hπM hπM)
  have hAX : ∃ (A' : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
      (R' : SpaceRep A'.map A'.map) (π : EtalePresentation R'.space),
      B.Contains A'.U ∧ B.Contains π.U :=
    ⟨A, R, ⟨W, eqToHom hRspace.symm, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, hπM, hWcontains⟩
  have hXalg : IsAlgebraicStack (StackOver.ofAlgSpace M).X :=
    algebraicSpace_isArtinStack M.left
  have hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (CommRingCat.of K)) hk
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M.left.obj M.hom.hom).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B (Spec (CommRingCat.of K)) hk M.left.obj M.left.property
      M.hom.hom πM hπM
  have hF' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (CommRingCat.of K)) hk
      (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M'.left.obj M'.hom.hom).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B (Spec (CommRingCat.of K)) hk M'.left.obj M'.left.property
      M'.hom.hom πM' hπM'
  have hEproj := (StacksBridge.toSpaceRestrictionFunctor_isEquivalence B hk M).2.1
  let fE : StacksBridge.toCatFiberedInGroupoids B (Spec (CommRingCat.of K)) hk (StackOver.ofAlgSpace M) ⟶
      Stacks.AlgebraicGeometry.Stack.fibredCategory B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M.left.obj M.hom.hom).toFunctor :=
    Bicategory.InducedBicategory.mkHom
      { toFunctor := StacksBridge.toCatFiberedInGroupoidsToObj B (Spec (CommRingCat.of K)) hk
            (StackOver.ofAlgSpace M) ⋙
          StacksBridge.toSpaceRestrictionFunctor B hk M
        w := by
          rw [Functor.assoc, hEproj,
            StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj] }
  let f : StacksBridge.toCatFiberedInGroupoids B (Spec (CommRingCat.of K)) hk (StackOver.ofAlgSpace M) ⟶
      Stacks.AlgebraicGeometry.Stack.fibredCategory B (Spec (CommRingCat.of K)) hk
        (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M'.left.obj M'.hom.hom).toFunctor :=
    fE ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap B (Spec (CommRingCat.of K)) hk γ).val
  have hγapp : ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hk)ᵒᵖ)
      (y : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M.left.obj
        M.hom.hom).toFunctor.obj X),
      (γ.app X y).1 = g.left.hom.app _ y.1 := by
    intro X y
    rw [hγdef]
    exact StacksBridge.spaceRestrictionMap_app _ _ X y
  have hf : ∀ a : StacksBridge.ToBigFppfObj B (Spec (CommRingCat.of K)) hk (StackOver.ofAlgSpace M),
      ∃ x : (StacksBridge.spaceRestriction B (Spec (CommRingCat.of K)) hk M'.left.obj M'.hom.hom).toFunctor.obj
          (op a.base),
        x.1 = pt M'.left.obj
          (((StackOver.ofAlgSpaceMap g).left.app (.mk (op a.base.left.obj))).toFunctor.obj
            a.fiber) ∧
        f.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj B (Spec (CommRingCat.of K)) hk a) =
          ⟨a.base, Discrete.mk x⟩ := by
    intro a
    have hmem : M'.hom.hom.app (op a.base.left.obj)
        (g.left.hom.app (op a.base.left.obj) (pt M.left.obj a.fiber)) =
        B.inclusion.map a.base.hom := by
      have hcomp := congrArg
        (fun φ => φ.app (op a.base.left.obj) (pt M.left.obj a.fiber))
        (congrArg (fun φ => φ.hom) g.w)
      exact hcomp.trans a.str_eq
    refine ⟨⟨g.left.hom.app (op a.base.left.obj) (pt M.left.obj a.fiber),
      (StacksBridge.mem_spaceRestriction_iff B _ hk M'.left.obj M'.hom.hom (op a.base) _).2
        hmem⟩, ?_, ?_⟩
    · rw [StackOver.ofAlgSpaceMap_left]
      exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        g.left.hom a.fiber).symm
    · obtain ⟨y, hy1, hy2⟩ :=
        (StacksBridge.toSpaceRestrictionFunctor_isEquivalence B hk M).2.2 a
      have hfE : fE.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hk a) =
          ⟨a.base, Discrete.mk y⟩ := by
        change (StacksBridge.toCatFiberedInGroupoidsToObj B _ hk
            (StackOver.ofAlgSpace M) ⋙
          StacksBridge.toSpaceRestrictionFunctor B hk M).obj
            (StacksBridge.toCatFiberedInGroupoidsObj B _ hk a) = _
        rw [Functor.comp_obj, StacksBridge.toCatFiberedInGroupoidsToObj_obj]
        exact hy2
      change (Stacks.AlgebraicGeometry.Stack.associatedMap B _ hk γ).val.hom.obj
          (fE.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hk a)) = _
      rw [hfE, Stacks.AlgebraicGeometry.Stack.associatedMap_obj B _ hk γ ⟨a.base, Discrete.mk y⟩]
      change (⟨a.base, Discrete.mk (γ.app (op a.base) y)⟩ :
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B _ hk
          (StacksBridge.spaceRestriction B _ hk M'.left.obj M'.hom.hom).toFunctor).val.obj) = _
      exact congrArg (fun x => (⟨a.base, Discrete.mk x⟩ :
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B _ hk
          (StacksBridge.spaceRestriction B _ hk M'.left.obj M'.hom.hom).toFunctor).val.obj))
        (Subtype.ext (by rw [hγapp, hy1]; rfl))
  have hcomp := StacksBridge.isProper_restrictionMap_to_space.{u, u} B hk
    (StackOver.ofAlgSpace M) hM hXalg hAX M' hM' πM' hπM'
    (StackOver.ofAlgSpaceMap g) hg f hf
  have hpropγ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsProper.{u, u} B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B (Spec (CommRingCat.of K)) hk hF hF' γ) := by
    let 𝒳M : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hk :=
      ⟨StacksBridge.toCatFiberedInGroupoids B _ hk (StackOver.ofAlgSpace M),
        StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B _ hk _ hXalg hAX⟩
    let k_eq : 𝒳M ⟶ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, u} B _ hk
        (StacksBridge.spaceRestriction B _ hk M.left.obj M.hom.hom).toFunctor hF :=
      Bicategory.InducedBicategory.mkHom fE
    have hk_eq : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k_eq.hom).IsEquivalence := by
      haveI : (StacksBridge.toSpaceRestrictionFunctor B hk M).IsEquivalence :=
        (StacksBridge.toSpaceRestrictionFunctor_isEquivalence B hk M).1
      exact inferInstance
    obtain ⟨e, he, ⟨hiso⟩⟩ :=
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_quasiInverse_of_isEquivalence
        B _ hk k_eq hk_eq
    have hcomp' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsProper.{u, u} B _ hk
        (k_eq ≫ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ) :=
      hcomp
    have h1 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsProper.{u, u} B _ hk
        (e ≫ (k_eq ≫ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ)) :=
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isProper_comp_of_isEquivalence
        B _ hk e _ he hcomp'
    have hiso2 : e ≫ (k_eq ≫ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ) ≅
        Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ :=
      (Bicategory.associator e k_eq _).symm ≪≫ Bicategory.whiskerRightIso hiso _ ≪≫
        Bicategory.leftUnitor _
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSeparated_of_equivalence B _ hk
        (k_eq ≫ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ)
        (Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap B _ hk hF hF' γ) e.hom.hom
        (by
          have hγeq : CategoryTheory.BasedFunctor.comp e.hom.hom
              (k_eq ≫ Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap.{u, u} B _ hk hF hF' γ).hom.hom ≅
              (Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap.{u, u} B _ hk hF hF' γ).hom.hom := by
            show (e ≫ (k_eq ≫
                Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap.{u, u} B _ hk hF hF' γ)).hom.hom ≅
              (Stacks.AlgebraicGeometry.Stack.algebraicSpaceStackMap.{u, u} B _ hk hF hF' γ).hom.hom
            exact Stacks.AlgebraicGeometry.Stack.algStackHomHomIso B _ hk hiso2
          exact hγeq) he hcomp'.1
    · exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFiniteType_of_twoIso B _ hk
        (Stacks.CategoryTheory.Bicategory.InducedBicategory.isoHom hiso2) h1.2.1.1
    · exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_of_comp_of_isSurjective B _ hk
        k_eq _ _ (Iso.refl _)
        (Stacks.AlgebraicGeometry.Stack.surjective_pointsMap_of_isEquivalence B _ hk k_eq hk_eq)
        hcomp'.2.1.2
    · exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_of_iso B _ hk
        hiso2 h1.2.2
  exact (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isProper_algebraicSpaceStackMap_iff
    B (Spec (CommRingCat.of K)) hk hF hF' γ).mp hpropγ

end HodgeAtoms.Stack
