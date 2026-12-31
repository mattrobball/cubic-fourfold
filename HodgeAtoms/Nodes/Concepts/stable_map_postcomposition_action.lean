module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.markedMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofGroupAut.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.prestableMapPostcompAct_one
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.stableMapCoherentAction

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

section TopLevelPackage

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-- Bundled general postcomposition action of a group `G` acting on a scheme `Y` over `S` by
`S`-automorphisms, on prestable maps, marked-map groupoids, and stable-map fiber groupoids,
together with base-change compatibility, forgetful invariance, and evaluation equivariance. -/
structure GroupStableMapPostcompositionAction {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {G : Type r} [Group G] (σ : G →* Aut Y)
    (hσ : ∀ g : G, (σ g).asIso.hom ≫ sY = sY) (n : ℕ) where
  /-- Action by functors on all `n`-marked prestable maps to `Y ×_S U` over `U`. -/
  prestableAct : ∀ (U : Over S),
    G → (PrestableMap (pullback.snd sY U.hom) n ⥤ PrestableMap (pullback.snd sY U.hom) n)
  /-- Each prestable-map endofunctor is postcomposition with the base-changed target automorphism. -/
  prestableAct_eq : ∀ (U : Over S) (g : G),
    prestableAct U g =
      PrestableMap.postcompFunctor (n := n)
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)
  /-- Source curve and markings are unchanged by postcomposition. -/
  prestableAct_curve : ∀ (U : Over S) (g : G) (F : PrestableMap (pullback.snd sY U.hom) n),
    ((prestableAct U g).obj F).curve = F.curve
  /-- The target map is followed by the base-changed target automorphism. -/
  prestableAct_map : ∀ (U : Over S) (g : G) (F : PrestableMap (pullback.snd sY U.hom) n),
    HEq ((prestableAct U g).obj F).map
      (F.map ≫ ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom)
  /-- Unit law on prestable maps. -/
  prestableAct_one : ∀ (U : Over S), prestableAct U 1 = 𝟭 _
  /-- Multiplication law on prestable maps. -/
  prestableAct_mul : ∀ (U : Over S) (g₁ g₂ : G),
    prestableAct U (g₁ * g₂) = prestableAct U g₂ ⋙ prestableAct U g₁
  /-- Pullback compatibility on prestable maps along any `a : U' ⟶ U` over `S`. -/
  prestableAct_pullback : ∀ {U' U : Over S} (a : U' ⟶ U) (g : G),
    let p_a := pullback.map (pullback.snd sY U.hom) a.left sY U'.hom
      (pullback.fst sY U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)
    prestableAct U g ⋙ PrestableMap.pullbackFunctor a.left ⋙
        PrestableMap.postcompFunctor p_a (by simp [p_a]) =
      PrestableMap.pullbackFunctor a.left ⋙
        PrestableMap.postcompFunctor p_a (by simp [p_a]) ⋙
        prestableAct U' g
  /-- Postcomposition preserves stability on every fiber. -/
  preserves_stability : ∀ (U : Over S) (g : G) (F : PrestableMap (pullback.snd sY U.hom) n),
    PrestableMap.IsStableMap ((prestableAct U g).obj F) ↔ PrestableMap.IsStableMap F
  /-- Coherent functorial action on the marked-map fiber groupoids with base-change coherence. -/
  markedMapAction :
    CoherentGroupPresheafAction ((Functor.const (Over S)ᵒᵖ).obj (GrpCat.of G))
      (markedMapSlicePseudofunctor sY n)
  /-- The marked-map action is the coherent postcomposition action. -/
  markedMapAction_eq :
    markedMapAction = markedMapCoherentAction (TargetPresheafAction.ofGroupAut sY σ hσ) n
  /-- Coherent functorial restriction to the stable-map fiber groupoids (objects, isomorphisms,
  and base-change coherence). -/
  stableMapAction :
    CoherentGroupPresheafAction ((Functor.const (Over S)ᵒᵖ).obj (GrpCat.of G))
      (stableMapSlicePseudofunctor sY n)
  /-- The stable-map action is the coherent postcomposition action restricted to stable maps. -/
  stableMapAction_eq :
    stableMapAction = stableMapCoherentAction (TargetPresheafAction.ofGroupAut sY σ hσ) n
  /-- The forgetful morphism to the prestable-curve stack is strictly invariant under the canonical
  postcomposition functor, which is the action selected by `stableMapAction_eq`. -/
  forgetful_invariant : ∀ (U : Over S) (g : G),
    letI := stableMapObjectProperty_isClosed sY n
    let actU : (stableMapSlicePseudofunctor sY n).obj ⟨op U⟩ ⥤
        (stableMapSlicePseudofunctor sY n).obj ⟨op U⟩ :=
      ObjectProperty.lift _
        (ObjectProperty.ι _ ⋙ markedMapPostcompAct (TargetPresheafAction.ofGroupAut sY σ hσ) n U g)
        (fun X => (isStableMap_postcomp_iff X.obj.of.obj
          ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
          ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)).2 X.property)
    (ULiftHom.down ⋙ actU ⋙ ULiftHom.up) ⋙ ((forgetfulMorphism sY n).app ⟨op U⟩).toFunctor =
      ((forgetfulMorphism sY n).app ⟨op U⟩).toFunctor
  /-- Evaluation at each marking `i` into `Y` is equivariant for the target action `σ`. -/
  eval_equivariant : ∀ (U : Over S) (g : G) (F : PrestableMap (pullback.snd sY U.hom) n)
      (i : Fin n),
    ((prestableAct U g).obj F).curve.marking i ≫
      ((prestableAct U g).obj F).map ≫ pullback.fst sY U.hom =
      (F.curve.marking i ≫ F.map ≫ pullback.fst sY U.hom) ≫ (σ g).asIso.hom

/-- Construct the general `GroupStableMapPostcompositionAction` for a group acting on `Y` over `S`
by automorphisms. -/
def groupStableMapPostcompositionAction {S Y : Scheme.{u}} (sY : Y ⟶ S)
    {G : Type r} [Group G] (σ : G →* Aut Y)
    (hσ : ∀ g : G, (σ g).asIso.hom ≫ sY = sY) (n : ℕ) :
    GroupStableMapPostcompositionAction sY σ hσ n where
  prestableAct U g :=
    PrestableMap.postcompFunctor (n := n)
      ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
      ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)
  prestableAct_eq _ _ := rfl
  prestableAct_curve _ _ _ := rfl
  prestableAct_map _ _ _ := HEq.rfl
  prestableAct_one U := prestableMapPostcompAct_one (TargetPresheafAction.ofGroupAut sY σ hσ) n U
  prestableAct_mul U g₁ g₂ :=
    prestableMapPostcompAct_mul (TargetPresheafAction.ofGroupAut sY σ hσ) n U g₁ g₂
  prestableAct_pullback a g :=
    prestableMapPostcompAct_pullback (TargetPresheafAction.ofGroupAut sY σ hσ) n a g
  preserves_stability U g F :=
    isStableMap_postcomp_iff F
      ((TargetPresheafAction.ofGroupAut sY σ hσ).act U g).hom
      ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U g)
  markedMapAction := markedMapCoherentAction (TargetPresheafAction.ofGroupAut sY σ hσ) n
  markedMapAction_eq := rfl
  stableMapAction := stableMapCoherentAction (TargetPresheafAction.ofGroupAut sY σ hσ) n
  stableMapAction_eq := rfl
  forgetful_invariant U g := by
    let _ := stableMapObjectProperty_isClosed sY n
    exact forgetfulMorphismOn_postcomp_invariant (TargetPresheafAction.ofGroupAut sY σ hσ) n
      (stableMapObjectProperty sY n)
      (fun U' g' X hX => (isStableMap_postcomp_iff X.of.obj
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act U' g').hom
        ((TargetPresheafAction.ofGroupAut sY σ hσ).act_snd U' g')).2 hX) U g
  eval_equivariant U g F i := groupAut_postcomp_eval_target sY σ hσ n U g F i




/-- The complete postcomposition action interface combining the general group action on prestable
maps and stable-map fiber groupoids with the descended split-torus action on `M_{0,n}(Y, β)`. -/
structure StableMapPostcompositionActionData where
  /-- General postcomposition action of any group acting on `Y` over `S` by `S`-automorphisms. -/
  general : ∀ {S Y : Scheme.{u}} (sY : Y ⟶ S) {G : Type r} [Group G]
    (σ : G →* Aut Y) (hσ : ∀ g : G, (σ g).asIso.hom ≫ sY = sY) (n : ℕ),
    GroupStableMapPostcompositionAction sY σ hσ n
  /-- Split-torus postcomposition action descended to `M_{0,n}(Y, β)` preserving degree `β`. -/
  torus : ∀ (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
    TorusStableMapPostcompositionAction Y T hT n β

/-- Postcomposition action on prestable maps, on the stable-map fiber groupoids (compatible with
base change, leaving the forgetful map invariant, and equivariant for every marking evaluation),
and its descended split-torus specialization on the genus-zero fixed-degree stable-map stack
`M_{0,n}(Y, β)` preserving degree `β`. -/
@[blueprint "stable_map_postcomposition_action"]
def stableMapPostcompositionAction : StableMapPostcompositionActionData.{u, r} where
  general := fun {_ _} sY {_} _ σ hσ n => groupStableMapPostcompositionAction sY σ hσ n
  torus := fun Y T hT _ n β => torusStableMapPostcompositionAction Y T hT n β

end TopLevelPackage

end HodgeAtoms
