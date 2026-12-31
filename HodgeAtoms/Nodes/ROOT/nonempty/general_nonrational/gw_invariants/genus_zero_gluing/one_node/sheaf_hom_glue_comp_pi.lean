module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_section

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- The glued section of `X` over `W` maps to the given section of `F`
under the map from `X` to the target, at every section of `F`. -/
theorem sheafHomGlue_comp_pi_apply {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T) (πX : X ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (hθ : ∀ i, θ i ≫ πX = pullback.snd πF (yoneda.map (f i)) ≫ yoneda.map (f i))
    (sec : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback πF (yoneda.map (f i))).obj
        (op (pullback (πF.app (op W) x) (f i))))
    (hsecsnd : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback.snd πF (yoneda.map (f i))).app
          (op (pullback (πF.app (op W) x) (f i))) (sec W x i) =
        pullback.snd (πF.app (op W) x) (f i))
    (hmem : ∀ (W : Scheme.{u}) (x : F.obj (op W)),
      Sieve.ofArrows (fun i => pullback (πF.app (op W) x) (f i))
        (fun i => pullback.fst (πF.app (op W) x) (f i)) ∈ Scheme.fppfTopology W)
    (θ₀ : ∀ (W : Scheme.{u}), F.obj (op W) → X.obj (op W))
    (hθ₀ : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      X.map (pullback.fst (πF.app (op W) x) (f i)).op (θ₀ W x) =
        (θ i).app _ (sec W x i)) :
    ∀ (W : Scheme.{u}) (x : F.obj (op W)),
      πX.app (op W) (θ₀ W x) = πF.app (op W) x := by
  intro W x
  have hY := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (yoneda.obj T)).isSheafFor _ (hmem W x)
  have hcompatY : Presieve.Arrows.PullbackCompatible (yoneda.obj T)
      (fun i => pullback.fst (πF.app (op W) x) (f i))
      (fun i => (yoneda.obj T).map (pullback.fst (πF.app (op W) x) (f i)).op
        (πF.app (op W) x)) :=
    sheafHomGlue_yoneda_pullbackCompatible _ _
  have hY' := (Presieve.isSheafFor_arrows_iff_pullbacks (yoneda.obj T)
    (fun i => pullback.fst (πF.app (op W) x) (f i))).1 hY
    (fun i => (yoneda.obj T).map (pullback.fst (πF.app (op W) x) (f i)).op
      (πF.app (op W) x)) hcompatY
  refine hY'.unique ?_ (fun i => rfl)
  intro i
  calc (yoneda.obj T).map (pullback.fst (πF.app (op W) x) (f i)).op (πX.app (op W) (θ₀ W x))
    = πX.app _ (X.map (pullback.fst (πF.app (op W) x) (f i)).op (θ₀ W x)) :=
        (NatTrans.naturality_apply πX _ _).symm
    _ = πX.app _ ((θ i).app _ (sec W x i)) := by rw [hθ₀ W x i]
    _ = (yoneda.map (f i)).app _ ((pullback.snd πF (yoneda.map (f i))).app _ (sec W x i)) := by
        have hh := congrFun (congrArg (fun φ : pullback πF (yoneda.map (f i)) ⟶ yoneda.obj T =>
          ⇑(ConcreteCategory.hom (φ.app (op (pullback (πF.app (op W) x) (f i)))))) (hθ i)) (sec W x i)
        simpa only [NatTrans.comp_app, CategoryTheory.hom_comp, comp_apply] using hh
    _ = pullback.snd (πF.app (op W) x) (f i) ≫ f i := by rw [hsecsnd]<;> rfl
    _ = pullback.fst (πF.app (op W) x) (f i) ≫ πF.app (op W) x := pullback.condition.symm
    _ = (yoneda.obj T).map (pullback.fst (πF.app (op W) x) (f i)).op (πF.app (op W) x) := rfl

end HodgeAtoms
