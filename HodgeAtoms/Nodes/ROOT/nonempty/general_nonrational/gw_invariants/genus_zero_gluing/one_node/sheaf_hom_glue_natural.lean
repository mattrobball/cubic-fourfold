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

/-- The sections of `X` obtained by gluing, as the section of `F` varies,
are natural in the scheme over which the section is given. -/
theorem sheafHomGlue_natural {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (sec : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback πF (yoneda.map (f i))).obj
        (op (pullback (πF.app (op W) x) (f i))))
    (hsecfst : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback.fst πF (yoneda.map (f i))).app
          (op (pullback (πF.app (op W) x) (f i))) (sec W x i) =
        F.map (pullback.fst (πF.app (op W) x) (f i)).op x)
    (hsecsnd : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback.snd πF (yoneda.map (f i))).app
          (op (pullback (πF.app (op W) x) (f i))) (sec W x i) =
        pullback.snd (πF.app (op W) x) (f i))
    (hsh : ∀ (W : Scheme.{u}) (x : F.obj (op W)), ∃! t : X.obj (op W),
      ∀ i, X.map (pullback.fst (πF.app (op W) x) (f i)).op t =
        (θ i).app _ (sec W x i))
    (θ₀ : ∀ (W : Scheme.{u}), F.obj (op W) → X.obj (op W))
    (hθ₀ : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      X.map (pullback.fst (πF.app (op W) x) (f i)).op (θ₀ W x) =
        (θ i).app _ (sec W x i)) :
    ∀ {W W' : Scheme.{u}} (g : W ⟶ W') (x : F.obj (op W')),
      θ₀ W (F.map g.op x) = X.map g.op (θ₀ W' x) := by
  intro W W' g x
  apply (hsh W (F.map g.op x)).unique
  · exact hθ₀ W (F.map g.op x)
  · intro i
    have hπ : πF.app (op W) (F.map g.op x) = g ≫ πF.app (op W') x :=
      NatTrans.naturality_apply πF g.op x
    set σ : pullback (πF.app (op W) (F.map g.op x)) (f i) ⟶
        pullback (πF.app (op W') x) (f i) :=
      pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by
        rw [Category.assoc, ← hπ]
        exact pullback.condition) with hσ
    have hsecσ : (pullback πF (yoneda.map (f i))).map σ.op (sec W' x i) =
        sec W (F.map g.op x) i := by
      apply sheafHomGlue_section_ext πF (f i)
      · calc (pullback.fst πF (yoneda.map (f i))).app (op (pullback (πF.app (op W) (F.map g.op x)) (f i))) ((pullback πF (yoneda.map (f i))).map σ.op (sec W' x i))
            = F.map σ.op (F.map (pullback.fst (πF.app (op W') x) (f i)).op x) := (NatTrans.naturality_apply _ σ.op _).trans (congrArg (fun y => F.map σ.op y) (hsecfst W' x i))
          _ = F.map (g.op ≫ (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op) x := by
            have e1 : (pullback.fst (πF.app (op W') x) (f i)).op ≫ σ.op =
                g.op ≫ (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op := by
              rw [← op_comp, ← op_comp, hσ, pullback.lift_fst]
            rw [← e1, CategoryTheory.Functor.map_comp]<;> rfl
          _ = F.map (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op (F.map g.op x) := by
            rw [CategoryTheory.Functor.map_comp]<;> rfl
          _ = (pullback.fst πF (yoneda.map (f i))).app _ (sec W (F.map g.op x) i) :=
            (hsecfst W (F.map g.op x) i).symm
      · calc (pullback.snd πF (yoneda.map (f i))).app (op (pullback (πF.app (op W) (F.map g.op x)) (f i))) ((pullback πF (yoneda.map (f i))).map σ.op (sec W' x i))
            = σ ≫ pullback.snd (πF.app (op W') x) (f i) := (NatTrans.naturality_apply _ σ.op _).trans (congrArg (fun y => (yoneda.obj (U i)).map σ.op y) (hsecsnd W' x i))
          _ = pullback.snd (πF.app (op W) (F.map g.op x)) (f i) := by
            rw [hσ, pullback.lift_snd]
          _ = (pullback.snd πF (yoneda.map (f i))).app _ (sec W (F.map g.op x) i) :=
            (hsecsnd W (F.map g.op x) i).symm
    calc X.map (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op (X.map g.op (θ₀ W' x))
      = X.map (g.op ≫ (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op) (θ₀ W' x) := by
          rw [CategoryTheory.Functor.map_comp]<;> rfl
      _ = X.map ((pullback.fst (πF.app (op W') x) (f i)).op ≫ σ.op) (θ₀ W' x) := by
          have e2 : g.op ≫ (pullback.fst (πF.app (op W) (F.map g.op x)) (f i)).op =
              (pullback.fst (πF.app (op W') x) (f i)).op ≫ σ.op := by
            rw [← op_comp, ← op_comp, hσ, pullback.lift_fst]
          rw [e2]
      _ = X.map σ.op (X.map (pullback.fst (πF.app (op W') x) (f i)).op (θ₀ W' x)) := by
          rw [CategoryTheory.Functor.map_comp]<;> rfl
      _ = X.map σ.op ((θ i).app _ (sec W' x i)) := by rw [hθ₀ W' x i]
      _ = (θ i).app _ ((pullback πF (yoneda.map (f i))).map σ.op (sec W' x i)) :=
          (NatTrans.naturality_apply (θ i) _ _).symm
      _ = (θ i).app _ (sec W (F.map g.op x) i) := by rw [hsecσ]

end HodgeAtoms
