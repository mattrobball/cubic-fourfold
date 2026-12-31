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

/-- Compatibility of the `i`-th map with the `k`-th chosen section, over
the pullback scheme for `k` at the first component of a section over
the `i`-th pullback. -/
theorem sheafHomGlue_fst_apply_of_compat {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫ θ i =
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map h)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hh]) ≫ θ k)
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
    (i : ι) (W : Scheme.{u})
    (s : (pullback πF (yoneda.map (f i))).obj (op W)) (k : ι) :
    X.map (pullback.fst
        (πF.app (op W) ((pullback.fst πF (yoneda.map (f i))).app (op W) s))
        (f k)).op ((θ i).app (op W) s) =
      (θ k).app _
        (sec W ((pullback.fst πF (yoneda.map (f i))).app (op W) s) k) := by
  set x₀ : F.obj (op W) := (pullback.fst πF (yoneda.map (f i))).app (op W) s with hx₀
  set PBk : Scheme.{u} := pullback (πF.app (op W) x₀) (f k) with hPBk
  set fstk : PBk ⟶ W := pullback.fst _ _ with hfstk
  set qk : PBk ⟶ T := fstk ≫ πF.app (op W) x₀ with hqk
  have hπk : πF.app (op PBk) (F.map fstk.op x₀) = qk :=
    NatTrans.naturality_apply πF fstk.op x₀
  have hh0 : fstk ≫ πF.app (op W) x₀ = 𝟙 PBk ≫ qk := by
    rw [Category.id_comp, hqk]
  obtain ⟨secK, hsecKfst, hsecKsnd⟩ :=
    sheafHomGlue_sectionExists πF qk x₀ fstk (𝟙 PBk) hh0
  set g' : PBk ⟶ U i := (pullback.snd πF (yoneda.map (f i))).app _
    ((pullback πF (yoneda.map (f i))).map fstk.op s) with hg'
  have hg'eq : g' ≫ f i = qk :=
    calc g' ≫ f i = ((pullback.snd πF (yoneda.map (f i)) ≫ yoneda.map (f i)).app _
          ((pullback πF (yoneda.map (f i))).map fstk.op s)) := rfl
      _ = ((pullback.fst πF (yoneda.map (f i)) ≫ πF).app _
          ((pullback πF (yoneda.map (f i))).map fstk.op s)) := by rw [pullback.condition]
      _ = πF.app _ (F.map fstk.op x₀) := by
          simp only [NatTrans.comp_app, comp_apply]
          rw [NatTrans.naturality_apply (pullback.fst πF (yoneda.map (f i))) fstk.op s]<;> rfl
      _ = qk := hπk
  have hk'eq : pullback.snd (πF.app (op W) x₀) (f k) ≫ f k = qk :=
    pullback.condition.symm
  have hAiFst : (pullback.fst πF (yoneda.map (f i))).app (op PBk)
      ((pullback πF (yoneda.map (f i))).map fstk.op s) = F.map fstk.op x₀ := by
    rw [NatTrans.naturality_apply]
  have hAiSnd : (pullback.snd πF (yoneda.map (f i))).app (op PBk)
      ((pullback πF (yoneda.map (f i))).map fstk.op s) = g' := rfl
  have hsecAi := sheafHomGlue_section_eq_of_lift πF (f i) qk g' hg'eq
    hsecKfst hsecKsnd hAiFst hAiSnd
  have hsecAk := sheafHomGlue_section_eq_of_lift πF (f k) qk
    (pullback.snd (πF.app (op W) x₀) (f k)) hk'eq
    hsecKfst hsecKsnd (hsecfst W x₀ k) (hsecsnd W x₀ k)
  have hcomp := congrFun (congrArg (fun φ : pullback πF (yoneda.map qk) ⟶ X =>
    ⇑(ConcreteCategory.hom (φ.app (op PBk)))) (hcompat PBk qk i k g'
      (pullback.snd (πF.app (op W) x₀) (f k)) hg'eq hk'eq)) secK
  simp only [NatTrans.comp_app, CategoryTheory.hom_comp, comp_apply] at hcomp
  calc X.map fstk.op ((θ i).app (op W) s)
    = (θ i).app _ ((pullback πF (yoneda.map (f i))).map fstk.op s) :=
        (NatTrans.naturality_apply (θ i) _ _).symm
    _ = (θ i).app _ ((pullback.lift (pullback.fst πF (yoneda.map qk))
          (pullback.snd πF (yoneda.map qk) ≫ yoneda.map g')
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg'eq])).app _
            secK) := by
        rw [hsecAi]
    _ = (θ k).app _ ((pullback.lift (pullback.fst πF (yoneda.map qk))
          (pullback.snd πF (yoneda.map qk) ≫
            yoneda.map (pullback.snd (πF.app (op W) x₀) (f k)))
          (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hk'eq])).app _
            secK) := hcomp
    _ = (θ k).app _ (sec W x₀ k) := by rw [hsecAk]

/-- The glued section, evaluated at the first component of a section over
a pullback scheme, is the value of the corresponding map there. -/
theorem sheafHomGlue_fst_apply {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫ θ i =
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map h)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hh]) ≫ θ k)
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
    ∀ (i : ι) (W : Scheme.{u})
      (s : (pullback πF (yoneda.map (f i))).obj (op W)),
      θ₀ W ((pullback.fst πF (yoneda.map (f i))).app (op W) s) =
        (θ i).app (op W) s := by
  intro i W s
  set x₀ : F.obj (op W) := (pullback.fst πF (yoneda.map (f i))).app (op W) s with hx₀
  apply (hsh W x₀).unique
  · exact hθ₀ W x₀
  · intro k
    exact sheafHomGlue_fst_apply_of_compat f πF θ hcompat sec hsecfst hsecsnd i W s k

end HodgeAtoms
