module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- The arrows of a scalar family on the total category of a stack give maps on its fibres, and
maps comparing its value at a restriction with the restriction of its value. -/
theorem exists_fibreMaps_of_scalarFamily
    (G : SchPseudofunctor.{0})
    (m : ∀ z : G.CoGrothendieck, Γ(z.base, ⊤) → G.obj ⟨op z.base⟩)
    (M : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : G.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
    (M_base : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s s') (hs), (M k s s' hs).base = k.base)
    (M_comp : ∀ {z'' z' z : G.CoGrothendieck} (k : z'' ⟶ z') (l : z' ⟶ z)
      (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤)) (s'' : Γ(z''.base, ⊤))
      (h1 : k.base.appTop s' = s'') (h2 : l.base.appTop s = s')
      (h3 : (k ≫ l).base.appTop s = s''),
      M (k ≫ l) s s'' h3 = M k s' s'' h1 ≫ M l s s' h2) :
    ∃ (mF : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z z' : G.obj ⟨op T⟩), (z ⟶ z') →
          (m ⟨T, z⟩ s ⟶ m ⟨T, z'⟩ s))
      (mres : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)), f.appTop s = s' →
          ∀ z : G.obj ⟨op T⟩, m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ s' ⟶
            (G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ s)),
      (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z')
          (hs : ((ι G T).map f).base.appTop s = s),
          (ι G T).map (mF T s z z' f) = M ((ι G T).map f) s s hs) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)) (e : f.appTop s = s')
          (z : G.obj ⟨op T⟩),
          (ι G R).map (mres f s s' e z) ≫ cartesianLift (m ⟨T, z⟩ s) f =
            M (cartesianLift z f) s s' e) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)) (e : f.appTop s = s')
          {x x' : G.obj ⟨op T⟩} (g : x ⟶ x'),
          mres f s s' e x ≫ (G.map f.op.toLoc).toFunctor.map (mF T s x x' g) =
            mF R s' ((G.map f.op.toLoc).toFunctor.obj x) ((G.map f.op.toLoc).toFunctor.obj x')
              ((G.map f.op.toLoc).toFunctor.map g) ≫ mres f s s' e x') := by
  have hfaith : ∀ (T : Scheme.{0}) {a b : G.obj ⟨op T⟩} (p q : a ⟶ b),
      (ι G T).map p = (ι G T).map q → p = q := fun T _ _ _ _ e =>
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := G) T).map_injective e
  have hinj : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {a : G.obj ⟨op R⟩} {b : G.obj ⟨op T⟩}
      (p q : a ⟶ (G.map f.op.toLoc).toFunctor.obj b),
      (ι G R).map p ≫ cartesianLift b f = (ι G R).map q ≫ cartesianLift b f → p = q := by
    intro R T f a b p q e
    rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at e
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  have hbase : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {x : G.obj ⟨op R⟩} {y : G.obj ⟨op T⟩}
      (φ : (⟨R, x⟩ : G.CoGrothendieck) ⟶ ⟨T, y⟩), φ.base = f →
      ∃ χ : x ⟶ (G.map f.op.toLoc).toFunctor.obj y, (ι G R).map χ ≫ cartesianLift y f = φ := by
    intro R T f x y φ e
    obtain ⟨b, χ⟩ := φ
    change b = f at e
    subst e
    exact ⟨χ, ι_map_comp_cartesianLift _ _⟩
  have hMc : ∀ {z' z : G.CoGrothendieck} {k l : z' ⟶ z} (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤))
      (hk : k.base.appTop s = s') (hl : l.base.appTop s = s'), k = l →
      M k s s' hk = M l s s' hl := by
    intro z' z k l s s' hk hl e
    subst e
    rfl
  have h1base : ∀ (T : Scheme.{0}) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z') (s : Γ(T, ⊤)),
      ((ι G T).map f).base.appTop s = s := fun T z z' f s => rfl
  have hmF : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
      ∃ p : m ⟨T, z⟩ s ⟶ m ⟨T, z'⟩ s, (ι G T).map p = M ((ι G T).map f) s s (h1base T f s) :=
    fun T s z z' f => exists_ι_map_of_base_eq_id _ (M_base _ _ _ _)
  choose mF mFs using hmF
  have hres : ∀ (R T : Scheme.{0}) (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤))
      (e : f.appTop s = s') (z : G.obj ⟨op T⟩),
      ∃ p : m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ s' ⟶
          (G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ s),
        (ι G R).map p ≫ cartesianLift (m ⟨T, z⟩ s) f = M (cartesianLift z f) s s' e :=
    fun R T f s s' e z => hbase f _ (M_base _ _ _ _)
  choose mres mress using hres
  refine ⟨fun T s z z' f => mF T s f, fun {R T} f s s' e z => mres R T f s s' e z,
    fun T s z z' f _ => mFs T s f, fun {R T} f s s' e z => mress R T f s s' e z, ?_⟩
  intro R T f s s' e x x' g
  apply hinj f
  let uu := (G.map f.op.toLoc).toFunctor
  have c1 : M (cartesianLift x f ≫ (ι G T).map g) s s' e =
      (ι G R).map (mres R T f s s' e x ≫ uu.map (mF T s g)) ≫ cartesianLift (m ⟨T, x'⟩ s) f := by
    refine (M_comp (cartesianLift x f) ((ι G T).map g) s s s' e rfl e).trans ?_
    refine (congrArg₂ (fun p q => p ≫ q) (mress R T f s s' e x).symm (mFs T s g).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (fun q => _ ≫ q) (cartesianLift_comp_ι_map (G := G) f _)) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
  have c2 : M ((ι G R).map (uu.map g) ≫ cartesianLift x' f) s s' e =
      (ι G R).map (mF R s' (uu.map g) ≫ mres R T f s s' e x') ≫ cartesianLift (m ⟨T, x'⟩ s) f := by
    refine (M_comp ((ι G R).map (uu.map g)) (cartesianLift x' f) s s' s' rfl e e).trans ?_
    refine (congrArg₂ (fun p q => p ≫ q) (mFs R s' (uu.map g)).symm
      (mress R T f s s' e x').symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
  refine c1.symm.trans (Eq.trans ?_ c2)
  exact hMc _ _ _ _ (cartesianLift_comp_ι_map (G := G) f g)

end HodgeAtoms.Stack
