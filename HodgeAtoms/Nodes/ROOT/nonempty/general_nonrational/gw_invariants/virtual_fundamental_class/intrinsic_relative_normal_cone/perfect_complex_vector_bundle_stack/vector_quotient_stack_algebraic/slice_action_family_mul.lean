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
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The multiplication arrows of a scalar family on the total category of a stack give
multiplication maps on its fibres, satisfying the unit, associativity, naturality and restriction
identities. -/
theorem exists_mulMaps_of_scalarFamily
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
      M (k ≫ l) s s'' h3 = M k s' s'' h1 ≫ M l s s' h2)
    (mF : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z z' : G.obj ⟨op T⟩), (z ⟶ z') →
      (m ⟨T, z⟩ s ⟶ m ⟨T, z'⟩ s))
    (mFs : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z')
      (hs : ((ι G T).map f).base.appTop s = s),
      (ι G T).map (mF T s z z' f) = M ((ι G T).map f) s s hs)
    (mres : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)), f.appTop s = s' →
      ∀ z : G.obj ⟨op T⟩, m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ s' ⟶
        (G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ s))
    (mress : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (s' : Γ(R, ⊤)) (e : f.appTop s = s')
      (z : G.obj ⟨op T⟩),
      (ι G R).map (mres f s s' e z) ≫ cartesianLift (m ⟨T, z⟩ s) f =
        M (cartesianLift z f) s s' e)
    (u : ∀ z : G.CoGrothendieck, z ⟶ (⟨z.base, m z 1⟩ : G.CoGrothendieck))
    (u_base : ∀ z, (u z).base = 𝟙 z.base)
    (uF : ∀ (T : Scheme.{0}) (z : G.obj ⟨op T⟩), z ⟶ m ⟨T, z⟩ 1)
    (uFs : ∀ T z, (ι G T).map (uF T z) = u ⟨T, z⟩)
    (μ : ∀ (z : G.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (⟨z.base, m z (s * t)⟩ : G.CoGrothendieck) ⟶ ⟨z.base, m ⟨z.base, m z t⟩ s⟩)
    (μ_base : ∀ z s t, (μ z s t).base = 𝟙 z.base)
    (μ_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (s t : Γ(z.base, ⊤)) (s' t' : Γ(z'.base, ⊤)) (_ : k.base.appTop s = s')
      (ht : k.base.appTop t = t') (hst : k.base.appTop (s * t) = s' * t')
      (hs' : (M k t t' ht).base.appTop s = s'),
      M k (s * t) (s' * t') hst ≫ μ z s t = μ z' s' t' ≫ M (M k t t' ht) s s' hs')
    (outer : ∀ (z : G.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (1 * s)⟩ : G.CoGrothendieck) = ⟨z.base, m z s⟩),
      μ z 1 s = eqToHom e ≫ u ⟨z.base, m z s⟩)
    (inner : ∀ (z : G.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (s * 1)⟩ : G.CoGrothendieck) = ⟨z.base, m z s⟩)
      (h' : (u z).base.appTop s = s),
      μ z s 1 = eqToHom e ≫ M (u z) s s h')
    (pent : ∀ (z : G.CoGrothendieck) (r s t : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (r * (s * t))⟩ : G.CoGrothendieck) = ⟨z.base, m z (r * s * t)⟩)
      (h' : (μ z s t).base.appTop r = r),
      μ z r (s * t) ≫ M (μ z s t) r r h' =
        eqToHom e ≫ μ z (r * s) t ≫ μ ⟨z.base, m z t⟩ r s) :
    ∃ μF : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        m ⟨T, z⟩ (s * t) ⟶ m ⟨T, m ⟨T, z⟩ t⟩ s,
      (∀ T s t z, (ι G T).map (μF T s t z) = μ ⟨T, z⟩ s t) ∧
      (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
        mF T (s * t) z z' f ≫ μF T s t z' =
          μF T s t z ≫ mF T s (m ⟨T, z⟩ t) (m ⟨T, z'⟩ t) (mF T t z z' f)) ∧
      (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        μF T 1 s z = eqToHom (congrArg (m ⟨T, z⟩) (one_mul s)) ≫ uF T (m ⟨T, z⟩ s)) ∧
      (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        μF T s 1 z = eqToHom (congrArg (m ⟨T, z⟩) (mul_one s)) ≫ mF T s z (m ⟨T, z⟩ 1) (uF T z)) ∧
      (∀ (T : Scheme.{0}) (r s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        μF T r (s * t) z ≫
          mF T r (m ⟨T, z⟩ (s * t)) (m ⟨T, m ⟨T, z⟩ t⟩ s) (μF T s t z) =
          eqToHom (congrArg (m ⟨T, z⟩) (mul_assoc r s t).symm) ≫ μF T (r * s) t z ≫
            μF T r s (m ⟨T, z⟩ t)) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤)) (s' t' : Γ(R, ⊤))
        (hs : f.appTop s = s') (ht : f.appTop t = t') (hst : f.appTop (s * t) = s' * t')
        (z : G.obj ⟨op T⟩),
        mres f (s * t) (s' * t') hst z ≫ (G.map f.op.toLoc).toFunctor.map (μF T s t z) =
          μF R s' t' ((G.map f.op.toLoc).toFunctor.obj z) ≫
            mF R s' (m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ t')
              ((G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ t)) (mres f t t' ht z) ≫
              mres f s s' hs (m ⟨T, z⟩ t)) := by
  have hfaith : ∀ (T : Scheme.{0}) {a b : G.obj ⟨op T⟩} (p q : a ⟶ b),
      (ι G T).map p = (ι G T).map q → p = q := fun T _ _ _ _ e =>
    (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := G) T).map_injective e
  have hinj : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {a : G.obj ⟨op R⟩} {b : G.obj ⟨op T⟩}
      (p q : a ⟶ (G.map f.op.toLoc).toFunctor.obj b),
      (ι G R).map p ≫ cartesianLift b f = (ι G R).map q ≫ cartesianLift b f → p = q := by
    intro R T f a b p q e
    rw [ι_map_comp_cartesianLift, ι_map_comp_cartesianLift] at e
    exact eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  have h1base : ∀ (T : Scheme.{0}) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z') (s : Γ(T, ⊤)),
      ((ι G T).map f).base.appTop s = s := fun T z z' f s => rfl
  have hMc : ∀ {z' z : G.CoGrothendieck} {k l : z' ⟶ z} (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤))
      (hk : k.base.appTop s = s') (hl : l.base.appTop s = s'), k = l →
      M k s s' hk = M l s s' hl := by
    intro z' z k l s s' hk hl e
    subst e
    rfl
  have hμF : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      ∃ p : m ⟨T, z⟩ (s * t) ⟶ m ⟨T, m ⟨T, z⟩ t⟩ s, (ι G T).map p = μ ⟨T, z⟩ s t :=
    fun T s t z => exists_ι_map_of_base_eq_id (μ ⟨T, z⟩ s t) (μ_base _ _ _)
  choose μF μFs using hμF
  refine ⟨μF, μFs, ?_, ?_, ?_, ?_, ?_⟩
  · intro T s t z z' f
    apply hfaith
    refine (CategoryTheory.Functor.map_comp _ _ _).trans
      (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    have a : M ((ι G T).map f) t t (h1base T f t) = (ι G T).map (mF T t z z' f) :=
      (mFs T t f _).symm
    have b : (M ((ι G T).map f) t t (h1base T f t)).base.appTop s = s :=
      by
        have e := M_base ((ι G T).map f) t t (h1base T f t)
        exact (congrArg (fun q => q.appTop s) e).trans rfl
    refine (congrArg₂ (fun p q => p ≫ q) (mFs T (s * t) f (h1base T f _)) (μFs T s t z')).trans ?_
    refine (μ_nat ((ι G T).map f) s t s t (h1base T f s) (h1base T f t) (h1base T f _) b).trans ?_
    refine congrArg₂ (fun p q => p ≫ q) (μFs T s t z).symm ?_
    exact (hMc _ _ b (h1base T (mF T t z z' f) s) a).trans (mFs T s _ _).symm
  · intro T s z
    apply hfaith
    refine Eq.trans (μFs _ _ _ _) (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    refine (outer ⟨T, z⟩ s (congrArg (fun x => (ι G T).obj x)
      (congrArg (m ⟨T, z⟩) (one_mul s)))).trans ?_
    exact congrArg₂ (fun p q => p ≫ q) (eqToHom_map (ι G T) (congrArg (m ⟨T, z⟩) (one_mul s))).symm (uFs _ _).symm
  · intro T s z
    apply hfaith
    refine Eq.trans (μFs _ _ _ _) (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    have h' : (u ⟨T, z⟩).base.appTop s = s := by
      rw [u_base]
      rfl
    refine (inner ⟨T, z⟩ s (congrArg (fun x => (ι G T).obj x)
      (congrArg (m ⟨T, z⟩) (mul_one s))) h').trans ?_
    refine congrArg₂ (fun p q => p ≫ q) (eqToHom_map (ι G T) (congrArg (m ⟨T, z⟩) (mul_one s))).symm ?_
    exact (hMc _ _ h' (h1base T (uF T z) s) (uFs T z).symm).trans (mFs T s _ _).symm
  · intro T r s t z
    apply hfaith
    have h' : (μ ⟨T, z⟩ s t).base.appTop r = r := by
      rw [μ_base]
      rfl
    refine (CategoryTheory.Functor.map_comp _ _ _).trans
      (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    refine (congrArg₂ (fun p q => p ≫ q) (μFs T r (s * t) z)
      ((mFs T r (μF T s t z) (h1base T _ r)).trans
        (hMc _ _ (h1base T (μF T s t z) r) h' (μFs _ _ _ _)))).trans ?_
    refine (pent ⟨T, z⟩ r s t (congrArg (fun x => (ι G T).obj x)
      (congrArg (m ⟨T, z⟩) (mul_assoc r s t).symm)) h').trans ?_
    refine congrArg₂ (fun p q => p ≫ q)
      (eqToHom_map (ι G T) (congrArg (m ⟨T, z⟩) (mul_assoc r s t).symm)).symm ?_
    refine Eq.trans ?_ (CategoryTheory.Functor.map_comp (ι G T) _ _).symm
    exact congrArg₂ (fun p q => p ≫ q) (μFs _ _ _ _).symm (μFs _ _ _ _).symm
  · intro R T f s t s' t' hs ht hst z
    apply hinj f
    have b : (M (cartesianLift z f) t t' ht).base.appTop s = s' :=
      (congrArg (fun q : R ⟶ T => q.appTop s) (M_base _ _ _ _)).trans hs
    have c1 : M (cartesianLift z f) (s * t) (s' * t') hst ≫ μ ⟨T, z⟩ s t =
        (ι G R).map (mres f (s * t) (s' * t') hst z ≫
            (G.map f.op.toLoc).toFunctor.map (μF T s t z)) ≫
          cartesianLift (m ⟨T, m ⟨T, z⟩ t⟩ s) f := by
      refine (congrArg₂ (fun p q => p ≫ q) (mress f (s * t) (s' * t') hst z).symm
        (μFs T s t z).symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans (congrArg (fun q => _ ≫ q) (cartesianLift_comp_ι_map (G := G) f _)) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    have c2 : M (M (cartesianLift z f) t t' ht) s s' b =
        (ι G R).map (mF R s' (m ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ t')
            ((G.map f.op.toLoc).toFunctor.obj (m ⟨T, z⟩ t)) (mres f t t' ht z) ≫
            mres f s s' hs (m ⟨T, z⟩ t)) ≫
          cartesianLift (m ⟨T, m ⟨T, z⟩ t⟩ s) f := by
      have d : (ι G R).map (mres f t t' ht z) ≫ cartesianLift (m ⟨T, z⟩ t) f =
          M (cartesianLift z f) t t' ht := mress _ _ _ _ _
      refine (hMc (l := (ι G R).map (mres f t t' ht z) ≫ cartesianLift (m ⟨T, z⟩ t) f)
        _ _ b hs d.symm).trans ?_
      refine (M_comp ((ι G R).map (mres f t t' ht z)) (cartesianLift (m ⟨T, z⟩ t) f)
        s s' s' rfl hs hs).trans ?_
      refine (congrArg₂ (fun p q => p ≫ q) (mFs R s' (mres f t t' ht z) _).symm
        (mress f s s' hs _).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    have c3 := μ_nat (cartesianLift z f) s t s' t' hs ht hst b
    refine c1.symm.trans (c3.trans ?_)
    refine (congrArg₂ (fun p q => p ≫ q) (μFs _ _ _ _).symm c2).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm

end HodgeAtoms.Stack
