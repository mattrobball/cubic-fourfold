module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The unit and zero arrows of a scalar family on the total category of a stack give unit and
zero maps on its fibres, natural and compatible with restriction. -/
theorem exists_unitZeroMaps_of_scalarFamily
    (G : SchPseudofunctor.{0}) (w : G ⟶ G)
    (m : ∀ z : G.CoGrothendieck, Γ(z.base, ⊤) → G.obj ⟨op z.base⟩)
    (M : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : G.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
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
    (u_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (1 : Γ(z.base, ⊤)) = 1), k ≫ u z = u z' ≫ M k 1 1 hs)
    (o : ∀ z : G.CoGrothendieck, (⟨z.base, m z 0⟩ : G.CoGrothendieck) ⟶
      ⟨z.base, (w.app ⟨op z.base⟩).toFunctor.obj z.fiber⟩)
    (o_base : ∀ z, (o z).base = 𝟙 z.base)
    (o_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (0 : Γ(z.base, ⊤)) = 0),
      M k 0 0 hs ≫ o z = o z' ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.map w).map k) :
    ∃ (uF : ∀ (T : Scheme.{0}) (z : G.obj ⟨op T⟩), z ⟶ m ⟨T, z⟩ 1)
      (oF : ∀ (T : Scheme.{0}) (z : G.obj ⟨op T⟩),
        m ⟨T, z⟩ 0 ⟶ (w.app ⟨op T⟩).toFunctor.obj z),
      (∀ T z, (ι G T).map (uF T z) = u ⟨T, z⟩) ∧
      (∀ T z, (ι G T).map (oF T z) = o ⟨T, z⟩) ∧
      (∀ (T : Scheme.{0}) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
        f ≫ uF T z' = uF T z ≫ mF T 1 z z' f) ∧
      (∀ (T : Scheme.{0}) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
        mF T 0 z z' f ≫ oF T z' = oF T z ≫ (w.app ⟨op T⟩).toFunctor.map f) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (h1 : f.appTop 1 = 1) (z : G.obj ⟨op T⟩),
        uF R ((G.map f.op.toLoc).toFunctor.obj z) ≫ mres f 1 1 h1 z =
          (G.map f.op.toLoc).toFunctor.map (uF T z)) ∧
      (∀ {R T : Scheme.{0}} (f : R ⟶ T) (h0 : f.appTop 0 = 0) (z : G.obj ⟨op T⟩),
        mres f 0 0 h0 z ≫ (G.map f.op.toLoc).toFunctor.map (oF T z) =
          oF R ((G.map f.op.toLoc).toFunctor.obj z) ≫
            (w.naturality f.op.toLoc).hom.toNatTrans.app z) := by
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
  have huF : ∀ (T : Scheme.{0}) (z : G.obj ⟨op T⟩), ∃ p : z ⟶ m ⟨T, z⟩ 1,
      (ι G T).map p = u ⟨T, z⟩ := fun T z => exists_ι_map_of_base_eq_id (u ⟨T, z⟩) (u_base _)
  choose uF uFs using huF
  have hoF : ∀ (T : Scheme.{0}) (z : G.obj ⟨op T⟩),
      ∃ p : m ⟨T, z⟩ 0 ⟶ (w.app ⟨op T⟩).toFunctor.obj z, (ι G T).map p = o ⟨T, z⟩ :=
    fun T z => exists_ι_map_of_base_eq_id (o ⟨T, z⟩) (o_base _)
  choose oF oFs using hoF
  refine ⟨uF, oF, uFs, oFs, ?_, ?_, ?_, ?_⟩
  · intro T z z' f
    apply hfaith
    refine (CategoryTheory.Functor.map_comp _ _ _).trans
      (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    refine (congrArg (fun q => _ ≫ q) (uFs T z')).trans
      ((u_nat ((ι G T).map f) (h1base T f 1)).trans ?_)
    exact congrArg₂ (fun p q => p ≫ q) (uFs T z).symm (mFs T 1 f _).symm
  · intro T z z' f
    apply hfaith
    refine (CategoryTheory.Functor.map_comp _ _ _).trans
      (Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm)
    refine (congrArg₂ (fun p q => p ≫ q) (mFs T 0 f (h1base T f 0)) (oFs T z')).trans ?_
    refine (o_nat ((ι G T).map f) (h1base T f 0)).trans ?_
    exact congrArg₂ (fun p q => p ≫ q) (oFs T z).symm (coGrothendieckMap_map_ι w T f)
  · intro R T f h1 z
    apply hinj f
    have e1 : cartesianLift z f ≫ u ⟨T, z⟩ =
        (ι G R).map ((G.map f.op.toLoc).toFunctor.map (uF T z)) ≫
          cartesianLift (m ⟨T, z⟩ 1) f := by
      refine (congrArg (fun q => _ ≫ q) (uFs T z).symm).trans ?_
      exact cartesianLift_comp_ι_map (G := G) f _
    have e2 : u ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ ≫ M (cartesianLift z f) 1 1 h1 =
        (ι G R).map (uF R ((G.map f.op.toLoc).toFunctor.obj z) ≫ mres f 1 1 h1 z) ≫
          cartesianLift (m ⟨T, z⟩ 1) f := by
      refine (congrArg₂ (fun p q => p ≫ q) (uFs _ _).symm (mress f 1 1 h1 z).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    exact e2.symm.trans ((u_nat (cartesianLift z f) h1).symm.trans e1)
  · intro R T f h0 z
    apply hinj f
    have e1 : (CategoryTheory.Pseudofunctor.CoGrothendieck.map w).map (cartesianLift z f) =
        (ι G R).map ((w.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
          cartesianLift ((w.app ⟨op T⟩).toFunctor.obj z) f := by
      refine Eq.trans ?_ (ι_map_comp_cartesianLift (G := G) f _).symm
      fapply Pseudofunctor.CoGrothendieck.Hom.ext
      · rfl
      · change (w.app ⟨op R⟩).toFunctor.map (𝟙 _) ≫
            (w.naturality f.op.toLoc).hom.toNatTrans.app z =
          (w.naturality f.op.toLoc).hom.toNatTrans.app z ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    have e2 : M (cartesianLift z f) 0 0 h0 ≫ o ⟨T, z⟩ =
        (ι G R).map (mres f 0 0 h0 z ≫ (G.map f.op.toLoc).toFunctor.map (oF T z)) ≫
          cartesianLift ((w.app ⟨op T⟩).toFunctor.obj z) f := by
      refine (congrArg₂ (fun p q => p ≫ q) (mress f 0 0 h0 z).symm (oFs T z).symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans (congrArg (fun q => _ ≫ q) (cartesianLift_comp_ι_map (G := G) f _)) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    have e3 : o ⟨R, (G.map f.op.toLoc).toFunctor.obj z⟩ ≫
          (CategoryTheory.Pseudofunctor.CoGrothendieck.map w).map (cartesianLift z f) =
        (ι G R).map (oF R ((G.map f.op.toLoc).toFunctor.obj z) ≫
          (w.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
          cartesianLift ((w.app ⟨op T⟩).toFunctor.obj z) f := by
      refine (congrArg₂ (fun p q => p ≫ q) (oFs _ _).symm e1).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun q => q ≫ _) (CategoryTheory.Functor.map_comp _ _ _).symm
    exact e2.symm.trans ((o_nat (cartesianLift z f) h0).trans e3)

end HodgeAtoms.Stack
