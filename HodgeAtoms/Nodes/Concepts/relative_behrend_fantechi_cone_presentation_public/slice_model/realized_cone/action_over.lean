module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_equivariant

/-!
# Morphisms of actions over a map of the bases

Three ways to obtain morphisms of contracting actions: by changing the map of the bases by an
isomorphism, from an equivariant morphism over one base, and by lifting to a 2-fibre product.
-/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

variable {S : Scheme.{u}} {X Y Z W : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πW : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p}
    {h h' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y W πW pY}

/-- A morphism of actions over a map of the bases is one over every isomorphic map, with the same
map of the acted-on stacks. -/
theorem ActionMorphismOver.exists_of_iso (P : ActionMorphismOver A h B) (θ : h ≅ h') :
    ∃ (R : ActionMorphismOver A h' B) (hq : R.q = P.q),
      ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
        onTest(R.over, T) w = eqToHom (by rw [hq]) ≫
          onTest(P.over, T) w ≫ onTest(θ, T) (atTest(πW, T).obj w) := by
  have hover : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      onTest(P.over ≪≫ whiskerLeftIso πW θ, T) w =
        onTest(P.over, T) w ≫ onTest(θ, T) (atTest(πW, T).obj w) := fun T w => rfl
  have hzero : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      onTest(P.zeroMod ≪≫ whiskerRightIso θ A.zeroSection, T) y =
        onTest(P.zeroMod, T) y ≫ atTest(A.zeroSection, T).map (onTest(θ, T) y) :=
    fun T y => rfl
  refine ⟨{ q := P.q
            over := P.over ≪≫ whiskerLeftIso πW θ
            zeroMod := P.zeroMod ≪≫ whiskerRightIso θ A.zeroSection
            actMod := P.actMod
            zeroMod_over := ?_
            actMod_over := ?_
            respectUnit := P.respectUnit
            respectZero := ?_
            respectAssoc := P.respectAssoc
            actMod_natural := P.actMod_natural }, rfl, fun T w => ?_⟩
  · intro T y
    rw [hover, hzero]
    have h₁ := P.zeroMod_over T y
    have h₂ := (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(θ, T) y)
    change atTest(π, T).map (atTest(A.zeroSection, T).map (onTest(θ, T) y)) ≫
        onTest(A.zeroSection_over, T) (atTest(h', T).obj y) =
      onTest(A.zeroSection_over, T) (atTest(h, T).obj y) ≫ onTest(θ, T) y at h₂
    have h₃ := (θ.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(B.zeroSection_over, T) y)
    change atTest(h, T).map (onTest(B.zeroSection_over, T) y) ≫ onTest(θ, T) y =
      onTest(θ, T) (atTest(πW, T).obj (atTest(B.zeroSection, T).obj y)) ≫
        atTest(h', T).map (onTest(B.zeroSection_over, T) y) at h₃
    refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
    exact (Category.assoc _ _ _).symm
  · intro T s w
    rw [hover, hover]
    have h₁ := P.actMod_over T s w
    have h₃ := (θ.hom.as.app ⟨op T⟩).toNatTrans.naturality
      (scalarOverAt πW pY B.action B.action_over T s w)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
    exact (Category.assoc _ _ _).symm
  · intro T w
    rw [hover, hzero]
    have h₁ := P.respectZero T w
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Functor.map_comp _ _ _).symm
  · exact (hover T w).trans (Category.id_comp _).symm

/-- An equivariant morphism whose zero and scalar comparisons lie over the base is a morphism of
actions over the identity of the base. -/
theorem EquivariantMorphism.exists_actionMorphismOver {πZ : Z.toSchPseudofunctor ⟶
      Y.toSchPseudofunctor} {A : PointedContractingA1Action Y Z πZ pY}
    (E : EquivariantMorphism B A)
    (hzero : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πZ, T).map (onTest(E.zeroMod, T) y) ≫ onTest(A.zeroSection_over, T) y =
        onTest(E.overX, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(B.zeroSection_over, T) y)
    (hact : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πZ, T).map ((E.actMod T s).hom.app w) ≫
          scalarOverAt πZ pY A.action A.action_over T s (atTest(E.φ, T).obj w) ≫
            onTest(E.overX, T) w =
        onTest(E.overX, T) ((B.m T s).obj w) ≫
          scalarOverAt πW pY B.action B.action_over T s w) :
    ∃ (R : ActionMorphismOver A (𝟙 Y.toSchPseudofunctor) B) (hq : R.q = E.φ),
      ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
        onTest(R.over, T) w = eqToHom (by rw [hq]) ≫ onTest(E.overX, T) w := by
  have hover : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      onTest(E.overX ≪≫ (ρ_ πW).symm, T) w = onTest(E.overX, T) w := fun T w =>
    Category.comp_id _
  have hz : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      onTest(E.zeroMod ≪≫ (λ_ A.zeroSection).symm, T) y = onTest(E.zeroMod, T) y := fun T y =>
    Category.comp_id _
  refine ⟨{ q := E.φ
            over := E.overX ≪≫ (ρ_ πW).symm
            zeroMod := E.zeroMod ≪≫ (λ_ A.zeroSection).symm
            actMod := E.actMod
            zeroMod_over := ?_
            actMod_over := ?_
            respectUnit := E.respectUnit
            respectZero := ?_
            respectAssoc := E.respectAssoc
            actMod_natural := fun f s w => (E.actMod_natural f s w).symm }, rfl, fun T w => ?_⟩
  · intro T y
    rw [hover, hz]
    exact hzero T y
  · intro T s w
    rw [hover, hover]
    exact hact T s w
  · intro T w
    rw [hover, hz]
    exact E.respectZero T w
  · exact (hover T w).trans (Category.id_comp _).symm

/-- A morphism of actions over a map `h` of the bases lifts, equivariantly, to every action on the
2-fibre product of the target with `h` whose first projection is a morphism of actions by the
structure isomorphisms of the fibre product. -/
theorem ActionMorphismOver.exists_equivariantMorphism_lift (P : ActionMorphismOver A h B)
    (C : PointedContractingA1Action Y (twoFibreProductStack π h)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π h) pY)
    (R : ActionMorphismOver A h C)
    (hq : R.q = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π h)
    (hover : ∀ (T : Scheme.{u}) (w : (twoFibreProductStack π h).toSchPseudofunctor.obj ⟨op T⟩),
      onTest(R.over, T) w = eqToHom (by rw [hq]; rfl) ≫ w.iso.hom) :
    ∃ M : EquivariantMorphism B C,
      M.φ = TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π h P.q πW P.over := by
  obtain ⟨q, over, zeroMod, actMod, r₁, r₂, r₃, r₄, r₅, r₆⟩ := R
  dsimp only at hq hover
  subst hq
  have hov : ∀ (T : Scheme.{u})
      (w : (twoFibreProductStack π h).toSchPseudofunctor.obj ⟨op T⟩),
      onTest(over, T) w = w.iso.hom := fun T w => (hover T w).trans (Category.id_comp _)
  refine exists_equivariantMorphism_of_actionMorphismOver P
    ⟨_, over, zeroMod, actMod, r₁, r₂, r₃, r₄, r₅, r₆⟩
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π h P.q πW P.over)
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π h P.q πW P.over)
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π h P.q πW P.over) ?_ ?_ ?_
  · intro T w
    refine Eq.trans ?_ (congrArg (· ≫ _) (hov T _)).symm
    change atTest(π, T).map (𝟙 _) ≫ onTest(P.over, T) w =
      onTest(P.over, T) w ≫ atTest(h, T).map (𝟙 _)
    refine (congrArg (· ≫ onTest(P.over, T) w) (CategoryTheory.Functor.map_id atTest(π, T) _)).trans ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
    exact congrArg (onTest(P.over, T) w ≫ ·) (CategoryTheory.Functor.map_id atTest(h, T) _).symm
  · intro T a b f g h₁ h₂
    exact CategoricalPullback.hom_ext h₁ h₂
  · intro T a b f₁ f₂ hf
    have hf' : atTest(π, T).map f₁ ≫ b.iso.hom = a.iso.hom ≫ atTest(h, T).map f₂ :=
      (congrArg (_ ≫ ·) (hov T b)).symm.trans (hf.trans (congrArg (· ≫ _) (hov T a)))
    exact ⟨CategoricalPullback.mkIso (@asIso _ _ _ _ f₁ ((Z.isGroupoid T).all_isIso f₁))
      (@asIso _ _ _ _ f₂ ((Y.isGroupoid T).all_isIso f₂)) hf', rfl, rfl⟩

end HodgeAtoms.Cones
