module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_monoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_monoid_restrict

public section

open CategoryTheory HodgeAtoms.Cones

namespace HodgeAtoms.Stack

universe v w v' w' r r' v₁ w₁ v₂ w₂

/-- The comparisons of a scalar action which is a section followed by a fixed functor. -/
theorem exists_comparisons_of_composite
    {R : Type r} [Monoid R] {C : Type w} [Category.{v} C] [IsGroupoid C] {E : Type w₁} [Category.{v₁} E]
    (sec : R → C ⥤ E) (A : E ⥤ C) (m : C → R → C) (θ : ∀ (s : R) (x : C), A.obj ((sec s).obj x) ≅ m x s)
    (mF : ∀ (s : R) (x y : C), (x ⟶ y) → (m x s ⟶ m y s))
    (θnat : ∀ (s : R) (x y : C) (f : x ⟶ y),
      A.map ((sec s).map f) ≫ (θ s y).hom = (θ s x).hom ≫ mF s x y f)
    (z0 : R) (W : C ⥤ C) (oF : ∀ x : C, m x z0 ⟶ W.obj x)
    (oF_nat : ∀ (x y : C) (f : x ⟶ y), mF z0 x y f ≫ oF y = oF x ≫ W.map f)
    (uF : ∀ x : C, x ⟶ m x 1)
    (uF_nat : ∀ (x y : C) (f : x ⟶ y), f ≫ uF y = uF x ≫ mF 1 x y f)
    (μF : ∀ (s t : R) (x : C), m x (s * t) ⟶ m (m x t) s)
    (μF_nat : ∀ (s t : R) (x y : C) (f : x ⟶ y),
      mF (s * t) x y f ≫ μF s t y = μF s t x ≫ mF s _ _ (mF t x y f))
    (outer : ∀ (s : R) (x : C),
      μF 1 s x = eqToHom (congrArg (m x) (one_mul s)) ≫ uF (m x s))
    (inner : ∀ (s : R) (x : C),
      μF s 1 x = eqToHom (congrArg (m x) (mul_one s)) ≫ mF s _ _ (uF x))
    (pent : ∀ (r s t : R) (x : C),
      μF r (s * t) x ≫ mF r _ _ (μF s t x) =
        eqToHom (congrArg (m x) (mul_assoc r s t).symm) ≫ μF (r * s) t x ≫ μF r s (m x t)) :
    ∃ (unitIso : 𝟭 C ≅ (sec 1 ⋙ A)) (zeroIso : (sec z0 ⋙ A) ≅ W)
      (assocIso : ∀ s t : R, sec (s * t) ⋙ A ≅ (sec t ⋙ A) ⋙ (sec s ⋙ A)),
      (∀ x, unitIso.hom.app x ≫ (θ 1 x).hom = uF x) ∧
      (∀ x, zeroIso.hom.app x = (θ z0 x).hom ≫ oF x) ∧
      (∀ s t x, (assocIso s t).hom.app x ≫ (sec s ⋙ A).map (θ t x).hom ≫ (θ s (m x t)).hom =
        (θ (s * t) x).hom ≫ μF s t x) ∧
      (∀ (s : R) (x : C), (assocIso 1 s).hom.app x ≫ unitIso.inv.app ((sec s ⋙ A).obj x) =
        eqToHom (congrArg (fun c => (sec c ⋙ A).obj x) (one_mul s))) ∧
      (∀ (s : R) (x : C), (assocIso s 1).hom.app x ≫ (sec s ⋙ A).map (unitIso.inv.app x) =
        eqToHom (congrArg (fun c => (sec c ⋙ A).obj x) (mul_one s))) ∧
      actionFunctorPentagon (fun s => sec s ⋙ A) assocIso :=
  exists_comparisons_of_family (fun s => sec s ⋙ A) m θ mF θnat z0 W oF oF_nat uF uF_nat μF
    μF_nat outer inner pent

/-- The restriction identities for a scalar action which is a section followed by a fixed
functor. -/
theorem comparisons_restrict_of_composite
    {R : Type r} {R' : Type r'} [Monoid R] [Monoid R']
    {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] [IsGroupoid D]
    {E : Type w₁} [Category.{v₁} E] {E' : Type w₂} [Category.{v₂} E']
    (U : C ⥤ D) (φ : R → R') (h1 : φ 1 = 1) (hm : ∀ s t, φ (s * t) = φ s * φ t)
    (sec : R → C ⥤ E) (A : E ⥤ C) (sec' : R' → D ⥤ E') (A' : E' ⥤ D)
    (V : E ⥤ E') (rs : ∀ s : R, U ⋙ sec' (φ s) ⟶ sec s ⋙ V) (ν₀ : V ⋙ A' ⟶ A ⋙ U) (m : C → R → C) (m' : D → R' → D)
    (θ : ∀ (s : R) (x : C), A.obj ((sec s).obj x) ≅ m x s)
    (θ' : ∀ (s : R') (y : D), A'.obj ((sec' s).obj y) ≅ m' y s)
    (mF : ∀ (s : R) (x y : C), (x ⟶ y) → (m x s ⟶ m y s))
    (mF' : ∀ (s : R') (x y : D), (x ⟶ y) → (m' x s ⟶ m' y s))
    (θnat : ∀ (s : R) (x y : C) (f : x ⟶ y),
      A.map ((sec s).map f) ≫ (θ s y).hom = (θ s x).hom ≫ mF s x y f)
    (θnat' : ∀ (s : R') (x y : D) (f : x ⟶ y),
      A'.map ((sec' s).map f) ≫ (θ' s y).hom = (θ' s x).hom ≫ mF' s x y f)
    (mres : ∀ (s : R) (x : C), m' (U.obj x) (φ s) ⟶ U.obj (m x s))
    (θres : ∀ (s : R) (x : C),
      (A'.map ((rs s).app x) ≫ ν₀.app ((sec s).obj x)) ≫ U.map (θ s x).hom =
        (θ' (φ s) (U.obj x)).hom ≫ mres s x)
    (mnat : ∀ (s : R) (x y : C) (g : x ⟶ y),
      mres s x ≫ U.map (mF s x y g) = mF' (φ s) _ _ (U.map g) ≫ mres s y) :
    (∀ (uF : ∀ x : C, x ⟶ m x 1) (uF' : ∀ y : D, y ⟶ m' y 1)
      (unit : 𝟭 C ⟶ sec 1 ⋙ A) (unit' : 𝟭 D ⟶ sec' 1 ⋙ A')
      (_ : ∀ x, unit.app x ≫ (θ 1 x).hom = uF x)
      (_ : ∀ y, unit'.app y ≫ (θ' 1 y).hom = uF' y)
      (_ : ∀ x, uF' (U.obj x) ≫ eqToHom (congrArg (m' (U.obj x)) h1.symm) ≫ mres 1 x =
        U.map (uF x))
      (x : C),
      unit'.app (U.obj x) ≫
          eqToHom (congrArg (fun c => (sec' c ⋙ A').obj (U.obj x)) h1.symm) ≫
          (A'.map ((rs 1).app x) ≫ ν₀.app ((sec 1).obj x)) =
        U.map (unit.app x)) ∧
    (∀ (z : R) (z' : R') (hz : φ z = z') (W : C ⥤ C) (W' : D ⥤ D)
      (oF : ∀ x : C, m x z ⟶ W.obj x) (oF' : ∀ y : D, m' y z' ⟶ W'.obj y)
      (zero : sec z ⋙ A ⟶ W) (zero' : sec' z' ⋙ A' ⟶ W')
      (_ : ∀ x, zero.app x = (θ z x).hom ≫ oF x)
      (_ : ∀ y, zero'.app y = (θ' z' y).hom ≫ oF' y)
      (ν : ∀ x : C, W'.obj (U.obj x) ⟶ U.obj (W.obj x))
      (_ : ∀ x, mres z x ≫ U.map (oF x) =
        eqToHom (congrArg (m' (U.obj x)) hz) ≫ oF' (U.obj x) ≫ ν x)
      (x : C),
      eqToHom (congrArg (fun c => (sec' c ⋙ A').obj (U.obj x)) hz.symm) ≫
          (A'.map ((rs z).app x) ≫ ν₀.app ((sec z).obj x)) ≫
          U.map (zero.app x) = zero'.app (U.obj x) ≫ ν x) ∧
    (∀ (μF : ∀ (s t : R) (x : C), m x (s * t) ⟶ m (m x t) s)
      (μF' : ∀ (s t : R') (y : D), m' y (s * t) ⟶ m' (m' y t) s)
      (assoc : ∀ s t : R, sec (s * t) ⋙ A ⟶ (sec t ⋙ A) ⋙ (sec s ⋙ A))
      (assoc' : ∀ s t : R', sec' (s * t) ⋙ A' ⟶ (sec' t ⋙ A') ⋙ (sec' s ⋙ A'))
      (_ : ∀ s t x, (assoc s t).app x ≫ (sec s ⋙ A).map (θ t x).hom ≫ (θ s (m x t)).hom =
        (θ (s * t) x).hom ≫ μF s t x)
      (_ : ∀ s t y, (assoc' s t).app y ≫ (sec' s ⋙ A').map (θ' t y).hom ≫ (θ' s (m' y t)).hom =
        (θ' (s * t) y).hom ≫ μF' s t y)
      (_ : ∀ s t x, mres (s * t) x ≫ U.map (μF s t x) =
        eqToHom (congrArg (m' (U.obj x)) (hm s t)) ≫ μF' (φ s) (φ t) (U.obj x) ≫
          mF' (φ s) _ _ (mres t x) ≫ mres s (m x t))
      [IsGroupoid C] (s t : R) (x : C),
      (assoc' (φ s) (φ t)).app (U.obj x) ≫ (sec' (φ s) ⋙ A').map
            (A'.map ((rs t).app x) ≫ ν₀.app ((sec t).obj x)) ≫
          (A'.map ((rs s).app ((sec t ⋙ A).obj x)) ≫ ν₀.app ((sec s).obj ((sec t ⋙ A).obj x))) =
        eqToHom (congrArg (fun c => (sec' c ⋙ A').obj (U.obj x)) (hm s t).symm) ≫
          (A'.map ((rs (s * t)).app x) ≫ ν₀.app ((sec (s * t)).obj x)) ≫
          U.map ((assoc s t).app x)) :=
  comparisons_restrict_of_family U φ h1 hm (fun s => sec s ⋙ A) (fun s => sec' s ⋙ A') m m' θ θ'
    mF mF' θnat θnat' (fun s x => A'.map ((rs s).app x) ≫ ν₀.app ((sec s).obj x)) mres θres mnat

end HodgeAtoms.Stack
