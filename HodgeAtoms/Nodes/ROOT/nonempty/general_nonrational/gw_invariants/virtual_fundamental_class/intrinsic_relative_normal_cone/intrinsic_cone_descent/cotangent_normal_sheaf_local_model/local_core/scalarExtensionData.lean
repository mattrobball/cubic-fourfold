module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_contracting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

namespace CotangentLocal

/-- Chosen extensions of objects together with maps on their carriers.
Only the generator equations are required, not the coherence diagrams. -/
structure ScalarExtensionData
    {B : Scheme.{0}} (Z : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Z (schemeStack B))
    {D : Type*} [Category* D] (P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D) where
  zeroSec : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor
  zeroOver : zeroSec ≫ πZ ≅ 𝟙 (schemeStack B).toSchPseudofunctor
  m : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
      Z.toSchPseudofunctor.obj ⟨op z.base⟩
  πm : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (πZ.app ⟨op z.base⟩).toFunctor.obj (m z s) ⟶
        (πZ.app ⟨op z.base⟩).toFunctor.obj z.fiber
  M : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨z.base, m z s⟩)
  M_base : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s s') (hs),
      (M k s s' hs).base = k.base
  u : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      z ⟶ (⟨z.base, m z 1⟩ : Z.toSchPseudofunctor.CoGrothendieck)
  u_base : ∀ z, (u z).base = 𝟙 z.base
  o : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      (⟨z.base, m z 0⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨z.base, (zeroSec.app ⟨op z.base⟩).toFunctor.obj
          ((πZ.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩
  o_base : ∀ z, (o z).base = 𝟙 z.base
  μ : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (⟨z.base, m z (s * t)⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨z.base, m ⟨z.base, m z t⟩ s⟩
  μ_base : ∀ z s t, (μ z s t).base = 𝟙 z.base
  unit : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
    P.obj x ⟶ P.obj ⟨x.base, m x s⟩
  ext : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤))
    {y : Z.toSchPseudofunctor.CoGrothendieck}
    {f g : (⟨x.base, m x s⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ y},
    f.base = g.base → unit x s ≫ P.map f = unit x s ≫ P.map g → f = g
  faithful : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} {f g : x ⟶ y},
    f.base = g.base → P.map f = P.map g → f = g
  nat : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s t) (h),
    unit x t ≫ P.map (M k s t h) = P.map k ≫ unit y s
  one : ∀ x, P.map (u x) = unit x 1
  mul : ∀ x s t, unit x (s * t) ≫ P.map (μ x s t) =
    unit x t ≫ unit ⟨x.base, m x t⟩ s
  zero : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y),
    P.map k ≫ unit y 0 ≫ P.map (o y) = unit x 0 ≫ P.map (o x) ≫
      P.map ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (πZ ≫ zeroSec)).map k)

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionCoherence {S : Scheme.{0}}
    {B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S) :
    ∃ (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
      (_hz : A.zeroSection = E.zeroSec)
      (η : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
        (A.action.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
          E.m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)),
      (∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
        (k : d' ⟶ d) (hk),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map A.action).map k ≫
            (ι Z.toSchPseudofunctor d.base).map (η d).hom =
          (ι Z.toSchPseudofunctor d'.base).map (η d').hom ≫
            E.M ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk) ∧
      ∃ θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
          (A.action.app ⟨op T⟩).toFunctor.obj
            ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅ E.m ⟨T, z⟩ s,
        (∀ T s z, ∃ e, (θ T s z).hom =
          (η ⟨T, (scalarSectionOnTest πZ (schemeStackMap h) T s).obj z⟩).hom ≫ eqToHom e) ∧
        (∀ T z, (ι Z.toSchPseudofunctor T).map ((A.unitIso T).hom.app z ≫ (θ T 1 z).hom) =
          E.u ⟨T, z⟩) ∧
        (∀ T z (e), (ι Z.toSchPseudofunctor T).map ((A.zeroIso T).hom.app z ≫ eqToHom e) =
          (ι Z.toSchPseudofunctor T).map (θ T 0 z).hom ≫ E.o ⟨T, z⟩) ∧
        (∀ T s t z, (ι Z.toSchPseudofunctor T).map ((A.assocIso T s t).hom.app z ≫
            (A.m T s).map (θ T t z).hom ≫ (θ T s (E.m ⟨T, z⟩ t)).hom) =
          (ι Z.toSchPseudofunctor T).map (θ T (s * t) z).hom ≫ E.μ ⟨T, z⟩ s t) := by
  have tr (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)) (hst : s = t)
      (e : (⟨x.base, E.m x s⟩ : Z.toSchPseudofunctor.CoGrothendieck) = ⟨x.base, E.m x t⟩) :
      (eqToHom e).base = 𝟙 x.base ∧ E.unit x s ≫ P.map (eqToHom e) = E.unit x t := by
    subst t
    exact ⟨rfl, by simp⟩
  refine exists_contractingA1Action_of_scalarFamily h Z πZ E.zeroSec E.zeroOver E.m E.πm
    (@E.M) (@E.M_base) ?_ ?_ E.u E.u_base ?_ E.o E.o_base ?_ E.μ E.μ_base ?_ ?_ ?_ ?_
  · intro z s hs
    apply E.ext z s (E.M_base _ _ _ _)
    rw [E.nat, P.map_id, Category.id_comp, P.map_id, Category.comp_id]
  · intro x y z k l s t r h1 h2 h3
    apply E.ext x r
    · change _ = (E.M k t r h1).base ≫ (E.M l s t h2).base
      rw [E.M_base, E.M_base, E.M_base]
      rfl
    rw [E.nat, P.map_comp, P.map_comp, ← Category.assoc, E.nat,
      Category.assoc, Category.assoc, E.nat]
  · intro x y k hs
    apply E.faithful
    · change k.base ≫ (E.u y).base = (E.u x).base ≫ (E.M _ _ _ hs).base
      rw [E.u_base, E.u_base, E.M_base, Category.id_comp, Category.comp_id]
    rw [P.map_comp, P.map_comp, E.one, E.one, E.nat]
  · intro x y k hs
    apply E.ext x 0
    · change (E.M k 0 0 hs).base ≫ (E.o y).base = (E.o x).base ≫ k.base
      rw [E.M_base, E.o_base, E.o_base, Category.id_comp, Category.comp_id]
    rw [P.map_comp, P.map_comp, ← Category.assoc, E.nat, Category.assoc, E.zero]
  · intro x y k s t r q hs ht hst hs'
    apply E.ext x (r * q)
    · change (E.M k _ _ hst).base ≫ (E.μ y s t).base =
        (E.μ x r q).base ≫ (E.M (E.M k t q ht) s r hs').base
      rw [E.M_base, E.μ_base, E.μ_base, E.M_base, E.M_base, Category.id_comp, Category.comp_id]
    rw [P.map_comp, P.map_comp, ← Category.assoc, E.nat, Category.assoc, E.mul,
      ← Category.assoc (E.unit x _), E.mul, Category.assoc, E.nat, ← Category.assoc,
      ← Category.assoc (E.unit x _), E.nat]
  · intro z s e
    obtain ⟨hb, he⟩ := tr z _ _ (one_mul s) e
    apply E.ext z _
    · change _ = (eqToHom e).base ≫ (E.u _).base
      rw [E.μ_base, hb, E.u_base, Category.id_comp]
    rw [E.mul, P.map_comp, ← Category.assoc, he, E.one]
  · intro z s e h'
    obtain ⟨hb, he⟩ := tr z _ _ (mul_one s) e
    apply E.ext z _
    · change _ = (eqToHom e).base ≫ (E.M _ _ _ h').base
      rw [E.μ_base, hb, E.M_base, E.u_base, Category.id_comp]
    rw [E.mul, P.map_comp, ← Category.assoc, he, E.nat, E.one]
  · intro z r s t e h'
    obtain ⟨hb, he⟩ := tr z _ _ (mul_assoc r s t).symm e
    apply E.ext z _
    · change (E.μ z r (s * t)).base ≫ (E.M (E.μ z s t) r r h').base =
        (eqToHom e).base ≫ (E.μ z (r * s) t).base ≫ (E.μ ⟨z.base, E.m z t⟩ r s).base
      rw [hb, E.M_base, E.μ_base, E.μ_base, E.μ_base, E.μ_base, Category.id_comp, Category.id_comp]
    rw [P.map_comp, ← Category.assoc, E.mul, Category.assoc, E.nat,
      ← Category.assoc, E.mul, P.map_comp, ← Category.assoc, he,
      P.map_comp, ← Category.assoc (E.unit z (r * s * t)), E.mul, Category.assoc, Category.assoc, E.mul]

end CotangentLocal
end HodgeAtoms.Stack
