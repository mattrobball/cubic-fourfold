module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_diagram
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication on the geometric domain as a diagram in the total
Picard category. Its arrows and the test-scheme projection are prescribed. -/
theorem normalSmallScalarDomain {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (n : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor) :
    let Q := Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b) π)
    let c := normalActionScalarCoordinate π b
    ∃ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
        Γ(z.base, ⊤) ≃+* R(Base).obj (op (n.obj z).base.base))
      (_hs : ∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (r : Γ(w.base, ⊤)),
        s z (f.base.appTop r) = R(Base).map (n.map f).base.base.op (s w r)),
      (∀ z r, HEq (s z r).down r) ∧
      ∃ (Ψ : (actionDomain X N π b).CoGrothendieck ⥤ P.CoGrothendieck)
        (e : ∀ d, Ψ.obj d =
          (⟨(n.obj (Q.obj d)).base,
            (L.scalar (n.obj (Q.obj d)).base (s (Q.obj d) (c d))).obj (n.obj (Q.obj d)).fiber⟩ :
              P.CoGrothendieck)),
        Ψ ⋙ Pseudofunctor.CoGrothendieck.forget P =
          (Q ⋙ n) ⋙ Pseudofunctor.CoGrothendieck.forget P ∧
        ∀ {d d'} (f : d ⟶ d'), ∃ h,
          Ψ.map f ≫ eqToHom (e d') = eqToHom (e d) ≫
            normalPicardScaledArrowFrom L (n.map (Q.map f)) (s (Q.obj d') (c d'))
              (s (Q.obj d) (c d)) h := by
  intro Q c
  obtain ⟨t, ht, ht'⟩ := normalSmallScalars _ _ hn.symm
  let s : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
      Γ(z.base, ⊤) ≃+* R(Base).obj (op (n.obj z).base.base) :=
    fun z => (t z).trans ULift.ringEquiv.symm
  have hs : ∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (r : Γ(w.base, ⊤)),
      s z (f.base.appTop r) = R(Base).map (n.map f).base.base.op (s w r) := by
    intro z w f r
    exact congrArg ULift.up (ht' f r)
  let a := fun d : (actionDomain X N π b).CoGrothendieck => s (Q.obj d) (c d)
  have ha : ∀ {d d' : (actionDomain X N π b).CoGrothendieck} (f : d ⟶ d'),
      a d = R(Base).map (n.map (Q.map f)).base.base.op (a d') := by
    intro d d' f
    exact (congrArg (s (Q.obj d)) (normalActionScalarCoordinate_appTop π b f).symm).trans
      (hs (Q.map f) (c d'))
  obtain ⟨Ψ, e, he, hm⟩ := normalPicardScaledFunctor L (Q ⋙ n) a @ha
  refine ⟨s, @hs, fun z r => ht z r, Ψ, e, he, ?_⟩
  intro d d' f
  exact ⟨ha f, hm f⟩

end HodgeAtoms.Stack
