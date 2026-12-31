module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

set_option quotPrecheck false in
local notation "nM" => (m.functor ⋙ totalStackComparison P)
variable {π b L E m h} {D : NormalScalarDiagram π b L E m h}

set_option quotPrecheck false in
local notation "A(" T ", " s ")" =>
  (scalarSectionOnTest π b T s ⋙ (D.α.app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in

/-- The projection of a section comparison is the equality arrow on test schemes. -/
theorem normalSmallSectionScheme (K : NormalScalarSections D)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor))
    (z : N.toSchPseudofunctor.CoGrothendieck) (t : Γ(z.base, ⊤)) :
    ∃ e, (K.c z t).hom.base.base.left = eqToHom e := by
  let q := pr(F) ⋙ Over.forget Base
  let k := (ι X.toSchPseudofunctor z.base).map (scalarOverAt π b D.α D.over z.base t z.fiber)
  have hp := congrArg (fun g => q.map g) (normalSmallSectionBase K z t)
  have hk := Functor.congr_hom ht k
  change q.map (E.map k) = eqToHom _ ≫ 𝟙 z.base ≫ eqToHom _ at hk
  change q.map (pr(P).map (K.c z t).hom ≫ _) = q.map (_ ≫ E.map k) at hp
  rw [Functor.map_comp, Functor.map_comp, hk] at hp
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map, Category.id_comp, eqToHom_trans] at hp
  have aux {U V W : Scheme.{0}} (a : U ⟶ V) {i : V = W} {j : U = W}
      (p : a ≫ eqToHom i = eqToHom j) : ∃ e, a = eqToHom e := by
    refine ⟨j.trans i.symm, ?_⟩
    apply (cancel_mono (eqToHom i)).mp
    rw [p, eqToHom_trans]
  exact aux _ hp

/-- Sections identified with the same section agree under transport by an equality of schemes. -/
theorem normalSmallSchemeRes
    {T U V : Scheme.{0}} (e : T = U) (f : T ⟶ U) (hf : f = eqToHom e)
    (s : Γ(T, ⊤)) (t : Γ(U, ⊤)) (r : Γ(V, ⊤)) (hs : HEq s r) (ht : HEq t r) :
    s = f.appTop t := by
  subst U f
  exact eq_of_heq (hs.trans ht.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Scalars on an iterated action restrict along the inner section comparison. -/
theorem normalSmallSectionRes (K : NormalScalarSections D)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor))
    (z : N.toSchPseudofunctor.CoGrothendieck) (s t : Γ(z.base, ⊤)) :
    let zt : N.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (A(z.base, t)).obj z.fiber⟩
    D.s zt s = (pr(F).op ⋙ R(Base)).map (K.c z t).hom.base.op (D.s z s) := by
  intro zt
  obtain ⟨e, he⟩ := normalSmallSectionScheme K ht z t
  exact congrArg ULift.up (normalSmallSchemeRes e _ he _ _ s (D.value zt s) (D.value z s))


end HodgeAtoms.Stack
