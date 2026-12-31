module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_natural

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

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
/-- The linear zero cell lifts to a zero isomorphism over the base, compatible with restriction and the specified zero comparison. -/
theorem normalSmallZeroIso
    (K : NormalScalarSections D)
    (hE : E.FullyFaithful)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor)) :
    ∃ o : ∀ T : Scheme.{0}, A(T, 0) ≅
      (π.app ⟨op T⟩).toFunctor ⋙ (D.z.app ⟨op T⟩).toFunctor,
      coherentZeroOver X N π b D.z D.zOver D.α D.over o ∧
      coherentZeroRestrict X N π b D.z D.α o
        (fun f s => scalarSectionRestrictionIso X N π b f s) ∧
      (∀ z : N.toSchPseudofunctor.CoGrothendieck,
    let y := (nM).obj z
    letI := L.monoidal y.base
    let IN := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base
    let IP := Pseudofunctor.CoGrothendieck.ι P y.base
    let scaled (a : (pr(F).op ⋙ R(Base)).obj (op y.base)) : P.CoGrothendieck :=
      ⟨y.base, (L.scalar y.base a).obj y.fiber⟩
    ∃ h0 : D.s z 0 = 0,
      (K.c z 0).hom ≫ eqToHom (congrArg scaled h0) ≫
          IP.map ((L.scalarZero y.base).hom.app y.fiber) =
        (nM).map (IN.map ((o z.base).hom.app z.fiber)) ≫
          (K.z0 z).hom) := by
  clear ht
  obtain ⟨o, hb, hp, ho⟩ := normalSmallZeroArrows K hE
  obtain ⟨i, hi, hg⟩ := normalSmallZeroFibre π b D.z D.α o hb (normalSmallZeroNatural K o ho)
  refine ⟨i, ?_, hi, ?_⟩
  · intro T z
    apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := X.toSchPseudofunctor) T).map_injective
    rw [Functor.map_comp, ← coGrothendieck_map_ι_map, hg]
    exact hp ⟨T, z⟩
  · intro z
    refine ⟨map_zero (D.s z), ?_⟩
    have hw := ho z
    rw [← hg z.base z.fiber] at hw
    exact hw

end HodgeAtoms.Stack
