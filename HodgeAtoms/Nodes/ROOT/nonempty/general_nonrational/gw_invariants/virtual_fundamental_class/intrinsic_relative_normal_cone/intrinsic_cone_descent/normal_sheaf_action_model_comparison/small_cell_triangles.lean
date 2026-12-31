module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_equations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_vertical
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence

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
/-- The unit and multiplication isomorphisms satisfying the linear comparison equations obey both unit triangles. -/
theorem normalSmallTriangles
    (K : NormalScalarSections D)
    (hE : E.FullyFaithful)
    (ht : E ⋙ pr(F) ⋙ Over.forget Base = pr(X.toSchPseudofunctor))
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(T, 1))
    (hu : normalSmallUnitEquation (π := π) (b := b) (α := D.α) L nM
        (fun z r => D.s z r) (fun z r => K.c z r) u)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(T, s * t) ≅ A(T, t) ⋙ A(T, s))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := D.α) L nM
        (fun z r => D.s z r) (fun z r => K.c z r) a) :
    coherentUnitTriangleOuter X N π b D.α u a ∧ coherentUnitTriangleInner X N π b D.α u a := by
  have hTC : (totalStackComparison P).Faithful :=
    (totalStackComparison_isEquivalence P).faithful
  have hNM : (nM).Faithful := @Functor.Faithful.comp _ _ _ _ _ _ m.functor (totalStackComparison P)
    inferInstance hTC
  refine ⟨normalSmallOuterTriangle_of_eq (π := π) (b := b) (α := D.α) L nM hNM
      (fun z r => D.s z r) (fun z r => K.c z r) u hu a ha,
    normalSmallInnerTriangle_of_eq (π := π) (b := b) (α := D.α) L nM hNM
      (fun z r => D.s z r) (fun z r => K.c z r) u hu a ha ?_⟩
  intro T s z
  let uinv : (A(T, 1)).obj z ⟶ z := (u T).inv.app z
  refine ⟨D.res ((ι N.toSchPseudofunctor T).map uinv) s, ?_⟩
  have hn := K.natural ((ι N.toSchPseudofunctor T).map uinv) s
  rw [normalSmallTriangles_vertical π b D.α T s uinv] at hn
  exact hn

end HodgeAtoms.Stack
