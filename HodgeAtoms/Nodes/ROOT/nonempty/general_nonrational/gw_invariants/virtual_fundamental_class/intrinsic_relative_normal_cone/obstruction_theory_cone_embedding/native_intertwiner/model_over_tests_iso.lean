module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.clause_transport
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares_public.TotalStackScalarComparisonLaws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option backward.isDefEq.respectTransparency false in
/-- A total-stack model equipped with an action comparison over tests is naturally isomorphic over
`Scheme` to the forgetful functor on the geometric stack. -/
theorem model_over_tests_iso {Base : Scheme.{0}}
    {Y N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {πN : StackInGroupoids.Hom N Y}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck)
    (A : Cones.PointedContractingA1Action Y N πN p)
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (LP : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (ca : IntrinsicConeActionComparisonMaps A LP bc a) :
    Nonempty (a.functor ⋙ Pseudofunctor.CoGrothendieck.forget (totalStack P) ⋙ Over.forget Base ≅
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor) := by
  let RR := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let sndN := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  let prP := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
    (scalarProdSnd RR X) (totalStackProj P))
  let secP := map (scalarSection (R := RR) (X := X) (P := P) true)
  let hsec : secP ⋙ prP ≅ 𝟭 (totalStack P).CoGrothendieck :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} k => by
      change prP.map (secP.map k) ≫ 𝟙 _ = 𝟙 _ ≫ k
      rw [scalarSection_snd_map true k, Category.comp_id, Category.id_comp])
  let s := a.functor ⋙ secP ⋙ ca.domain.inverse
  let hs1 : (s ⋙ sndN) ⋙ a.functor ≅ a.functor :=
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft s ca.actedOn ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a.functor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft secP ca.domain.counitIso ≪≫
        Functor.rightUnitor _)) prP ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.functor hsec ≪≫
    Functor.rightUnitor _
  let hs2 : s ⋙ sndN ≅ 𝟭 N.toSchPseudofunctor.CoGrothendieck :=
    (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (s ⋙ sndN) a.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight hs1 a.inverse ≪≫
    a.unitIso.symm
  let U_DP := Pseudofunctor.CoGrothendieck.forget
    (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd RR X) (totalStackProj P)) ⋙
    Over.forget Base
  let U_P := Pseudofunctor.CoGrothendieck.forget (totalStack P) ⋙ Over.forget Base
  have h1 : (s ⋙ sndN) ⋙ Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor =
      s ⋙ Pseudofunctor.CoGrothendieck.forget (Cones.actionDomain Y N πN p) := rfl
  have h2 : a.functor ⋙ secP ⋙ U_DP = a.functor ⋙ U_P := rfl
  refine ⟨(?_ : Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor ≅ a.functor ⋙ U_P).symm⟩
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight hs2.symm _ ≪≫
    eqToIso h1 ≪≫
    Functor.isoWhiskerLeft s (eqToIso ca.domainOverTests.symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a.functor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft secP ca.domain.counitIso ≪≫
        Functor.rightUnitor _)) U_DP ≪≫
    Functor.associator _ _ _ ≪≫
    eqToIso h2

end HodgeAtoms.Stack
