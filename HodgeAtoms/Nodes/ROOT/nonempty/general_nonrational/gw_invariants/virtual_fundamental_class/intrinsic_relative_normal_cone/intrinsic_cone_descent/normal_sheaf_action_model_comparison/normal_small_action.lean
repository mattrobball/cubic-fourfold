module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_triangles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_action_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_action_unit_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_section_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_zero_base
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

open Pseudofunctor.CoGrothendieck (map)

set_option backward.isDefEq.respectTransparency false in
structure NormalProjectedSections (act : PointedContractingA1Action X N π b) : Prop where
  witnesses :
      let n := m.functor ⋙ totalStackComparison P
      ∃ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) ∧
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) ∧
        normalGlobalScalarCoherence act L n s c z0 ∧
        normalGlobalScalarUnitMulCoherence act L n s c ∧
        ∃ hn : n ⋙ pr(P) = map π ⋙ E,
          (∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
            (c z r).hom.base ≫ (eqToIso hn).hom.app z =
              (eqToIso hn).hom.app ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≫
              E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor z.base).map
                (scalarOverAt π b act.action act.action_over z.base r z.fiber))) ∧
          (∀ z, (z0 z).hom.base ≫ (eqToIso hn).hom.app z =
            (eqToIso hn).hom.app ((map act.zeroSection).obj ((map π).obj z)) ≫
              E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor z.base).map
                ((act.zeroSection_over.hom.as.app ⟨op z.base⟩).toNatTrans.app
                  ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber))))

set_option backward.isDefEq.respectTransparency false in
theorem normalSmallAction_projected
    (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    ∃ act : PointedContractingA1Action X N π b,
      NormalProjectedSections π b L E m h act := by
  obtain ⟨D⟩ := normalSmallActionDiagram π b L E m h hE ht
  obtain ⟨K⟩ := normalSmallSections D
  obtain ⟨u, uo, ur, hu⟩ := normalSmallUnitIso K hE ht
  obtain ⟨o, oo, or', ho⟩ := normalSmallZeroIso K hE ht
  obtain ⟨a, ao, ar, ha⟩ := normalSmallMulIso K hE ht
  obtain ⟨outer, inner⟩ := normalSmallTriangles K hE ht u hu a ha
  have pent := normalSmallPentagon K hE ht a ha
  have H : coherentComparisons X N π b D.z D.zOver D.α D.over u o a
      (fun f s => scalarSectionRestrictionIso X N π b f s) :=
    ⟨uo, oo, ao, outer, inner, pent,
      fun f s z => scalarSectionRestrictionIso_hom_snd X N π b f s z, ur, or', ar⟩
  let act : PointedContractingA1Action X N π b :=
    { zeroSection := D.z
      zeroSection_over := D.zOver
      action := D.α
      action_over := D.over
      unitIso := u
      zeroIso := o
      assocIso := a
      restrictSection := fun f s => scalarSectionRestrictionIso X N π b f s
      coherence := H }
  exact ⟨act, ⟨⟨fun z r => D.s z r, K.c, K.z0, D.zero, D.value,
    fun z => heq_of_eq (K.zeroSpec z), normalSmallActionLaws K u o ho a H,
    normalSmallActionUnitMul (π := π) (b := b) (α := D.α) (δ := D.z) (hδ := D.zOver)
      (hα := D.over) L (m.functor ⋙ totalStackComparison P) (fun z r => D.s z r)
      (fun z r => K.c z r) u hu o a ha H, D.hn, normalSmallSectionBase K, normalSmallZeroBase K⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A linear total model over tests induces a pointed scalar action with the
same scalar and zero comparisons on all test objects. -/
theorem normalSmallAction
    (hE : E.FullyFaithful)
    (ht : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    ∃ act : PointedContractingA1Action X N π b,
      let n := m.functor ⋙ totalStackComparison P
      ∃ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) ∧
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) ∧
        normalGlobalScalarCoherence act L n s c z0 ∧
        normalGlobalScalarUnitMulCoherence act L n s c := by
  obtain ⟨act, H⟩ := normalSmallAction_projected π b L E m h hE ht
  obtain ⟨s,c,z,zero,v,hz,hc,hm,_⟩ := H.witnesses
  exact ⟨act,s,c,z,zero,v,hz,hc,hm⟩

end HodgeAtoms.Stack
