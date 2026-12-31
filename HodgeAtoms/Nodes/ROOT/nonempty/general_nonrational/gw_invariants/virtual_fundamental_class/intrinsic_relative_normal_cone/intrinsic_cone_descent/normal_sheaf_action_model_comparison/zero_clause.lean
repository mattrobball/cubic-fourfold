module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.zero_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.model_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_lemmas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
set_option hygiene false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π p (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π p).CoGrothendieck)
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map forget)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The given comparisons on sections imply the zero diagram for the lifted action. -/
theorem normalActionZeroClause {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    (C : IntrinsicConeActionComparisonMaps act L E m) :
    let D := C.domain.functor
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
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
              (L.monoidal y.base).toMonoidalCategoryStruct⟩),
        (∀ z r, HEq (D.obj pt(z,r)).fiber.fst.1.as.down (s z r).down) →
        (∀ z r, ∃ e : Q.obj (D.obj pt(z,r)) = m.functor.obj z,
          C.actedOn.inv.app pt(z,r) = eqToHom e) →
        (∀ z r, HEq ((totalStackComparison P).map (C.action.hom.app pt(z,r))) (c z r).hom) →
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (C.zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map (C.projection.hom.app z)))) →
        normalGlobalScalarCoherence act L n s c z0 →
        ZeroClauseFor (A := act) m.functor D (map (nativeScalarAction L)) Q
          (map (scalarSection (R := R(Base)) (P := P) false)).obj (sectionSigma false)
          E (map (scalarZeroSection L)) (map (totalStackProj P)) (scalarZeta L)
          C.action C.actedOn C.zero C.projection := by
  intro D Q n s c z0 hs hd ha hz hc
  apply normalZeroClauseForOf
  intro z a f g
  obtain ⟨e,he⟩ := hd z 0
  have W := normalModelZeroSection act L m a s c z0 hc z e f g
    (hs z 0) (ha z 0) (hz z)
  refine Exists.elim W ?_
  intro u hu
  refine ⟨u, ?_, hu.2⟩
  rw [sectionSigma_apply]
  exact hu.1.trans (he.symm.trans (Category.comp_id _).symm)

end HodgeAtoms.Stack
