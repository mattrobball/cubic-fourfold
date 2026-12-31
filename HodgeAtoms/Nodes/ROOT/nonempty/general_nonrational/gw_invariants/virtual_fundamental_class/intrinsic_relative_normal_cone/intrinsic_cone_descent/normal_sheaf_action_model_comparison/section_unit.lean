module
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
/-- The given comparisons on sections imply the unit diagram for the lifted action. -/
theorem normalActionUnitClause {Base : Scheme.{0}}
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
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩),
        (∀ z r, HEq (D.obj pt(z,r)).fiber.fst.1.as.down (s z r).down) →
        (∀ z r, ∃ e : Q.obj (D.obj pt(z,r)) = m.functor.obj z,
          C.actedOn.inv.app pt(z,r) = eqToHom e) →
        (∀ z r, HEq ((totalStackComparison P).map (C.action.hom.app pt(z,r))) (c z r).hom) →
        normalGlobalScalarUnitMulCoherence act L n s c →
        UnitClauseFor (A := act) m.functor D (map (nativeScalarAction L)) Q
          (map (scalarSection (R := R(Base)) (P := P) true)).obj (sectionSigma true)
          (scalarEta L) C.action C.actedOn := by
  intro D Q n s c hs hd ha hu
  let T := totalStackComparison P
  let _ : T.IsEquivalence := totalStackComparison_isEquivalence P
  let A := map (nativeScalarAction L)
  let sec (b : Bool) := map (scalarSection (R := R(Base)) (P := P) b)
  constructor
  intro U y
  let z := (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor U).obj y
  let a := D.obj pt(z,1)
  let b := (sec true).obj (m.functor.obj z)
  obtain ⟨e,he⟩ := hd z 1
  obtain ⟨h1,hunit⟩ := ((normalGlobalScalarUnitMulCoherence_iff act L n s c).mp hu).1 z
  have hsc : HEq a.fiber.fst.1.as.down b.fiber.fst.1.as.down := by
    have v := hs z 1
    rw [h1] at v
    exact v
  obtain ⟨u,hq⟩ := normalNativeSectionLift (totalStackProj P) a b e hsc
  refine ⟨u, ?_, ?_⟩
  · rw [sectionSigma_apply]
    erw [Category.comp_id]
    exact hq.trans he.symm
  · apply T.map_injective
    have hcmp := (normalNativeSectionCompare L a b u.hom e hq hsc
      (C.action.hom.app pt(z,1))).trans (ha z 1)
    have aux {x y y' : P.CoGrothendieck} (f : x ⟶ y) (g : x ⟶ y')
        (j : y' = y) (h : HEq f g) : f = g ≫ eqToHom j := by
      subst y'
      simpa using eq_of_heq h
    let X := n.obj z
    let scaled (r : R(Base).obj (op X.base.base)) : P.CoGrothendieck :=
      ⟨X.base, (L.scalar X.base r).obj X.fiber⟩
    have H := aux _ _ (congrArg scaled h1) hcmp
    rw [T.map_comp, T.map_comp]
    erw [normalNativeUnitMap L (m.functor.obj z)]
    erw [H]
    apply (cancel_mono ((Pseudofunctor.CoGrothendieck.ι P X.base).map
      ((L.scalarOne X.base).hom.app X.fiber))).mp
    erw [Category.assoc, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact hunit

end HodgeAtoms.Stack
