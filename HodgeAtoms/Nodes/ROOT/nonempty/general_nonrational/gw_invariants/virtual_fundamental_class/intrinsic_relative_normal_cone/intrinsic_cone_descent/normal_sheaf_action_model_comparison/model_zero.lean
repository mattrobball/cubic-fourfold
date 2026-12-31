module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.zero_coherence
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
/-- At a given geometric point the global zero equation lifts for any pair of arrows realizing its flattened comparisons. -/
theorem normalModelZeroSection {Base : Scheme.{0}}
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
    (a : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck) :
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
        normalGlobalScalarCoherence act L n s c z0 →
        ∀ (z : N.toSchPseudofunctor.CoGrothendieck)
          (e : Q.obj a = m.functor.obj z)
          (f : m.functor.obj ⟨z.base, (act.m z.base 0).obj z.fiber⟩ ⟶ (map (nativeScalarAction L)).obj a)
          (q : m.functor.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ⟶
            (map (scalarZeroSection L)).obj ((map (totalStackProj P)).obj (m.functor.obj z))),
          HEq a.fiber.fst.1.as.down (s z 0).down →
          HEq ((totalStackComparison P).map f) (c z 0).hom →
          HEq (z0 z).hom ((totalStackComparison P).map q) →
          ∃ u : a ≅ (map (scalarSection (R := R(Base)) (P := P) false)).obj (m.functor.obj z),
            Q.map u.hom = eqToHom e ∧
            f ≫ (map (nativeScalarAction L)).map u.hom ≫ scalarZeta L (m.functor.obj z) =
              m.functor.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map
                ((act.zeroIso z.base).hom.app z.fiber)) ≫ q := by
  intro Q n s c z0 hc z e f q hs ha hz
  let h := normalZeroCoherenceAt act L m s c z0 hc z
  exact normalNativeZeroSection L (m.functor.obj z)
    (m.functor.obj ⟨z.base, (act.m z.base 0).obj z.fiber⟩)
    (m.functor.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
      ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩)
    a e f (m.functor.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor z.base).map
      ((act.zeroIso z.base).hom.app z.fiber))) q
    (s z 0) h.choose (c z 0).hom (z0 z).hom hs ha hz h.choose_spec

end HodgeAtoms.Stack
