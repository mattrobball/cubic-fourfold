module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_objects

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)
set_option quotPrecheck false
set_option hygiene false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj
set_option hygiene false in
local notation "NT" => totalStackComparison P
set_option hygiene false in
local notation "NQ" => Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd RR F) (totalStackProj P))
set_option hygiene false in
local notation "NA" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)
set_option hygiene false in
local notation "sec(" b ")" => Pseudofunctor.CoGrothendieck.map (scalarSection (R := RR) (P := P) b)
set_option hygiene false in
local notation "val(" a ")" => (RR).map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose

open Pseudofunctor.CoGrothendieck (map ι)
open MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Specialize the zero pasting at an abstract native comparison point: the scalar is
the zero section and the flattened zero arrow is the Picard zero constraint. -/
theorem chartNativeZeroAtZero {i j : (totalStack P).CoGrothendieck}
    (a : ScalarActionComparisonAt NQ NA i j)
    {k l : (totalStack P).CoGrothendieck}
    (g : j ⟶ k) (u : k ⟶ l)
    (v : l ⟶ (map (scalarZeroSection L)).obj ((map (totalStackProj P)).obj i))
    (f : a.point ⟶ (sec(false)).obj i) (hp : (NQ).map f = a.projection.inv)
    (ha : a.action.hom ≫ (NA).map f ≫ scalarZeta L i = g ≫ u ≫ v) :
    let x := (NT).obj i
    let scaled (r : (RR).obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∃ h : val(a) = 0,
      cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫
        (ι P x.base).map ((L.scalarZero x.base).hom.app x.fiber) =
      (NT).map g ≫ (NT).map u ≫ (NT).map v := by
  intro x scaled
  have e : scaled 0 = (NT).obj ((NA).obj ((sec(false)).obj i)) :=
    (normalNativeScaledObject L ((sec(false)).obj i) x 0 rfl HEq.rfl).2.symm
  refine chartNativeZeroAt L a false g u v f hp (scalarZeta L i) ha 0 ?_
    ((ι P x.base).map ((L.scalarZero x.base).hom.app x.fiber)) e ?_
  · rfl
  · exact heq_of_eq (normalNativeZeroMap L i)

set_option backward.isDefEq.respectTransparency false in
/-- The zero clause becomes the zero equation with the prescribed projection isomorphism. -/
theorem chartNativeZeroClause (hu : intrinsicConeScalarUnitZeroComparison ca)
    (z : Z.toSchPseudofunctor.CoGrothendieck) :
    let a := intrinsicConeActionCompareAt ca z.base 0 z.fiber
    let n := M.functor ⋙ totalStackComparison P
    let x := n.obj z
    let scaled (r : (RR).obj (op x.base.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    let R := map (scalarZeroSection L) ⋙ totalStackComparison P
    ∃ h : val(a) = 0,
      cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫
        (ι P x.base).map ((L.scalarZero x.base).hom.app x.fiber) =
      n.map ((ι Z.toSchPseudofunctor z.base).map ((A.zeroIso z.base).hom.app z.fiber)) ≫
        (NT).map (ca.zero.hom.app ((map π).obj z)) ≫ R.map (ca.projection.hom.app z) := by
  rw [intrinsicConeActionCompareAt_eq]
  intro a n x scaled R
  obtain ⟨f, hp, ha⟩ := hu.zero.out z.base z.fiber
  rw [sectionSigma_apply] at hp
  erw [Category.comp_id] at hp
  refine chartNativeZeroAtZero a
    (M.functor.map ((ι Z.toSchPseudofunctor z.base).map ((A.zeroIso z.base).hom.app z.fiber)))
    (ca.zero.hom.app ((map π).obj z)) ((map (scalarZeroSection L)).map (ca.projection.hom.app z))
    f.hom hp ?_
  convert ha using 2 <;> rfl

end HodgeAtoms.Stack
