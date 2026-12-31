module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map_comp_eq)


set_option quotPrecheck false in
local notation "RR(" B ")" => (commRingSheafUniverseLift.{1, 0, 0, 1}
  (AlgebraicGeometry.Scheme.bigStructureSheaf B)).obj

theorem normalPostProjections {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (α : Pic ⟶ Pic') :
    let A := scalarProdSnd (RR(Base)) Fbig
    let D := map (scalarDomainMorphism (R := RR(Base)) α)
    let T := map (totalStackMorphism α)
    D ⋙ map (TauCeti.Stack.twoFiberProduct.fst.{2,1,0,1} A (totalStackProj Pic')) =
      map (TauCeti.Stack.twoFiberProduct.fst.{2,1,0,1} A (totalStackProj Pic)) ∧
    D ⋙ map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} A (totalStackProj Pic')) =
      map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} A (totalStackProj Pic)) ⋙ T := by
  intro A D T
  constructor
  · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    change (f.fiber.fst ≫ 𝟙 _) ≫ 𝟙 _ = f.fiber.fst ≫ 𝟙 _
    rw [Category.comp_id]
  · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    let U := ((totalStackMorphism α).app ⟨op a.base⟩).toFunctor
    let n := ((totalStackMorphism α).naturality f.base.op.toLoc).hom.toNatTrans.app b.fiber.snd
    refine Eq.trans (b := U.map f.fiber.snd ≫ n) ?_ ?_
    · exact Category.comp_id _
    · exact congrArg (fun z => U.map z ≫ n) (Category.comp_id f.fiber.snd).symm

end HodgeAtoms.Stack
