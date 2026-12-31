module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.zariski_mate_of_native

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.localize_triangle

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.SchemeEtaleZariski

universe u

open HodgeAtoms.Stack CategoryTheory.Sheaf

attribute [local instance] _root_.Child1
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "V[" X "]" => (schemeULiftModuleEquiv X).functor.mapDerivedCategory
local notation "D[" m "]" => Stacks.Duality.derivedPullback (schemeULiftMap m)
local notation "C[" a "," b "]" => Stacks.Duality.derivedPullbackCompIso (schemeULiftMap a) (schemeULiftMap b)

/-- To identify the inverse comparison on arbitrary complexes it suffices to
compute the forward comparison on flat-term K-flat representatives. -/
theorem zariskiULiftPullbackIso_comp_of_flat
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (hf : ∀ (P : CochainComplex (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) ℤ),
      P.IsKFlat → (∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} C).1 (P.X n)) →
      let K := DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P)
      C[a,b].hom.app (V[C].obj K) ≫
        eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
          (Stacks.Duality.derivedPullback m).obj (V[C].obj K)) (schemeULiftMap_comp a b).symm) ≫
        (zariskiULiftPullbackIso (a ≫ b)).hom.app K ≫
        V[A].map ((liftedZariskiTriangle a b _ rfl).hom.app K) =
      D[a].map ((zariskiULiftPullbackIso b).hom.app K) ≫
        (zariskiULiftPullbackIso a).hom.app ((ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).obj K))
    (r : A ⟶ C) (w : a ≫ b = r) (K : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1))) :
      V[A].map ((liftedZariskiTriangle a b r w).inv.app K) ≫
          (zariskiULiftPullbackIso r).inv.app K =
        (zariskiULiftPullbackIso a).inv.app ((ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).obj K) ≫
          D[a].map ((zariskiULiftPullbackIso b).inv.app K) ≫
          C[a,b].hom.app (V[C].obj K) ≫
          eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
            (Stacks.Duality.derivedPullback m).obj (V[C].obj K))
            ((schemeULiftMap_comp a b).symm.trans (congrArg schemeULiftMap w))) := by
  subst r
  let t := liftedZariskiTriangle a b _ rfl
  let e := congrArg (fun m : schemeULift A ⟶ schemeULift C =>
    Stacks.Duality.derivedPullback m) (schemeULiftMap_comp a b).symm
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
  have : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  exact localizePullbackTriangle data.functor data.weakEquivalences V[C] V[B] V[A] t C[a,b] e
    (zariskiULiftPullbackIso b) (zariskiULiftPullbackIso a) (zariskiULiftPullbackIso (a ≫ b))
    (fun P => hf P.obj P.property.1 P.property.2) K

end HodgeAtoms.SchemeEtaleZariski
