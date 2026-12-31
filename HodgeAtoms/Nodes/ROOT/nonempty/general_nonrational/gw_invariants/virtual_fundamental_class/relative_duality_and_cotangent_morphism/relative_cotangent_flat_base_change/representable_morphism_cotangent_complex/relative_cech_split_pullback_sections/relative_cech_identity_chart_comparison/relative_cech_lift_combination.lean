module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

set_option quotPrecheck false in
local notation "D" => strictifyRepresentedDiagram
  (relativeCechDiagram f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
local notation "Tot" => SimplicialSpaceEtaleSite D
local notation "Et" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Lift" => relativeCechEtaleLift hS f hf a
local notation "P" => relativeCechEtalePullbackRepresentable hS f hf a

local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "RTot" => SimplicialSpaceEtaleSite.structureSheaf D
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "K" => SimplicialSpaceEtaleSite.topology D
local notation "ιL" => relativeCechLiftIdentification hS f hf a hX
local notation "post" => relativeCechEtaleLiftPostcompose hS f hf a hX
variable (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
set_option quotPrecheck false in
local notation "N" => (modulePullback O RTot ε).obj M

/-- Finite linear combination of adjunction sections at one lift, with coefficients
pulled back from an auxiliary space. -/
@[blueprint "relative_cech_lift_combination"]
noncomputable def relativeCechLiftCombination {A : Spaces.AlgSpace.{u}}
    {V : Et} {U : Tot} {m : ℕ} (x : Fin m → M.val.obj (op V))
    (l : Fin m → globalFunctions A.obj) (t : U.obj.left ⟶ A) (p : Lift U V) :
    (N).val.obj (op U) :=
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
  let B := (SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
  let μ := (modulePullbackDirectImageAdjunction O RTot ε).unit.app M
  let η := F.map μ ≫ eqToHom (Functor.congr_obj
    (moduleDirectImage_comp_underlying (R := O) (S := RTot) ε) N)
  let tr := (((ε).geometric.adj.homEquiv
    ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) B).trans
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv
      (yoneda.obj V) ((ε).geometric.R.obj B)).trans yonedaEquiv)).symm
  ∑ i : Fin m,
    (show (ringCatSheaf RTot).obj.obj (op U) from
      (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
        commRingUniverseLift.{0, u + 1})).app (op U) (ULift.up (globalFunctionsMap t.hom (l i)))) •
    (show (N).val.obj (op U) from
      ((ιL V).inv ≫ (tr (η.hom.app (op V) (x i))).hom).app (op U) p)

theorem relativeCechLiftCombination_eq {A : Spaces.AlgSpace.{u}}
    {V : Et} {U : Tot} {m : ℕ} (x : Fin m → M.val.obj (op V))
    (l : Fin m → globalFunctions A.obj) (t : U.obj.left ⟶ A) (p : Lift U V) :
    relativeCechLiftCombination hS f hf a hX M x l t p =
    (let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
     let B := (SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
       sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
     let μ := (modulePullbackDirectImageAdjunction O RTot ε).unit.app M
     let η := F.map μ ≫ eqToHom (Functor.congr_obj
       (moduleDirectImage_comp_underlying (R := O) (S := RTot) ε) N)
     let tr := (((ε).geometric.adj.homEquiv
       ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) B).trans
       (((sheafificationAdjunction J (Type (u + 1))).homEquiv
         (yoneda.obj V) ((ε).geometric.R.obj B)).trans yonedaEquiv)).symm
     ∑ i : Fin m,
       (show (ringCatSheaf RTot).obj.obj (op U) from
         (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
           commRingUniverseLift.{0, u + 1})).app (op U) (ULift.up (globalFunctionsMap t.hom (l i)))) •
       (show (N).val.obj (op U) from
         ((ιL V).inv ≫ (tr (η.hom.app (op V) (x i))).hom).app (op U) p)) := by
  rw [relativeCechLiftCombination]

end HodgeAtoms.Stack
