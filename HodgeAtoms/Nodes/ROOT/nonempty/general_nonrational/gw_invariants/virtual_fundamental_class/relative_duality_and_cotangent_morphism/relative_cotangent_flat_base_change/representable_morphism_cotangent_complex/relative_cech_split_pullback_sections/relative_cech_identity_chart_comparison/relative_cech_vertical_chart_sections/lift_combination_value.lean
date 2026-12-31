module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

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
local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "RTot" => SimplicialSpaceEtaleSite.structureSheaf D
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "K" => SimplicialSpaceEtaleSite.topology D
local notation "ιL" => relativeCechLiftIdentification hS f hf a hX
variable (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
set_option quotPrecheck false in
local notation "N" => (Sheaf.modulePullback O RTot ε).obj M
local notation "lin" => relativeCechLiftCombination hS f hf a hX M

/-- The section of the total pullback at a lift, given by the adjunction, is the value of the
pulled-back section at the point of the lift. -/
theorem relativeCechLiftSection_eq_pointValue (V : Et) (U : Tot) (p : Lift U V)
    (x : M.val.obj (op V)) :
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
     (show (N).val.obj (op U) from
       ((ιL V).inv ≫ (tr (η.hom.app (op V) x)).hom).app (op U) p)) =
      modulePullbackPointValue ε M ((ιL V).inv.app (op U) p) x := by
  rw [← genEval_unit_eq_pointValue, genEval_apply]
  rfl

/-- A finite linear combination of pulled-back sections, written with their values at a point. -/
theorem relativeCechLiftCombination_eq_pointValue {U : Tot} {V : Et} {A : Spaces.AlgSpace.{u}} {m : ℕ}
    (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions A.obj)
    (t : U.obj.left ⟶ A) (q : Lift U V) :
    lin x l t q = ∑ i, (show (ringCatSheaf RTot).obj.obj (op U) from
        (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app (op U)
            (ULift.up (globalFunctionsMap t.hom (l i)))) •
      modulePullbackPointValue ε M ((ιL V).inv.app (op U) q) (x i) := by
  refine (relativeCechLiftCombination_eq hS f hf a hX M x l t q).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (_ • ·) ?_
  have h := relativeCechLiftSection_eq_pointValue hS f hf a hX M V U q (x i)
  dsimp only at h ⊢
  convert h using 1


end HodgeAtoms.Stack
