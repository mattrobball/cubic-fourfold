module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "Cmp" d:arg p:arg =>
  @CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type 1) _
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1

private theorem bigJFixed_iso_chain {C : Type*} [Category* C] {X Y Z P Q R : C}
    (a : X ≅ P) (b : Y ≅ Q) (c : Z ≅ R) (x : P = Q) (y : Q = R) (z : P = R) :
    (a ≪≫ eqToIso x ≪≫ b.symm) ≪≫ (b ≪≫ eqToIso y ≪≫ c.symm) =
      a ≪≫ eqToIso z ≪≫ c.symm := by
  subst Q R
  apply CategoryTheory.Iso.ext
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The canonical total cells of three factorizations of one map of
Čech nerves compose, including their pushforward comparisons. -/
theorem bigJFixed_chart_cells
    {X Y Z W V : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{0}}
    (a : X ⟶ Y) (b : Y ⟶ V) (c : X ⟶ Z) (d : Z ⟶ V) (f : X ⟶ W) (g : W ⟶ V)
    (i : RingedToposMorphism.Iso ((Ringed b).comp (Ringed a)) ((Ringed d).comp (Ringed c)))
    (j : RingedToposMorphism.Iso ((Ringed d).comp (Ringed c)) ((Ringed g).comp (Ringed f)))
    (k : RingedToposMorphism.Iso ((Ringed b).comp (Ringed a)) ((Ringed g).comp (Ringed f)))
    (x : a ≫ b = c ≫ d) (y : c ≫ d = f ≫ g) (z : a ≫ b = f ≫ g)
    (hi : i.toGeometricIso.beta = Cmp b a ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) x) ≪≫ (Cmp d c).symm)
    (hj : j.toGeometricIso.beta = Cmp d c ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) y) ≪≫ (Cmp g f).symm)
    (hk : k.toGeometricIso.beta = Cmp b a ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) z) ≪≫ (Cmp g f).symm) :
    i.trans j = k := by
  have e : (i.trans j).toGeometricIso.beta = k.toGeometricIso.beta := by
    rw [ringedIso_trans_beta, hi, hj, hk]
    exact bigJFixed_iso_chain _ _ _ _ _ _
  apply ringedIso_eq_of_beta_hom
  intro U
  rw [e]

end HodgeAtoms
