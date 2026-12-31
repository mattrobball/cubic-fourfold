module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

seal inducedEtaleRingedToposMorphism in
/-- A scheme map admits a comparison point between the identity charts. -/
theorem bigJFixed_identity_point {U' U : Scheme.{0}} (h : U' ⟶ U) :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap h)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U'))
    Nonempty ((g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack U).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (IdAt U)))).obj.obj (op (IdAt U'))) := by
  intro g
  let A := OpenAt U ⊤
  have hsub : ∀ (C : Scheme.{0}ᵒᵖ) (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  let l : A ⟶ (IdAt U) := EtaleSiteHom.ofComponents (U := A) (V := IdAt U)
    ⟨homOfStrongTrans A.v⟩ (fun C x => by
      have e := homOfStrongTrans_app A.v C x
      exact ⟨homOfEq _ e, homOfEq _ e.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩)
    (fun _ _ => (hsub _ _ _).elim _ _)
  let p := (exists_chartPullbackPoint h ⊤).choose
  let m := (bigJFixed_open_terminal U').some.from (IdAt U')
  let F := (presheafToSheaf (etaleTopology (schemeStack U).toSchPseudofunctor) (Type 1)) ⋙ g.geometric.L
  exact ⟨(F.map (yoneda.map l)).hom.app _ ((F.obj (yoneda.obj A)).obj.map m.op p)⟩

end HodgeAtoms
