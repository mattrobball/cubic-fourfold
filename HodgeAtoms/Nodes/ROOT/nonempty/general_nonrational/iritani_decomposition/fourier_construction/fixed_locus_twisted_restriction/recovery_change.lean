module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)


/-- Transport the recovered obstruction morphism to a common target cotangent presentation. -/
theorem bigJFixed_recovery_change
    {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (A C : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]}
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    (Θ : DerivedCategory.Q.obj D.pot.resolution ≅ complexDual ((R*(π,D.hM,D.hU)).obj
      ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K))))
    (h : bigJFixed_curve_recovery D C
      (φY ≪≫ dmCotangentIdentitySquareIso (SDM Y) (SDM S).isAlgebraicStack
        (schemeStackMap y) A C) Θ) :
    bigJFixed_curve_recovery D A φY Θ := by
  obtain ⟨hbc,hχ,hrec⟩ := (bigJFixed_curve_recovery_iff ..).mp h
  refine (bigJFixed_curve_recovery_iff ..).mpr ?_
  intro Q c₀ V
  refine ⟨hbc,hχ,?_⟩
  have tr := dmStackDerivedPullback_map_identitySquareIso_comp (SDM Y) D.hU
    (SDM S).isAlgebraicStack D.hC (schemeStackMap y) ρ D.F D.h D.eF A C Q
  refine hrec.trans ?_
  erw [Iso.trans_hom,Functor.map_comp,Category.assoc,← Category.assoc _ _ (@inv _ _ _ _ c₀ hbc),tr]

end HodgeAtoms.Stack
