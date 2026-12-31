module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LeftDualPerfectLocal
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack Functor.Monoidal
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "DMs" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "QuotAt" t:arg => Ideal.Quotient.mk (Ideal.span ({t} : Set _))
local notation "DivAt" t:arg => Spec (.of (_ ⧸ Ideal.span ({t} : Set _)))
local notation "IncAt" t:arg => Spec.map (CommRingCat.ofHom (QuotAt t))
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
local notation "HAt" X:arg => DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)
variable {R' : Type} [CommRing R'] (t' : R') (W : Scheme.{0}) (l' : W ⟶ DivAt t')
local notation "hW₀" => DMs W
local notation "hU₁" => DMs (DivAt t')
local notation "hP₁" => (DMs (Spec (.of R'))).isAlgebraicStack
local notation "j₁" => (show Sch W ⟶ Sch (Spec (.of R')) from schemeStackMap (l' ≫ IncAt t'))
local notation "i₁" => (show Sch (DivAt t') ⟶ Sch (Spec (.of R')) from schemeStackMap (IncAt t'))
local notation "lW" => (show Sch W ⟶ Sch (DivAt t') from schemeStackMap l')
local notation "HW" => HAt (schemeStack W)
local notation "ga" => inducedEtaleRingedToposMorphism lW hU₁ hW₀

/-- A chart étale over a principal parameter divisor has relative
cotangent concentrated in degrees at most minus one. -/
theorem bigJFixed_loop_bound (ht' : IsSMulRegular R' t') (hl' : Etale l')
    (J : RelativeDmCotangentPresentation j₁) :
    (J.cotangentObject hW₀ hP₁).IsLE (-1) := by
  obtain ⟨p⟩ := (hP₁).nonempty_smoothAtlas
  let I : RelativeDmCotangentPresentation i₁ := RelativeDmCotangentPresentation.ofSmoothAtlas hU₁ hP₁ p
  obtain ⟨a⟩ := bigJFixed_principal_data t' ht' I
  let ξ : lW ≫ i₁ ≅ j₁ ≫ 𝟙 (Sch (Spec (.of R'))) :=
    eqToIso (schemeStackMap_comp_eq l' (IncAt t')).symm ≪≫ (Bicategory.rightUnitor j₁).symm
  have hD := verticalEtaleDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ lW (𝟙 _)
    (schemeStackMap_representableEtale l')
    (isRepresentableWith_strongTrans_id (U := Spec (.of R')) (P := @Etale) (fun _ => inferInstance))
    ξ I (RelativeDmCotangentPresentation.ofSmoothAtlas hW₀ hP₁ p) J
  exact Stacks.DerivedCategory.isLE_of_iso'
    (@asIso _ _ _ _ (RelativeDmCotangentDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ lW (𝟙 _) ξ I J).val hD) (-1)
    ((dmStackDerivedPullback_isTriangulated_isLE lW hU₁ hW₀).2 (-1) _
      (isLE_of_conormalTruncation a.closed))

end HodgeAtoms
