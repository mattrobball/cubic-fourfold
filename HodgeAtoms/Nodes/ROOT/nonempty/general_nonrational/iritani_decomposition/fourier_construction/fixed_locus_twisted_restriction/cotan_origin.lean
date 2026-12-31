module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_sum
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The empty power is its own binary product by identical projections,
so its cotangent object vanishes. -/
theorem bigJFixed_cotan_origin (Y : Over SC)
    (P : RelativeDmCotangentPresentation (sm (schemePower Y 0).hom)) :
    IsZero (P.cotangentObject (dm (schemePower Y 0).left) bas) := by
  let p := (schemePower Y 0).hom
  have hp : IsIso p := bigJFixed_power_zero Y
  have h : IsPullback (𝟙 (schemePower Y 0).left) (𝟙 _) p p := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rfl)
      (fun c => c.fst) (fun c => Category.comp_id _) ?_ ?_)
    · intro c
      rw [Category.comp_id]
      exact (cancel_mono p).mp c.condition
    · intro c m h _
      exact (Category.comp_id m).symm.trans h
  obtain ⟨e⟩ := bigJFixed_cotan_cell (𝟙 _) p p (Category.id_comp _)
  exact bigJFixed_cotan_null _ (bigJFixed_cotan_binary _ _ p p p (Category.id_comp _)
    (Category.id_comp _) h e e P P P)

end HodgeAtoms
