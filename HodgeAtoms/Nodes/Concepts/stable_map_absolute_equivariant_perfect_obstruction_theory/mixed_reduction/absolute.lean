module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_distinguished
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_cohomology
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.homology_neg_one
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- Reindex the distinguished absolute square along a two-term marking.
Its two projections are jointly monic in cohomology. -/
theorem markedAbsoluteSquare
    {X B : StackInGroupoids.{0}} {S₀ : Scheme.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B (schemeStack S₀))
    (f : StackInGroupoids.Hom X (schemeStack S₀)) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (rel : RelativePerfectObstructionTheory g hX hB)
    (pF : RelativeDmCotangentPresentation f)
    (trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF))
    (abs : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    {dim : ℤ} (hsm : SmoothAlgebraicStackOfDimension (⟨B, h⟩ : StackOver S₀) dim)
    (P : RelativePerfectObstructionTheory f hX hS)
    (j : DerivedCategory.Q.obj P.resolution ≅ abs.homotopyFiber.fiber)
    (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS =
      pF.cotangentObject hX hS) :
    let i := j.hom ≫ abs.homotopyFiber.inclusion
    let u := j.hom ≫ abs.morphism ≫ eqToHom et
    let r := eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
    ∃ δ : rel.presentation.cotangentObject hX hB ⟶ (DerivedCategory.Q.obj P.resolution)⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism (-r)) δ ∈
        distTriang (DerivedCategory (DifferentialStackModules X)) ∧
      ∀ n : ℤ, Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).map (biprod.lift i u)) := by
  subst f
  obtain ⟨_, hSm, _⟩ := hsm
  have hGE : trans.pullback.IsGE 0 := by
    rw [trans.pullback_eq]
    with_reducible exact (smoothRelativeCotangentPullbackToDm_isGE_zero g h hX hB hS hSm
      rel.presentation _ _ _ trans.atlasLift)
  have hz : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj (trans.pullback⟦(1 : ℤ)⟧)) := by
    have := hGE
    have : (trans.pullback⟦(1 : ℤ)⟧).IsGE (-1) :=
      CategoryTheory.Triangulated.TStructure.isGE_shift DerivedCategory.TStructure.t
        trans.pullback 0 1 (-1) (by norm_num)
    exact DerivedCategory.isZero_of_isGE _ (-1) (-2) (by norm_num)
  have : P.resolution.IsStrictlyGE (-1) := P.boundedBelow
  have : P.resolution.IsStrictlyLE 0 := P.boundedAbove
  have hQGE : (DerivedCategory.Q.obj P.resolution).IsGE (-1) :=
    (DerivedCategory.isGE_Q_obj_iff P.resolution (-1)).2 inferInstance
  have hQLE : (DerivedCategory.Q.obj P.resolution).IsLE 0 :=
    (DerivedCategory.isLE_Q_obj_iff P.resolution 0).2 inferInstance
  have hkP : ∀ n : ℤ, n ≠ -1 → n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj P.resolution)) := by
    intro n hn1 hn0
    by_cases hn : n < -1
    · have := hQGE
      exact DerivedCategory.isZero_of_isGE _ (-1) n hn
    · have := hQLE
      exact DerivedCategory.isZero_of_isLE _ 0 n (by omega)
  have hk : ∀ n : ℤ, n ≠ -1 → n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor _ n).obj abs.homotopyFiber.fiber) :=
    fun n hn1 hn0 => (hkP n hn1 hn0).of_iso ((DerivedCategory.homologyFunctor _ n).mapIso j.symm)
  obtain ⟨d, hd⟩ := Stack.distinguishedSquare_of_absolute g h _ rfl
    hX hB hS rel pF trans abs hz hk
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let r := relativeDmCotangentChangeBaseMap h _ trans.chartComparison hX hB hS
  have hr : Triangle.mk trans.first r trans.transitivity ∈
      distTriang (DerivedCategory (DifferentialStackModules X)) := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have H := trans.distinguished
    rw [trans.middle_eq, trans.boundary_eq] at H
    exact H
  refine ⟨d ≫ (shiftFunctor _ (1 : ℤ)).map j.inv, ?_⟩
  have ht : Triangle.mk (biprod.lift (j.hom ≫ abs.homotopyFiber.inclusion)
      (j.hom ≫ abs.morphism)) (biprod.desc rel.morphism (-r))
      (d ≫ (shiftFunctor _ (1 : ℤ)).map j.inv) ∈
      distTriang (DerivedCategory (DifferentialStackModules X)) := by
    refine isomorphic_distinguished _ hd _ ?_
    refine Triangle.isoMk _ _ j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · apply biprod.hom_ext <;> simp
    · simp [r]
    · simp
  exact ⟨ht, stableMapFibreCohomology _ _ _ _ _ ht _ _ hr
    (DerivedCategory.isZero_of_isGE trans.pullback 0 (-1) (by norm_num)) rel.epiHMinus1 hkP⟩

end HodgeAtoms
