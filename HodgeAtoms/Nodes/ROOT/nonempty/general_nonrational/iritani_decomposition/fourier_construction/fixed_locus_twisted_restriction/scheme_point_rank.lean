module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_chart
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cover
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Kb(" U "," t ")" => AlgebraicClosure ↥(Scheme.residueField U t)
local notation "gm(" U "," t ")" =>
  (Spec.map (CommRingCat.ofHom (algebraMap ↥(Scheme.residueField U t)
    (AlgebraicClosure ↥(Scheme.residueField U t)))) ≫ Scheme.fromSpecResidueField U t)

/-- A map of schemes lifts to the algebraic closures of the residue fields: the geometric point
over a point `s`, followed by the map, factors through the geometric point over the image
of `s`. -/
theorem bigJFixed_closure_point_map {V U : Scheme.{0}} (h : V ⟶ U) (s : V) :
    ∃ ω : Spec (CommRingCat.of Kb(V,s)) ⟶ Spec (CommRingCat.of Kb(U,h s)),
      ω ≫ gm(U,h s) = gm(V,s) ≫ h := by
  let ψ : ↥(U.residueField (h s)) →+* Kb(V,s) :=
    (algebraMap ↥(V.residueField s) Kb(V,s)).comp (h.residueFieldMap s).hom
  let : Algebra ↥(U.residueField (h s)) Kb(V,s) := ψ.toAlgebra
  let σ : Kb(U,h s) →ₐ[↥(U.residueField (h s))] Kb(V,s) := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom), ?_⟩
  have e : CommRingCat.ofHom (algebraMap ↥(U.residueField (h s)) Kb(U,h s)) ≫
      CommRingCat.ofHom σ.toRingHom =
      h.residueFieldMap s ≫ CommRingCat.ofHom (algebraMap ↥(V.residueField s) Kb(V,s)) :=
    CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x)
  rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc]

/-- On a scheme, the rank of a complex perfect of amplitude in `[-1, 0]` at the geometric point
over a point of the scheme is a locally constant function of that point. -/
theorem bigJFixed_scheme_point_rank {U : Scheme.{0}} (hU : IsDeligneMumford (schemeStack U))
    {B : D[schemeStack U]} (hB : PerfectAmplitudeComplex (schemeStack U) hU B) :
    IsLocallyConstant (fun t : U => bigJFixed_point_rank hU
      (GeometricPoint.mk Kb(U,t) (schemeStackMap gm(U,t))) B) := by
  have hB' := hB
  obtain ⟨ι, W, w, het, cov, pres⟩ := hB
  let h : ∀ i, W i ⟶ U := fun i => yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj (W i)) (Y := yoneda.obj U) (w i))
  have hw : ∀ i, schemeStackMap (h i) = w i := fun i =>
    schemeStackMap_preimage_homOfStrongTrans (w i)
  have het' : ∀ i, Etale (h i) := fun i =>
    etale_of_isRepresentableWith_etale_schemeStackMap (h i) (by rw [hw i]; exact het i)
  choose g hg hval using fun i => bigJFixed_chart_point_rank hU B (w i) (pres i)
  have key : ∀ i (z : W i), bigJFixed_point_rank hU
      (GeometricPoint.mk Kb(U,h i z) (schemeStackMap gm(U,h i z))) B = g i z := by
    intro i z
    obtain ⟨ω, hω⟩ := bigJFixed_closure_point_map (h i) z
    have e₁ : bigJFixed_point_rank hU (GeometricPoint.mk Kb(W i,z)
        ((schemeStackMap ω).vcomp (schemeStackMap gm(U,h i z)))) B =
        bigJFixed_point_rank hU (GeometricPoint.mk Kb(U,h i z) (schemeStackMap gm(U,h i z))) B :=
      bigJFixed_point_rank_extend hU hB'
        (GeometricPoint.mk Kb(U,h i z) (schemeStackMap gm(U,h i z)))
        (GeometricPoint.mk Kb(W i,z) (schemeStackMap ω))
    have hpt : (schemeStackMap ω).vcomp (schemeStackMap gm(U,h i z)) =
        (schemeStackMap gm(W i,z)).vcomp (w i) := by
      rw [← hw i, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hω]
    let t : Spec (CommRingCat.of Kb(W i,z)) := IsLocalRing.closedPoint Kb(W i,z)
    have e₂ := hval i Kb(W i,z) gm(W i,z) t
    have ht : gm(W i,z) t = z := Scheme.fromSpecResidueField_apply z _
    rw [← e₁, hpt, e₂, ht]
  have hcov : ∀ u : U, ∃ i, ∃ z : W i, h i z = u := by
    intro u
    obtain ⟨i, z, hz⟩ := stackPoints_cover_of_schemePoint_cover W w cov
      (StackPoints.ofScheme (schemeStackMap (𝟙 U)) u)
    refine ⟨i, z, ?_⟩
    have c := ofScheme_schemeStackMap_comp (h i) (schemeStackMap (𝟙 U)) z
    rw [← schemeStackMap_comp_eq, Category.comp_id, hw i, hz] at c
    have inj := (isHomeomorph_stackPointsOfScheme_id U).injective
    rw [← schemeStackMap_id_eq] at inj
    exact (inj c).symm
  rw [IsLocallyConstant.iff_exists_open]
  intro u
  obtain ⟨i, z, rfl⟩ := hcov u
  have : Etale (h i) := het' i
  refine ⟨h i '' (g i ⁻¹' {g i z}), (h i).isOpenMap _ ((hg i).isOpen_fiber _), ⟨z, rfl, rfl⟩, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  rw [key, key]
  exact hz'

end HodgeAtoms.Stack
