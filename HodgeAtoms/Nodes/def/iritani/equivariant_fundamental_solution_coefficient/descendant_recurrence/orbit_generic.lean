module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If one specialization of a family lies in an open substack, so does
its restriction to a dominant field point. -/
theorem orbit_generic_mem {X : StackInGroupoids.{u}}
    (B : Set (dmFiniteTypeProperStacks.points X))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) B)
    (T : ClosedSubstack X)
    (hT : ∀ a : StackFieldPoint X.toSchPseudofunctor,
      T.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points X from Quot.mk _ ⟨a.S,a.isSpecOfField,a.x⟩) ∉ B)
    {U : Scheme.{u}} (y : X.toSchPseudofunctor.obj ⟨op U⟩)
    {K F : Type u} [Field K] [Field F]
    (s : Spec (CommRingCat.of K) ⟶ U) (g : Spec (CommRingCat.of F) ⟶ U)
    (hg : IsDominant g)
    (hs : (T.openComplementObjects X).prop ⟨op (Spec (CommRingCat.of K))⟩
      ((X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj y)) :
    (T.openComplementObjects X).prop ⟨op (Spec (CommRingCat.of F))⟩
      ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) := by
  let _ := dmFiniteTypeProperStacks.pointsTopology X
  let V := StackPoints.ofObj y ⁻¹' B
  have ho : IsOpen V := hB.preimage (ofObj_continuous y)
  have hm {S : Scheme.{u}} (z : X.toSchPseudofunctor.obj ⟨op S⟩) (x : S) :
      StackPoints.ofObj z x ∈ B ↔
      ¬ T.objects.prop ⟨op (Spec (S.residueField x))⟩
        ((X.toSchPseudofunctor.map (S.fromSpecResidueField x).op.toLoc).toFunctor.obj z) := by
    rw [StackPoints.ofObj_eq_quot_mk]
    refine not_not.symm.trans (not_congr (hT ⟨Spec (S.residueField x),
      ⟨S.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,_⟩)).symm
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  have hx : s x ∈ V := by
    change StackPoints.ofObj y (s x) ∈ B
    rw [← ofObj_map, hm]
    exact hs _ _
  obtain ⟨a,ha⟩ := g.denseRange.exists_mem_open ho ⟨_,hx⟩
  intro L _ f hf
  let S := Spec (CommRingCat.of L)
  obtain ⟨b⟩ := (inferInstance : Nonempty S)
  let z := (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
  have hz : StackPoints.ofObj ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) b ∈ B := by
    rw [ofObj_map, Subsingleton.elim (f b) a]
    dsimp only [z]
    rw [ofObj_map]
    exact ha
  have := T.isClosedUnderMapObj
  exact (hm _ b).mp hz (Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj
    T.objects hf (S.fromSpecResidueField b).op.toLoc)

end HodgeAtoms.Stack
