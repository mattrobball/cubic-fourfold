module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_self_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The self 2-fibre product of a well-nigh affine presentation is represented by an affine
scheme carrying its full groupoid structure, with finite locally free source and target maps
(Stacks Project, Lemma 106.13.2, Tag 0DUM). -/
@[blueprint "well_nigh_affine_groupoid_data"]
theorem wellNighAffine_groupoid_data (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) [hV : IsAffine V]
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) v) :
    ∃ (Rrep : SpaceRep v v) (R : Scheme.{u}) (hR : IsAffine R)
      (ε : yoneda.obj R ≅ Rrep.space)
      (G : AffineSchemeGroupoid V R),
      ε.hom ≫ Rrep.toBase = yoneda.map G.target ∧
      ε.hom ≫ Rrep.toSource = yoneda.map G.source ∧
      IsFinite G.source ∧ Flat G.source ∧ LocallyOfFinitePresentation G.source ∧
      Surjective G.source ∧
      IsFinite G.target ∧ Flat G.target ∧ LocallyOfFinitePresentation G.target ∧
      Surjective G.target := by
  obtain ⟨Rrep, R, hR, ε, t, ht, htfin, htflat, htlFP, htsurj⟩ :=
    wellNighAffine_self_rep W hW V v hv
  let s : R ⟶ V := yoneda.preimage (ε.hom ≫ Rrep.toSource)
  have hs : ε.hom ≫ Rrep.toSource = yoneda.map s := by simp [s]
  obtain ⟨G, hGs, hGt, hii, -⟩ :=
    wellNighAffine_groupoid_laws W V v Rrep R ε s t hs ht
  have hit : G.inverse ≫ t = s := by rw [← hGs, ← hGt]; exact G.inverse_target
  haveI : IsIso G.inverse := ⟨⟨G.inverse, hii, hii⟩⟩
  haveI := htfin
  haveI := htflat
  haveI := htlFP
  haveI := htsurj
  refine ⟨Rrep, R, hR, ε, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGt]; exact ht
  · rw [hGs]; exact hs
  · rw [hGs, ← hit]; exact inferInstance
  · rw [hGs, ← hit]; exact inferInstance
  · rw [hGs, ← hit]; exact inferInstance
  · rw [hGs, ← hit]; exact inferInstance
  · rw [hGt]; exact htfin
  · rw [hGt]; exact htflat
  · rw [hGt]; exact htlFP
  · rw [hGt]; exact htsurj

end HodgeAtoms.Stack
