module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Descend closed loci in families along an open surjection of stack point spaces.
Invariance only needs to be checked on field-valued objects with isomorphic images. -/
theorem exists_closed_of_stackPointsMap {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y)
    (ho : @IsOpenMap _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) (stackPointsMap q))
    (hs : Function.Surjective (stackPointsMap q))
    (P : ∀ T : Scheme.{u}, X.toSchPseudofunctor.obj ⟨op T⟩ → Set T)
    (hc : ∀ T z, IsClosed (P T z))
    (hb : ∀ (T U : Scheme.{u}) (f : U ⟶ T) z (u : U),
      u ∈ P U ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) ↔ f u ∈ P T z)
    (hi : ∀ (T : Scheme.{u}), IsSpecOfField T → ∀ z w,
      ((q.app ⟨op T⟩).toFunctor.obj z ≅ (q.app ⟨op T⟩).toFunctor.obj w) → P T z = P T w) :
    ∃ C : Set (dmFiniteTypeProperStacks.points Y),
      @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y) C ∧
      ∀ (T : Scheme.{u}) z (t : T), stackPointsMap q (StackPoints.ofObj z t) ∈ C ↔ t ∈ P T z := by
  let := dmFiniteTypeProperStacks.pointsTopology X
  let := dmFiniteTypeProperStacks.pointsTopology Y
  let C : Set (dmFiniteTypeProperStacks.points Y) := {y |
    ∃ (T : Scheme.{u}) (hT : IsSpecOfField T) (z : X.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ t : T, t ∈ P T z) ∧ StackPoints.mk ⟨T, hT, (q.app ⟨op T⟩).toFunctor.obj z⟩ = y}
  have spec (T : Scheme.{u}) z (t : T) :
      stackPointsMap q (StackPoints.ofObj z t) ∈ C ↔ t ∈ P T z := by
    let U := Spec (T.residueField t)
    let a := T.fromSpecResidueField t
    let hU : IsSpecOfField U := ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let w := (X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj z
    have hw : stackPointsMap q (StackPoints.ofObj z t) =
        StackPoints.mk ⟨U, hU, (q.app ⟨op U⟩).toFunctor.obj w⟩ := by
      rw [StackPoints.ofObj_eq_quot_mk, StackPoints.mk_eq_quot_mk]
      exact stackPointsMap_mk q _ _ _
    rw [hw]
    constructor
    · rintro ⟨V, hV, v, hv, he⟩
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp
        (StackPoints.eqvGen_rel_iff.mp (StackPoints.mk_eq_mk.mp he))
      have eq := hi L hL _ _ ((Cat.Hom.toNatIso (q.naturality i.op.toLoc)).app v ≪≫
        e ≪≫ (Cat.Hom.toNatIso (q.naturality j.op.toLoc)).symm.app w)
      obtain ⟨R, hR, ⟨r⟩⟩ := hL
      let := hR.toField
      let l := r.inv (IsLocalRing.closedPoint R)
      have hl := (hb V L i v l).mpr (hv (i l))
      rw [eq] at hl
      have h := (hb T U a z (j l)).mp ((hb U L j w l).mp hl)
      rwa [show a (j l) = t from Scheme.fromSpecResidueField_apply _ _] at h
    · intro ht
      refine ⟨U, hU, w, fun u => (hb T U a z u).mpr ?_, rfl⟩
      rwa [show a u = t from Scheme.fromSpecResidueField_apply _ _]
  refine ⟨C, ?_, spec⟩
  have hpre : IsOpen (stackPointsMap q ⁻¹' Cᶜ) := by
    change @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) _
    rw [dmFiniteTypeProperStacks_pointsTopology]
    apply StackPoints.isOpen_iff_ofScheme.mpr
    intro T p
    let z := (p.app ⟨op T⟩).toFunctor.obj (show ULift.{u+1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    convert (hc T z).isOpen_compl using 1
    ext t
    simp only [Set.mem_compl_iff]
    exact not_congr (spec T z t)
  have h := ho _ hpre
  rw [Set.image_preimage_eq _ hs] at h
  exact isOpen_compl_iff.mp h

end HodgeAtoms.Stack
