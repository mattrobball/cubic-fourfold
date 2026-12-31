module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.prestable_pure_dimensional_one
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.NagataInputs

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- Generizations above the punctured part of one target component determine
the same point of the special fibre, by separatedness over its local DVR. -/
theorem eq_attachment_over_component {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsNoetherian Y] (g : Y ⟶ Spec (.of K)) [PrestableFamily g]
    (hY : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1))
    (r : X ⟶ Y) [IsSeparated r] (p : Y) (hp : IsClosed ({p} : Set Y))
    (hi : IsIso (pullback.snd r (Scheme.Opens.ι (⟨{p}ᶜ, hp.isOpen_compl⟩ : Y.Opens))))
    {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) (hz : p ∈ Z)
    {a b x y : X} (ha : r a = p) (hb : r b = p) (hxa : x ⤳ a) (hyb : y ⤳ b)
    (hx : r x ∈ Z) (hy : r y ∈ Z) (hnx : r x ≠ p) (hny : r y ≠ p) : a = b := by
  let C := Y.irreducibleComponent Z hZ
  let i : C ⟶ Y := Y.irreducibleComponentι Z hZ
  have hrange : Set.range i = Z := Stacks.AlgebraicGeometry.range_irreducibleComponentι Y Z hZ
  have he : Topology.IsEmbedding i := i.isClosedEmbedding.isEmbedding
  obtain ⟨c, hc⟩ := (show p ∈ Set.range i by rw [hrange]; exact hz)
  have hiff (t : C) : i t = p ↔ t = c := hc ▸ he.injective.eq_iff
  have hclosed : IsClosed ({c} : Set C) := by
    have heq : i ⁻¹' {p} = {c} := Set.ext hiff
    rw [← heq]
    exact hp.preimage i.continuous
  let : C.Over (Spec (.of K)) := ⟨i ≫ g⟩
  have : Smooth (i ≫ g) := smooth_irreducibleComponent_of_prestable_genusZero K g hY hZ
  have : LocallyOfFiniteType (C ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType (i ≫ g))
  have : IsRegularLocalRing (C.presheaf.stalk c) := isRegularLocalRing_stalk_of_smooth (i ≫ g) c
  have hd : TauCeti.IsPureDimensional 1 C := by
    apply TauCeti.isPureDimensional_iff_topologicalKrullDim_eq.mpr
    have h := he.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [hrange] at h
    exact h.trans (TauCeti.isPureDimensional_iff.mp (prestableFamily_isPureDimensional_one g) Z hZ)
  have : IsDiscreteValuationRing (C.presheaf.stalk c) := by
    apply TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
    simpa using ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed K hd hclosed
  let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have : IsIso (r ∣_ U) :=
    (Stacks.AlgebraicGeometry.isIso_morphismRestrict_iff_isIso_pullback_snd r U).2 hi
  let q := pullback.snd r i
  let j := pullback.fst r i
  have : IsIso (q ∣_ (i ⁻¹ᵁ U)) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_pullback_snd_preimage r i U
  have hU : ((i ⁻¹ᵁ U) : Set C) = {c}ᶜ := Set.ext fun t => not_congr (hiff t)
  have hj : Set.range j = r ⁻¹' Z := (Scheme.Pullback.range_fst r i).trans (by rw [hrange])
  have hq (t : (pullback r i : Scheme.{u})) : q t = c ↔ r (j t) = p := by
    rw [← hiff, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact iff_of_eq (congrArg (fun w : pullback r i ⟶ Y => w t = p) (pullback.condition (f := r) (g := i)).symm)
  have hlift (z : X) (h : r z ∈ Z) : ∃ t, j t = z := by
    change z ∈ Set.range j
    rw [hj]
    exact h
  obtain ⟨A, rfl⟩ := hlift a (ha.symm ▸ hz)
  obtain ⟨B, rfl⟩ := hlift b (hb.symm ▸ hz)
  obtain ⟨s, rfl⟩ := hlift x hx
  obtain ⟨t, rfl⟩ := hlift y hy
  have hj' : Topology.IsInducing j := j.isClosedEmbedding.isEmbedding.isInducing
  exact congrArg j (eq_of_specializes_of_isIso_morphismRestrict_compl q c (i ⁻¹ᵁ U) hU
    ((hq A).2 ha) ((hq B).2 hb) (hj'.specializes_iff.mp hxa) (hj'.specializes_iff.mp hyb)
    (mt (hq s).1 hnx) (mt (hq t).1 hny))

end HodgeAtoms.Stack
