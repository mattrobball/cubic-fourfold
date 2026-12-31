module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.StructureSheafDegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_hilbert_polynomial
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms

/-- Vanishing of H¹ of the structure sheaf passes from a proper curve
to any closed subscheme by the cohomological dimension bound on the ideal. -/
theorem bigJFixed_closed_h1 {K : Type} [Field K] {C X : Scheme.{0}}
    (p : C ⟶ Spec (.of K)) [IsProper p] (hdim : topologicalKrullDim C ≤ 1)
    (h : Subsingleton (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1))
    (i : X ⟶ C) [IsClosedImmersion i] :
    Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) := by
  let : C.Over (Spec (.of K)) := ⟨p⟩
  have : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper p)
  let M := SheafOfModules.unit X.ringCatSheaf
  apply (i.subsingleton_cohomology_pushforward_iff_of_isZeroHigherDirectImage M
    (i.isZero_higherDirectImage_succ_of_isAffineHom M) 1).mp
  let u := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have : Epi u := Stacks.AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit i
  have hs : (ShortComplex.mk (kernel.ι u) u (kernel.condition u)).ShortExact :=
    { exact := ShortComplex.exact_kernel u }
  have ht := hs.map (SheafOfModules.toSheaf C.ringCatSheaf)
  have h₂ := HilbertGraph.subsingleton_cohomology_of_topologicalKrullDim_le_one
    (K := K) hdim (kernel u) (i := 2) le_rfl
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y,hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ ht x (show 1 + 1 = 2 from rfl)
    (h₂.elim _ _)
  rw [← hy, h.elim y 0, Abelian.Ext.zero_comp]
  rfl

/-- Any closed piece of a genus-zero prestable family has vanishing H¹ on
every geometric fibre, independently of the choice of labels. -/
theorem bigJFixed_cut_genus {C X S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (h : Stack.GenusZero π) (i : X ⟶ C) [IsClosedImmersion i] : Stack.GenusZero (i ≫ π) := by
  intro K _ _ s
  have b := (IsPullback.of_hasPullback (i ≫ π) s).flip.of_right'
    (IsPullback.of_hasPullback π s).flip
  have : PrestableFamily (pullback.snd π s) :=
    MorphismProperty.of_isPullback (P := @PrestableFamily)
      (IsPullback.of_hasPullback π s) inferInstance
  have hc := MorphismProperty.of_isPullback (P := @IsClosedImmersion) b.flip (inferInstanceAs (IsClosedImmersion i))
  exact @bigJFixed_closed_h1 K _ _ (pullback (i ≫ π) s) (pullback.snd π s) inferInstance
    (Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily (pullback.snd π s)).1.le
    (h K s) _ hc

end HodgeAtoms
