module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_smooth_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Smooth unmarked points.** A forgotten-first-mark fibre contraction of genus-zero prestable
maps which carries the remaining markings to the markings of the target is an isomorphism over a
neighbourhood of every smooth unmarked point of the target. -/
theorem exists_isIso_morphismRestrict_of_smooth_unmarked {V S : Scheme.{u}} {q : V ⟶ S}
    {n : ℕ} {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (y : G.curve.total) (hsm : y ∈ G.curve.toBase.smoothLocus)
    (hun : ∀ i : Fin n, y ∉ Set.range (G.curve.marking i)) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧ IsIso (r ∣_ W) := by
  refine exists_isIso_morphismRestrict_of_mem_smoothLocus_of_unmarked hfib hF hG hmarks
    (fun K _ _ t E hE => ?_) y hsm hun
  have : PrestableFamily (F.pullback t).curve.toBase := (F.pullback t).curve.prestableFamily
  have : IsProper (F.pullback t).curve.toBase :=
    (F.pullback t).curve.prestableFamily.toIsProper
  have : AlgebraicGeometry.IsNoetherian (F.pullback t).curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K (F.pullback t).curve.toBase
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (F.pullback t).curve.total.ringCatSheaf) 1) := hF K t
  exact Stack.interior_subset_smoothLocus_of_mem_irreducibleComponents K
    (F.pullback t).curve.toBase hX hE

end HodgeAtoms
