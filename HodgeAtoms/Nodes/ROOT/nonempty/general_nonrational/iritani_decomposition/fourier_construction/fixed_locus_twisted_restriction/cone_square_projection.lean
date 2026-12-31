module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_square_value
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A point of the upper normal cone in an affine commuting square
projects to a point of the lower cone with the prescribed linear forms. -/
theorem bigJFixed_cone_square_projection {U P W R : Scheme.{0}} (i : U ⟶ P) (k : W ⟶ R)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion k]
    (h : IsAffineOpen (⊤ : P.Opens)) (t : IsAffineOpen (⊤ : R.Opens))
    (l : R ⟶ P) (p : W ⟶ U) (e : k ≫ l = p ≫ i) (T : Over W)
    (d : T ⟶ Over.mk k.normalConeToBase) :
    ∃ c : (Over.map p).obj T ⟶ Over.mk i.normalConeToBase,
    ∀ w : Γ(i.conormal.obj, ⊤), normalConeSectionValue i ((Over.map p).obj T) c w =
      normalConeSectionValue k T d
        (Scheme.Modules.Hom.app (conormalSquareMap e) ⊤ (p.pullbackSections i.conormal.obj ⊤ w)) := by
  have : IsAffine P := by
    have : IsAffine ↑(⊤ : P.Opens) := h
    exact IsAffine.of_isIso P.topIso.inv
  have : IsAffine R := by
    have : IsAffine ↑(⊤ : R.Opens) := t
    exact IsAffine.of_isIso R.topIso.inv
  have hl : i.ker.ideal ⟨⊤,h⟩ ≤ (k.ker.ideal ⟨⊤,t⟩).comap l.appTop.hom := by
    rw [← i.ker_appTop_eq_ideal_ker, ← k.ker_appTop_eq_ideal_ker]
    intro x hx
    change (l.appTop ≫ k.appTop).hom x = 0
    rw [← Scheme.Hom.comp_appTop, e, Scheme.Hom.comp_appTop]
    change p.appTop.hom (i.appTop.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨g,hg,hd⟩ := bigJFixed_cone_point k t T d
  let f := g.comp (Ideal.AssociatedGraded.map l.appTop.hom hl)
  have hf : ∀ x, f (algebraMap Γ(P, ⊤) _ x) = (((Over.map p).obj T).hom ≫ i).appTop x := by
    intro x
    rw [show ((Over.map p).obj T).hom = T.hom ≫ p from rfl, Category.assoc, ← e,
      ← Category.assoc, Scheme.Hom.comp_appTop (T.hom ≫ k) l]
    exact (congrArg g (Ideal.AssociatedGraded.map_algebraMap l.appTop.hom hl x)).trans
      (hg (l.appTop.hom x))
  obtain ⟨c,hc⟩ := bigJFixed_cone_lift i h ((Over.map p).obj T) f hf
  exact ⟨c,bigJFixed_cone_square_value i k h t l p e T c d hl f g rfl hc hd⟩

end HodgeAtoms
