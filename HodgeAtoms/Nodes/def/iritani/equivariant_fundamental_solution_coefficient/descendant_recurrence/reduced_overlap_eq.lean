module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.GenericPoints

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.unit_section_zero
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.generic_sections
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

open MonoidalCategory TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- On a smooth overlap over an integral scheme, dominant field tests detect equality. -/
theorem reduced_overlap_eq
    {S : Scheme.{0}} (Q : StackOver S) (L : StackFiniteLocallyFreeModule Q.X)
    (U : Scheme.{0}) [IsIntegral U] (u : Q.X.toSchPseudofunctor.obj ⟨op U⟩)
    (s : L.carrier.val.obj (op (⟨U,u⟩ : Q.X.toSchPseudofunctor.CoGrothendieck)))
    (hg : let y : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨U,u⟩
    ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
      ∀ f g : w ⟶ y, IsDominant f.base → IsDominant g.base →
        L.carrier.val.map f.op s = L.carrier.val.map g.op s) (w : Q.X.toSchPseudofunctor.CoGrothendieck)
    (p q : w ⟶ ⟨U,u⟩) (hp : Smooth p.base) (hq : Smooth q.base) :
    L.carrier.val.map p.op s = L.carrier.val.map q.op s := by
  let l : L.carrier.val.obj (op w) := L.carrier.val.map p.op s
  let r : L.carrier.val.obj (op w) := L.carrier.val.map q.op s
  have : IsReduced w.base := isReduced_of_smooth p.base
  refine stackSection_eq_of_generic_residues L w l r ?_
  intro x hx z a ha
  have dom (b : w.base ⟶ U) [Smooth b] : IsDominant (a.base ≫ b) := by
    rw [ha]
    have h := Stacks.genericPoints_image_of_generalizingMap _ (Flat.generalizingMap b) hx
    rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at h
    apply isDominant_iff_genericPoint_eq.mpr
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
    exact h
  have he := hg (w.base.residueField x) z (a ≫ p) (a ≫ q) (dom p.base) (dom q.base)
  exact ((specSectionScalar_map_comp L a p s).trans he).trans
    (specSectionScalar_map_comp L a q s).symm

end HodgeAtoms.Stack
