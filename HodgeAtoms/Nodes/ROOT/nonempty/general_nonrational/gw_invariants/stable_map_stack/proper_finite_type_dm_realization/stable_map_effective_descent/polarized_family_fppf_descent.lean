module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.ProjIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.polarized_family_fppf_descent.cocone_on_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.polarized_family_fppf_descent.extend_cocone

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- Fppf descent of polarized families of schemes along a sieve: proper, flat, finitely
presented schemes over the objects of a covering sieve, with relatively ample invertible sheaves,
Cartesian transition maps and compatible sheaf isomorphisms, come from one scheme over the base. -/
@[blueprint "polarized_family_fppf_descent"]
theorem polarizedFamilyFppfDescent {S : Scheme.{0}} (R : Sieve S)
    (hR : R ∈ Scheme.fppfTopology S)
    (X : R.arrows.category → Scheme.{0}) (p : ∀ i, X i ⟶ i.obj.left)
    [∀ i, IsProper (p i)] [∀ i, Flat (p i)] [∀ i, LocallyOfFinitePresentation (p i)]
    (L : ∀ i, InvertibleSheaf (X i)) [∀ i, Stacks.Ample.IsInvertibleModule (X i) (L i).obj]
    (hL : ∀ i, Stacks.RelativeAmple.IsRelativelyAmple (p i) (L i).obj)
    (hvan : ∀ i (m : ℕ) (s : i.obj.left) (k : ℕ), 1 ≤ k →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback ((p i).fiberι s)).obj (TauCeti.tensorPow (L i).obj m)) k))
    (c : ∀ {i j : R.arrows.category} (_ : i ⟶ j), X i ⟶ X j)
    (sq : ∀ {i j : R.arrows.category} (w : i ⟶ j), IsPullback (c w) (p i) (p j) w.hom.left)
    (c_comp : ∀ {i j k : R.arrows.category} (w : i ⟶ j) (w' : j ⟶ k),
      c (w ≫ w') = c w ≫ c w')
    (ε : ∀ {i j : R.arrows.category} (w : i ⟶ j),
      (InvertibleSheaf.pullback (c w)).obj (L j) ≅ L i)
    (ε_comp : ∀ {i j k : R.arrows.category} (w : i ⟶ j) (w' : j ⟶ k), ε (w ≫ w') =
      eqToIso (by rw [c_comp]) ≪≫
        ((InvertibleSheaf.pullbackComp (c w) (c w')).app (L k)).symm ≪≫
        (InvertibleSheaf.pullback (c w)).mapIso (ε w') ≪≫ ε w) :
    ∃ (C : Scheme.{0}) (π : C ⟶ S) (a : ∀ i, X i ⟶ C),
      (∀ i, IsPullback (a i) (p i) π i.obj.hom) ∧
        ∀ {i j : R.arrows.category} (w : i ⟶ j), c w ≫ a j = a i := by
  obtain ⟨C, π, α, I, a, hI, ha, hab⟩ :=
    exists_polarized_cocone_on_fppf_cover R hR X p L hL c sq c_comp ε ε_comp
  obtain ⟨b, hb, hbc⟩ :=
    exists_cartesian_cocone_of_fppf_cover π R X p c sq c_comp I hI a ha hab
  exact ⟨C, π, b, hb, hbc⟩

end HodgeAtoms.HilbertGraph
