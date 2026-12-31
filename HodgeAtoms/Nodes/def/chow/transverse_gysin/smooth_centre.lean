module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothPermanence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalRank
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.regular_immersion_local_sequence
import Hironaka.Scheme.Snc.LiftHypersurface
import TauCeti.AlgebraicGeometry.Morphisms.Immersion

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A closed subscheme that is smooth over the base, in a scheme that is smooth over the base, is locally cut
out by a regular sequence whose length is the difference of the relative dimensions. -/
theorem ker_isLocallyRegular_of_smoothOfRelativeDimension {Z X S : Scheme.{0}} (i : Z ⟶ X) (f : X ⟶ S)
    [IsClosedImmersion i] (n m : ℕ) [SmoothOfRelativeDimension n f] [SmoothOfRelativeDimension m (i ≫ f)] :
    i.ker.IsLocallyRegular (n - m) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth m (i ≫ f)
  have hr : HodgeAtoms.IsRegularClosedImmersion i :=
    HodgeAtoms.isRegularClosedImmersion_of_isRegularImmersion _
      (Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth i f)
  have hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (Stacks.Conormal.conormalSheaf i : Z.Modules) (n - m) :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i f n m
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.exists_eq_of_mem_support_ker i hx
  obtain ⟨-, hchart⟩ := hr
  obtain ⟨U, hxU, rs, hrs, hkerideal⟩ := hchart y
  have hwr : RingTheory.Sequence.IsWeaklyRegular Γ(X, U.val)
      (List.ofFn (fun j : Fin rs.length => rs.get j)) := by
    rw [List.ofFn_get]
    exact hrs.toIsWeaklyRegular
  have hquasi : Stacks.RingTheory.Sequence.IsQuasiRegular Γ(X, U.val)
      (List.ofFn (fun j : Fin rs.length => rs.get j)) :=
    Stacks.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegular_ofFn_of_isWeaklyRegular _ hwr
  have hker : RingHom.ker (i.app U.val).hom =
      Ideal.span (Set.range (fun j : Fin rs.length => rs.get j)) := by
    rw [← Scheme.Hom.ker_apply, ← hkerideal]
    exact congrArg Ideal.span (Set.ext fun a => by simp [List.mem_iff_get])
  have hfib : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
      (Stacks.Conormal.conormalSheaf i : Z.Modules) y = rs.length :=
    Stacks.Conormal.fiberRank_conormalSheaf_eq_of_isQuasiRegular i U.property
      (by rw [AlgebraicGeometry.Scheme.Hom.coborderRange_eq_top]; exact le_top) _ hquasi hker hxU
  exact ⟨U, hxU, rs, hfib.symm.trans
    (Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank _ _ _),
    hrs, hkerideal.symm⟩

end HodgeAtoms.Stack
