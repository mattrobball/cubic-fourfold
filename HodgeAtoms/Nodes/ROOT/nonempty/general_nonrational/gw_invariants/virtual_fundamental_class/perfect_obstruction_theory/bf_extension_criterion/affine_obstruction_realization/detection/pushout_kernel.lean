module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningPushoutFlatFibreSquare
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

/-- The kernel over the pushout maps bijectively to the original kernel. -/
theorem pushout_appTop_ker_bijective {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {a : T ⟶ U} {b : T' ⟶ U'} {j : U ⟶ U'}
    [IsAffineHom a] (hi : IsSquareZeroThickening i) (h : IsPushout i a b j) :
    Function.Bijective (fun x : RingHom.ker j.appTop.hom =>
      (⟨b.appTop x.1, appTop_ker_map h.w.symm x⟩ : RingHom.ker i.appTop.hom)) := by
  have hp := (Stacks.Pushout.isPullback_appTop_of_isPushout h
    (Stacks.Thickenings.IsFirstOrderThickening.isThickening ⟨hi.1, hi.2⟩)).map
      (forget CommRingCat)
  constructor
  · intro x y e
    exact Subtype.ext (Types.ext_of_isPullback hp
      ((RingHom.mem_ker.mp x.2).trans (RingHom.mem_ker.mp y.2).symm) (congrArg Subtype.val e))
  · intro y
    obtain ⟨x, hx, hy⟩ := Types.exists_of_isPullback hp (0 : Γ(U, ⊤)) y.1
      ((map_zero a.appTop.hom).trans (RingHom.mem_ker.mp y.2).symm)
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩

end HodgeAtoms.Stack
