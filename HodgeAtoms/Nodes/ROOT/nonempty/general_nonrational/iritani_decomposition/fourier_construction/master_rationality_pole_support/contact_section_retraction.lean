module

public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ConnectedLocal
import StacksFrontier.AlgebraicGeometry.Thickenings.Existence.Affine
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_section_retraction {K : Type} [Field K] {n : ℕ}
    (P : PointedPrestableFamily (pt K) n) (i : Fin n)
    (π : P.total ⟶ pt K) (h : P.marking i ≫ π = 𝟙 _) : π = P.toBase := by
  haveI := GeometricallyConnected.connectedSpace_of_subsingleton (f := P.toBase)
  haveI := isReduced_of_prestableFamily_field K P.toBase
  have hf := Stacks.AlgebraicGeometry.ProperSectionsGeom.isField_globalSections_of_connectedSpace_of_isReduced K P.toBase
  haveI : Nontrivial Γ(pt K, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.injective.nontrivial
  have inj : Function.Injective (P.marking i).appTop.hom := by
    intro a b hab
    by_contra hn
    obtain ⟨c,hc⟩ := hf.mul_inv_cancel (sub_ne_zero.mpr hn)
    have he := congrArg (P.marking i).appTop.hom hc
    rw [map_mul, map_sub, hab, sub_self, zero_mul, map_one] at he
    exact zero_ne_one he
  apply Stacks.Thickenings.hom_ext_of_appTop_eq
  apply RingHom.ext
  intro s
  apply inj
  have eq : P.marking i ≫ π = P.marking i ≫ P.toBase := h.trans (P.marking_comp_toBase i).symm
  exact congrArg (fun a => a.appTop.hom s) eq

end HodgeAtoms.Stack
