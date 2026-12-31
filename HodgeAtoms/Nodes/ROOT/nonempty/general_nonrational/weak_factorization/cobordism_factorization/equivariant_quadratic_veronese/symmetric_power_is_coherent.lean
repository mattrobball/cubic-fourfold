module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Locality
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Stability
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent.local_free_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent.symmetric_power_cokernel_free

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

universe u

/-- On a small site with pullbacks, the restriction of a coherent structure sheaf to a slice is
coherent. -/
private theorem isCoherent_unit_over {C : Type u} [SmallCategory C] [HasPullbacks C]
    [HasBinaryProducts C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    (R : Sheaf J CommRingCat.{u})
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))]
    (X : C) :
    SheafOfModules.IsCoherent
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over X))) := by
  have : HasBinaryProducts (Over X) := Over.ConstructProducts.over_binaryProduct_of_pullback
  exact SheafOfModules.IsCoherent.over
    (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) X

/-- Any symmetric power of a coherent `𝒪_X`-module is coherent when the structure sheaf of `X` is coherent. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent"]
theorem symmetricPower_isCoherent {X : Scheme.{u}}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (E : X.Modules) [SheafOfModules.IsCoherent E] (n : ℕ) :
    (SheafOfModules.IsCoherent ((SheafOfModules.symmetricPower X.sheaf n).obj E)) := by
  obtain ⟨ι, U, hU, h⟩ := exists_coversTop_cokernel_free X.sheaf E
  have (i : ι) : SheafOfModules.IsCoherent
      (((SheafOfModules.symmetricPower X.sheaf n).obj E).over (U i)) := by
    obtain ⟨I, K, _, _, φ, ⟨e⟩⟩ := h i
    obtain ⟨I', K', _, _, ψ, ⟨e'⟩⟩ := symmetricPower_cokernel_free (X.sheaf.over (U i)) φ n
    have := isCoherent_unit_over X.sheaf (U i)
    have : SheafOfModules.IsCoherent (SheafOfModules.free
        (R := TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over (U i))) I') :=
      SheafOfModules.IsCoherent.free I'
    have := SheafOfModules.IsCoherent.cokernel ψ
    exact SheafOfModules.IsCoherent.of_iso (M := cokernel ψ)
      ((SheafOfModules.overSymmetricPowerIso n E (U i)) ≪≫
        (SheafOfModules.symmetricPower (X.sheaf.over (U i)) n).mapIso e.symm ≪≫ e').symm
  exact SheafOfModules.IsCoherent.of_coversTop (I := ι) (J := Opens.grothendieckTopology X) _ U hU

end HodgeAtoms

end
