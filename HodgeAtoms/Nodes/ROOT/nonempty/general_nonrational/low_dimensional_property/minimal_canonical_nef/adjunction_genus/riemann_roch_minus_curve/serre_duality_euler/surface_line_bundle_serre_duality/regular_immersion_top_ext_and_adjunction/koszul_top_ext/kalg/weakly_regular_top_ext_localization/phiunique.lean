module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

namespace HodgeAtoms

universe u

/-- A functional over the quotient ring `Rg/Ig` on an `Ig`-torsion module `Pg`
is determined by its values on a family `hmk q` that generates `Pg` over `Rg`:
the `Rg`-action factors through the quotient. Used to pin down the localized
functional coming from the pure-tensor clause of the localization spec. -/
theorem weaklyRegularTopExtLocalizedFamily_phiUnique
    {Rg P Pg : Type u} [CommRing Rg] {Ig : Ideal Rg}
    [AddCommGroup P] [AddCommGroup Pg] [Module Rg Pg]
    (hP : Module.IsTorsionBySet Rg Pg Ig) :
    letI : Module (Rg ⧸ Ig) Pg := Module.IsTorsionBySet.module hP
    ∀ (hmk : P → Pg), Submodule.span Rg (Set.range hmk) = ⊤ →
      ∀ (α α' : Pg →ₗ[Rg ⧸ Ig] (Rg ⧸ Ig)),
        (∀ q : P, α (hmk q) = α' (hmk q)) → α = α' := by
  intro hmk hgen α α' hagree
  letI : Module (Rg ⧸ Ig) Pg := Module.IsTorsionBySet.module hP
  have hTorsBg : Module.IsTorsionBySet Rg (Rg ⧸ Ig) Ig := by
    intro m a
    show (Ideal.Quotient.mk _ (a : Rg)) * m = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.2, zero_mul]
  have hαAg : ∀ (β : Pg →ₗ[Rg ⧸ Ig] (Rg ⧸ Ig)) (a : Rg) (w : Pg),
      β (a • w) = a • β w := by
    intro β a w
    calc β (a • w) = β ((Ideal.Quotient.mk Ig a) • w) :=
          congrArg β (Module.IsTorsionBySet.mk_smul hP a w).symm
      _ = (Ideal.Quotient.mk Ig a) • β w := map_smul β _ _
      _ = a • β w := Module.IsTorsionBySet.mk_smul hTorsBg a (β w)
  ext z
  have hz : z ∈ Submodule.span Rg (Set.range hmk) := by
    rw [hgen]; exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact hagree q
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [map_add, map_add, ihx, ihy]
  | smul a x _ ih =>
    rw [hαAg α a x, hαAg α' a x, ih]

end HodgeAtoms
