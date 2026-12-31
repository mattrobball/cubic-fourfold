module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u

/-- On a small site with pullbacks and binary products, a coherent sheaf of modules over a sheaf
of commutative rings is, on the members of a covering of the terminal object, the cokernel of a
morphism between finite free sheaves of modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.symmetric_power_is_coherent.local_free_presentation"]
theorem exists_coversTop_cokernel_free {C : Type u} [SmallCategory C] [HasPullbacks C]
    [HasBinaryProducts C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    (R : Sheaf J CommRingCat.{u})
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    [SheafOfModules.IsCoherent M] :
    ∃ (ι : Type u) (X : ι → C), J.CoversTop X ∧ ∀ i, ∃ (I K : Type u) (_ : Finite I) (_ : Finite K)
      (φ : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (R.over (X i))) K ⟶
        SheafOfModules.free I),
      Nonempty (cokernel φ ≅ M.over (X i)) := by
  obtain ⟨σ, hσ⟩ := (SheafOfModules.IsCoherent.isFinitePresentation M).exists_quasicoherentData
  refine ⟨σ.I, σ.X, σ.coversTop, fun i => ?_⟩
  let P := σ.presentation i
  let φ := (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π
  exact ⟨P.generators.I, P.relations.I, inferInstance, inferInstance, φ,
    ⟨(colimit.isColimit _).coconePointUniqueUpToIso P.isColimit⟩⟩

end HodgeAtoms

end
