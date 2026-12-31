module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_ideal
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletionZeroConormalMap_isIso {Z : Scheme.{0}} (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (s : Z ⟶ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    [IsClosedImmersion s]
    (hs : s ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (hN0 : (pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.snd)))
    (r : ℕ) (hr : ∀ x, C.dual.rank x = r) :
    IsIso (projectiveCompletionZeroConormalMap C hE s hs hN0 hOiso) := by
  obtain ⟨k, hk, eq⟩ := projectiveCompletionZeroConormalMap_spec C hE s hs hN0 hOiso
  have hkepi : Epi k := projectiveCompletion_pairingIdeal_epi C hE s hs hN0 hOiso k hk
  let f := projectiveCompletionZeroConormalMap C hE s hs hN0 hOiso
  have hf : Epi f := by
    let : (pback s).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction s)
    unfold f
    rw [eq]
    refine epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ (epi_comp' ?_ ?_)))
    all_goals infer_instance
  obtain ⟨hM, hN⟩ := projectiveCompletion_conormal_localRank C hE s hs r hr
  exact Stacks.AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank
    f r

end HodgeAtoms
