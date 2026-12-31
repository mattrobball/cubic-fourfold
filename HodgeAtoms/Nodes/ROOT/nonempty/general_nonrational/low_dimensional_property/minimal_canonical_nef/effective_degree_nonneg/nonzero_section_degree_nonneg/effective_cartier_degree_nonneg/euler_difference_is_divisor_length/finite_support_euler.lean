module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.finite_dimensional_sections
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.RegularLocalRing.Defs
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Module (finrank)
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-! For a module on a finite closed subscheme, the Euler characteristic is Tau Ceti's
`Scheme.Modules.eulerCharBelow ℂ X P 2`. The stated vanishing in all positive degrees makes this
truncated sum the full Euler characteristic, and the canonical degree-zero comparison identifies
its sole nonzero term with the sections on the finite subscheme. -/

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler"]
theorem finite_support_euler
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim X ≤ 1)
    (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of ℂ))]
    [IsFinite (Z ↘ Spec (.of ℂ))]
    (G : Z.Modules) (hG : SheafOfModules.IsCoherent G) :
    let P : X.Modules := (Scheme.Modules.pushforward i).obj G
    let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj P
    FiniteDimensional ℂ (F.H 0) ∧
      FiniteDimensional ℂ Γ(G, ⊤) ∧
      (∃ e : F.H 0 ≃ₗ[ℂ] ↑(Γ(G, ⊤)),
        e.toAddEquiv = (Sheaf.H.equiv₀ F isTerminalTop).trans
          ((G.val.presheaf.mapIso
            (eqToIso (congrArg op (TopologicalSpace.Opens.map_top i.base)))).addCommGroupIsoToAddEquiv)) ∧
      (∀ j : ℕ, 1 ≤ j → Subsingleton (F.H j)) ∧
      Scheme.Modules.eulerCharBelow ℂ X P 2 =
        (finrank ℂ Γ(G, ⊤) : ℤ) := by
  intro P F
  let f : Z ⟶ Spec (.of ℂ) := Z ↘ Spec (.of ℂ)
  have hZLocallyNoetherian : IsLocallyNoetherian Z := by
    have : IsLocallyNoetherian (Spec (.of ℂ)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian f
  have hAffine : IsAffine Z := isAffine_of_isAffineHom f
  let : SheafOfModules.IsCoherent G := hG
  have hQuasicoherent : G.IsQuasicoherent :=
    SheafOfModules.IsCoherent.isQuasicoherent G
  have hfinite : FiniteDimensional ℂ Γ(G, ⊤) :=
    HodgeAtoms.finite_dimensional_sections Z G hG
  have hfiniteCohomology : FiniteDimensional ℂ (Cohomology G 0) :=
    @LinearEquiv.finiteDimensional ℂ (Γ(G, ⊤)) _ _ _ (Cohomology G 0) _ _
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ Z G).symm hfinite
  have hfiniteAmbient : FiniteDimensional ℂ (Cohomology P 0) :=
    @LinearEquiv.finiteDimensional ℂ (Cohomology G 0) _ _ _ (Cohomology P 0) _ _
      (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i ℂ G 0).symm hfiniteCohomology
  have hcohomology := @HodgeAtoms.cohomology_vanishes X Z hAffine i
    (inferInstance : IsClosedImmersion i) G hQuasicoherent
    (inferInstance : HasExt (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat))
  rcases hcohomology with ⟨_, hvanish⟩
  let eTopAdd : ↑(Γ(P, ⊤)) ≃+ ↑(Γ(G, ⊤)) :=
    (G.val.presheaf.mapIso
      (eqToIso (congrArg op (TopologicalSpace.Opens.map_top i.base)))).addCommGroupIsoToAddEquiv
  let eTopLin : ↑(Γ(P, ⊤)) ≃ₗ[ℂ] ↑(Γ(G, ⊤)) :=
    { __ := eTopAdd
      map_smul' := fun r x => by
        change eTopAdd (r • x) = r • eTopAdd x
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
        have hsmul := PresheafOfModules.map_smul G.val
          (eqToHom (congrArg op (TopologicalSpace.Opens.map_top i.base)))
          (i.c.app (op ⊤) (Scheme.Modules.baseRingToGlobalSections ℂ X r)) x
        have htop : (Z.ringCatSheaf.obj.map
            (eqToHom (congrArg op (TopologicalSpace.Opens.map_top i.base))))
            ((i.c.app (op ⊤)) (Scheme.Modules.baseRingToGlobalSections ℂ X r)) =
            Scheme.Modules.baseRingToGlobalSections ℂ Z r := by
          have hr : i.appTop (Scheme.Modules.baseRingToGlobalSections ℂ X r) =
              Scheme.Modules.baseRingToGlobalSections ℂ Z r := by
            rw [Scheme.Modules.baseRingToGlobalSections_apply,
              Scheme.Modules.baseRingToGlobalSections_apply,
              ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
          have hmap : Z.ringCatSheaf.obj.map
              (eqToHom (congrArg op (TopologicalSpace.Opens.map_top i.base))) = 𝟙 _ := by
            have hid : eqToHom (congrArg op (TopologicalSpace.Opens.map_top i.base)) =
                𝟙 (op (⊤ : Z.Opens)) := Subsingleton.elim _ _
            rw [hid]
            exact Z.ringCatSheaf.obj.map_id (op ⊤)
          rw [hmap]
          exact hr
        rw [htop] at hsmul
        exact hsmul }
  let eLin : F.H 0 ≃ₗ[ℂ] ↑(Γ(G, ⊤)) :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ X P).trans eTopLin
  have heLin : eLin.toAddEquiv = (Sheaf.H.equiv₀ F isTerminalTop).trans eTopAdd := by
    ext x
    change eTopAdd (Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ X P x) =
      eTopAdd (Sheaf.H.equiv₀ F isTerminalTop x)
    rw [Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply, cohomologyZeroEquiv_apply]
  refine ⟨hfiniteAmbient, hfinite, ⟨⟨eLin, heLin⟩, hvanish, ?_⟩⟩

  calc
    Scheme.Modules.eulerCharBelow ℂ X P 2 =
        Scheme.Modules.eulerCharBelow ℂ Z G 2 := by
      exact Scheme.Hom.eulerCharBelow_pushforward i ℂ G 2
    _ = (finrank ℂ Γ(G, ⊤) : ℤ) := by
      have _ : topologicalKrullDim X ≤ 1 := hdim
      rw [Scheme.Modules.eulerCharBelow_two,
        Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
      have h₁ : Subsingleton (Cohomology G 1) := by
        exact @Scheme.Modules.subsingleton_cohomology_succ_of_isAffine Z G hQuasicoherent
          hAffine 0
      rw [Module.finrank_zero_of_subsingleton (M := Cohomology G 1)]
      simp

end HodgeAtoms
