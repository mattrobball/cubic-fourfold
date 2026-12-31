module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_interfaces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_short
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.extend_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_sum
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Cohomology concentrated in degree zero in a two-term presentation
gives the short exact sequence after passage to moving duals. -/
theorem bigJFixed_weight_resolution
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X)) :
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let actF := trivialDmStackGroupAction G F
    let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
    let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
    ∀ desc : EquivariantActionGroupoidDescent S G.X hF.1 actF K
      hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _),
      Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj K) →
      bigJFixedWeightGeometry F hF D i V χ f K desc →
      bigJFixedMovingPresentation F hF D i V χ f K desc := by
  intro S Z G actF hGZ hGGZ desc hv hw
  obtain ⟨w, heq, hf, C, hC, hr, a, ha, hn, hc, hm, hz⟩ :=
    (bigJFixedWeightGeometry_iff F hF D i V χ f K desc).mp hw
  apply (bigJFixedMovingPresentation_iff F hF D i V χ f K desc).mpr
  intro _ _ _ _ _ _ _ _ d hd P hP N₁ N₀ p Fc L
  refine ⟨w, heq, hf, C, hC, ?_⟩
  let x : Z.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨D.scheme, (w.left.app ⟨Opposite.op D.scheme⟩).toFunctor.obj ⟨⟨𝟙 D.scheme⟩⟩⟩
  refine bigJFixed_bundle_sum Fc Z hF.1 x (genericPoint D.scheme) p
    ((Finset.univ : Finset Wt).sort (· ≤ ·))
    (Finset.sort_nodup _ _) (by simp) C (fun j => (V j).rank (genericPoint D.scheme)) hr a ha hn
    (fun j => (j : ℤ) • χ) hc N₀.characters N₁.characters N₀.distinct N₁.distinct
    N₀.moving N₁.moving N₀.bundle N₁.bundle N₀.rank N₁.rank N₀.hasRank N₁.hasRank ?_
  intro b hb z A' E' B'
  let U := fun (k : ℤ) (v : Fin 1 →₀ ℤ) => moduleWeightSubsheaf 1 F hF.1 (P.complex.X k)
    (P.quasicoherent k) (P.lin k) (Multiplicative.ofAdd v)
  let M := Limits.image ((DerivedCategory.homologyFunctor _ 0).map
    (derivedWeightProjector 1 F hF.1 K desc (Multiplicative.ofAdd b)))
  have hU (k : ℤ) : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Z.X.toSchPseudofunctor)) (U k b) :=
    ((splitTorus_moduleWeightProjectors 1 F hF.1).2.2.2.2.2.1
      (P.complex.X k) (P.locallyFree k) (P.quasicoherent k) (P.lin k)).1 b
  refine bigJFixed_weight_dual Z.X hF.1 (Function.extend a C z b)
    (Function.extend Subtype.val N₀.bundle z b) (Function.extend Subtype.val N₁.bundle z b)
    (U (-1) b) (U 0 b) M (hU _) (hU _) ?_ ?_ ?_
    (bigJFixed_weight_shortExact F hF K desc P hP hv (Multiplicative.ofAdd b))
  · exact bigJFixed_extend_bundle Z.X Subtype.val Subtype.val_injective N₁.bundle (U (-1))
      N₁.realization b fun h => N₁.complete b hb fun H => h ⟨⟨b, H⟩, rfl⟩
  · exact bigJFixed_extend_bundle Z.X Subtype.val Subtype.val_injective N₀.bundle (U 0)
      N₀.realization b fun h => N₀.complete b hb fun H => h ⟨⟨b, H⟩, rfl⟩
  · by_cases h : b ∈ Set.range a
    · obtain ⟨j, rfl⟩ := h
      rw [ha.extend_apply]
      exact hm j
    · rw [Function.extend_apply' _ _ _ h]
      exact ⟨(hz b hb h).iso (isZero_ihom_of_isZero (bigJFixed_zero_etale Z.X).2
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.X.toSchPseudofunctor))))⟩

end HodgeAtoms
