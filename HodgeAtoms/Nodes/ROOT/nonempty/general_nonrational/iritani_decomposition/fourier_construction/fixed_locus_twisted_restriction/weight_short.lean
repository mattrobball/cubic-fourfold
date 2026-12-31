module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_weight_complex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_short
import StacksFrontier.CategoryTheory.Triangulated.ZeroRetract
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

/-- Each character subcomplex resolves the image of that character on degree zero. -/
theorem bigJFixed_weight_shortExact
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X)) :
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let G := splitTorusOver S (ULift.{0} (Fin 1))
    let actF := trivialDmStackGroupAction G F
    let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
    let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
    ∀ (desc : EquivariantActionGroupoidDescent S G.X hF.1 actF K
        hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _))
      (P : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1 actF hGZ hGGZ K desc),
      (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (P.complex.X l)) →
      Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj K) →
      ∀ b : TauCeti.SplitTorus.characterGroup (Fin 1),
        let W := fun n => moduleWeightSubsheaf 1 F hF.1 (P.complex.X n)
          (P.quasicoherent n) (P.lin n) b
        let M := Limits.image ((DerivedCategory.homologyFunctor _ 0).map
          (derivedWeightProjector 1 F hF.1 K desc b))
        ∃ (f : W (-1) ⟶ W 0) (g : W 0 ⟶ M) (h : f ≫ g = 0),
          (ShortComplex.mk f g h).ShortExact := by
  intro S Z G actF hGZ hGGZ desc P hP hv b W M
  have hr := cochainWeightComplex_retract_identities 1 F hF.1 P.complex P.quasicoherent
    P.lin P.diff_equivariant b
  extract_lets C at hr
  obtain ⟨i, p, e, he, _, hx, _, hi, hp⟩ := hr
  have ht := cochain_derivedWeightProjector_eq 1 F hF.1 K desc P.complex P.lin
    P.diff_equivariant P.iso P.compatible P.quasicoherent b e he
  let r : Retract C P.complex := ⟨i, p, hi⟩
  have hz (n : ℤ) (hn : n ≠ -1) (hn' : n ≠ 0) : Limits.IsZero (C.X n) :=
    Stacks.CategoryTheory.Limits.IsZero.of_retract (hP n hn hn')
      (r.map (HomologicalComplex.eval _ _ n))
  refine bigJFixed_retract_shortExact C (hz (-2) (by decide) (by decide))
    (hz 1 (by decide) (by decide)) K hv (derivedWeightProjector 1 F hF.1 K desc b)
    (DerivedCategory.Q.map i ≫ P.iso.hom) (P.iso.inv ≫ DerivedCategory.Q.map p) ?_ ?_
  · rw [Category.assoc, P.iso.hom_inv_id_assoc, ← Functor.map_comp, hi, DerivedCategory.Q.map_id]
  · rw [Category.assoc, ← Category.assoc (DerivedCategory.Q.map p), ← Functor.map_comp,
      hp, ht, P.iso.inv_hom_id_assoc]

end HodgeAtoms
