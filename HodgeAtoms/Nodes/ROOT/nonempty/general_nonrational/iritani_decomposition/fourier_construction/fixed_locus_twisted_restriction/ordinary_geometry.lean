module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_interfaces.api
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

/-- The family of weight images on a component realizes the prescribed
normal bundles at the opposite reparametrized characters. -/
def bigJFixedOrdinaryGeometry
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (M : (Fin 1 →₀ ℤ) → DifferentialStackModules (OnBase F).X) : Prop :=
    let S := Spec (CommRingCat.of ℂ)
    let Z := OnBase F
    let L : StackOver S := ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩
    ∃ (w : StackOver.Hom L Z), w.left.IsFiberwiseEquiv ∧
      (∀ (U : Scheme.{0}) (k : U ⟶ D.scheme),
        (((w.left.vcomp f).app ⟨Opposite.op U⟩).toFunctor.obj ⟨⟨k⟩⟩).down.as = k ≫ i.left) ∧
      ∃ (C : Wt → StackFiniteLocallyFreeModule Z.X),
        (∀ j, Nonempty (((stackFiniteLocallyFree_pullback w.left (C j)).pullback
          ⟨D.scheme, ⟨⟨𝟙 D.scheme⟩⟩⟩).obj ≅ (V j).obj)) ∧
        (∀ j x, ∀ t : x.base, ((C j).pullback x).rank t = (V j).rank (genericPoint D.scheme)) ∧
        ∃ a : Wt → Fin 1 →₀ ℤ, Function.Injective a ∧ (∀ j, a j ≠ 0) ∧
          (∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
            (-(a j)) = (j : ℤ) • χ) ∧
          (∀ j, Nonempty (M (a j) ≅ ((SheafOfModules.restrictScalars
            (structureSheafComparison Z.X).hom).obj
              (stackFiniteLocallyFree_toEtale (C j))).dual)) ∧
          (∀ b, b ≠ 0 → b ∉ Set.range a → Limits.IsZero (M b))

/-- Pass from ordinary weight images to those of the degree-zero homology
of the derived projectors via the given comparison isomorphisms. -/
theorem bigJFixed_weight_of_module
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
    ∀ M : (Fin 1 →₀ ℤ) → DifferentialStackModules Z.X,
      (∀ b, Nonempty (Limits.image ((DerivedCategory.homologyFunctor _ 0).map
        (derivedWeightProjector 1 F hF.1 K desc (Multiplicative.ofAdd b))) ≅ M b)) →
      bigJFixedOrdinaryGeometry F hF D i V χ f M →
      bigJFixedWeightGeometry F hF D i V χ f K desc := by
  intro S Z G actF hGZ hGGZ desc M e h
  apply (bigJFixedWeightGeometry_iff F hF D i V χ f K desc).mpr
  obtain ⟨w, hw, he, C, hc, hr, a, ha, hn, hχ, hm, hz⟩ := h
  refine ⟨w, hw, he, C, hc, hr, a, ha, hn, hχ, ?_, ?_⟩
  · intro j
    obtain ⟨u⟩ := e (a j)
    obtain ⟨v⟩ := hm j
    exact ⟨u ≪≫ v⟩
  · intro b hb hba
    obtain ⟨u⟩ := e b
    exact (hz b hb hba).of_iso u

end HodgeAtoms
