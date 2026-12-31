module

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.specialized_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.Concepts.piecewise_bf_pullback_theory
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The specialized theory on an open piece. Restrict the obstruction theory of `X ×_T T'` over
`B ×_T T'` to an open substack `U`. Its class is the restriction to `U` of the refined Gysin
pullback of the class of `E`, and its complex is the pullback of the complex of `E` to `U`. -/
theorem bigJFixed_open_specialization {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (test : StackOver.Hom X T) (htest : test.left = p.left.vcomp t.left)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ))) :
    let X' := StackOver.twoFibreProduct test i
    let g : StackInGroupoids.Hom X'.X X.X := (StackOver.twoFibreProductFst test i).left
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    ∀ {U : StackOver (Spec (CommRingCat.of K))} (hU : IsSeparatedDMFiniteType U)
      (j : StackOver.Hom U X')
      (ho : representableOpenImmersion X'.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left),
    ∃ (p' : StackOver.Hom U (StackOver.twoFibreProduct t i))
      (F : RelativePerfectObstructionTheory (X := U.X) (Y := (StackOver.twoFibreProduct t i).X)
        p'.left hU.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hU hB' p' r₁ r₀),
      Nonempty ((j.left.vcomp g ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        p'.left ≫ (StackOver.twoFibreProductFst t i).left) ∧
      Nonempty ((p'.left ≫ (StackOver.twoFibreProductSnd t i).left :
          U.X.toSchPseudofunctor ⟶ T'.X.toSchPseudofunctor) ≅
        j.left.vcomp (StackOver.twoFibreProductSnd test i).left) ∧
      Nonempty ((dmStackDerivedPullback (j.left.vcomp g) hX.1 hU.1).obj
          (DerivedCategory.Q.obj E.resolution) ≅ DerivedCategory.Q.obj F.resolution) ∧
      rationalChowReindex (X := U.X)
        (show b + (r₀ : ℤ) - r₁ - c = (b - c) + r₀ - r₁ by omega)
        (openChowRestriction hU hX' j ho _
          (refinedGysin hT' hT hX i test c hi _ (behrendFantechiVirtualClass hX hB p E hE))) =
        behrendFantechiVirtualClass hU hB' p' F hF := by
  intro X' g hX' U hU j ho
  obtain ⟨q, F, H, ⟨a⟩, ⟨a'⟩, ⟨θ⟩, cl⟩ :=
    exists_specializedTheory hX hT' hT hB p t i test htest hi E hE hB'
  let B' := StackOver.twoFibreProduct t i
  let q' : StackOver.Hom U B' := @CategoryStruct.comp _ _ U.toOver X'.toOver B'.toOver j q
  let e := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (j.left.vcomp q.left)).symm
  obtain ⟨G, hG, term⟩ := exists_pullbackTheory_of_openImmersion hX' hU hB' j ho q q' e F H
  have flat := representableOpenImmersion_flat_pure_zero j.left ho
  obtain ⟨-, J, -⟩ := behrendFantechi_openRestrictionConeWitness hX' hU hB' j ho flat.1 flat.2
    q q' e F G hG term H.geometry
  refine ⟨q', G, J, ⟨?_⟩, ⟨?_⟩, ?_, ?_⟩
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) j.left g p.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j.left a ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) j.left q.left
        (StackOver.twoFibreProductFst t i).left).symm
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) j.left q.left
        (StackOver.twoFibreProductSnd t i).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j.left a'
  · exact hG.elim fun k _ => ⟨(dmDerivedPullbackCompIso g j.left hX.1 hX'.1 hU.1).app _ ≪≫
      (dmStackDerivedPullback j.left hX'.1 hU.1).mapIso θ ≪≫ k⟩
  · rw [← openChowRestriction_reindex, cl,
      bigJFixed_open_class hX' hU hB' j ho q q' e F G H J hG rfl, rationalChowReindex_rfl]

end HodgeAtoms.Stack
