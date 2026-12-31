module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.two_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

/-!
# The canonical realization of the derived dual of a two-term complex

For a map `d` of finite locally free modules, the pullback of the complex of the dual of `d`, in degrees
zero and one, is identified with the derived dual of the pullback of the complex of `d`.
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

/-- The pullback of the complex of the dual of a map `d`, in degrees zero and one, is isomorphic to the
pullback of the signed dual of the complex of `d`, by minus the identity in degree one. -/
theorem exists_pulledTwoTermDualIso [(modulePullback R S g).Additive]
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ N) :
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)
    let s₁ : ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let a := Arrow.mk ((modulePullback R S g).map (dualR.map d.op))
    ∃ ε : (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a ≅
        ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P)),
      doubleInclusion a ≫ ε.hom.f 1 = (modulePullback R S g).map
        (-(dualR.map (HomologicalComplex.doubleXIso₀ d
              (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom.op ≫
            s₁.inv)) := by
  intro dualR P s₁ a
  obtain ⟨e, he⟩ := exists_twoTermDualIso_inv R d
  exact exists_twoTermIso_map (modulePullback R S g) e he

variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The canonical realization: for a map `d` of finite locally free modules whose pullbacks are finite
locally free, the pullback of the complex of the dual of `d` is isomorphic to the derived dual, formed
with the constructed closed structure, of the pullback of the complex of `d`. The isomorphism is given by
the realization of the derived dual of a pulled back complex. -/
theorem exists_twoTermRealization [(modulePullback R S g).Additive]
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ N)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (hN : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N)
    (hM' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) ((modulePullback R S g).obj M))
    (hN' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) ((modulePullback R S g).obj N)) :
    letI := derived_monoidal_structure S
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))
    let P := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj (Arrow.mk d)
    let s₁ : ((sheafCochainDual R).obj (op P)).X 1 ≅ dualR.obj (op (P.X (-1))) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let a := Arrow.mk ((modulePullback R S g).map (dualR.map d.op))
    let pulledP := (ringedToposTotalLeftPullback R S g).obj (DerivedCategory.Q.obj P)
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)) :=
      (@ihom _ _ _ pulledP ((derivedSheafMonoidalClosedData S).closed pulledP)).obj (𝟙_ _)
    let someDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)) :=
      (@ihom _ _ _ pulledP ((derivedSheafMonoidalClosed S).some.closed pulledP)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ someDual := by
      exact ((@ihom.adjunction _ _ _ pulledP
        ((derivedSheafMonoidalClosedData S).closed pulledP)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledP
            ((derivedSheafMonoidalClosed S).some.closed pulledP))).app (𝟙_ _)
    ∃ (ε : (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a ≅
        ((modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P)))
      (r : DerivedCategory.Q.obj
        ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj a) ≅ chosenDual),
      doubleInclusion a ≫ ε.hom.f 1 = (modulePullback R S g).map
        (-(dualR.map (HomologicalComplex.doubleXIso₀ d
              (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom.op ≫
            s₁.inv)) ∧
      r.hom ≫ dualComparison.hom =
        DerivedCategory.Q.map ε.hom ≫ pullbackDualRealization R S g P := by
  let _ := derived_monoidal_structure S
  intro dualR P s₁ a pulledP chosenDual someDual dualComparison
  obtain ⟨ε, hε⟩ := exists_pulledTwoTermDualIso R S g d
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let i₀ : P.X (-1) ≅ M := HomologicalComplex.doubleXIso₀ d hrel
  let i₁ : P.X 0 ≅ N := HomologicalComplex.doubleXIso₁ d hrel (by decide)
  have hP : ∀ i : ℤ, (i < -1 ∨ 0 < i) → IsZero (P.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X d hrel i (by omega) (by omega)
  have hfree : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i) := by
    intro i h h'
    obtain rfl | rfl : i = -1 ∨ i = 0 := by omega
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso i₀.symm hM
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso i₁.symm hN
  have hfree' : ∀ i : ℤ, -1 ≤ i → i ≤ 0 → SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)
      ((modulePullback R S g).obj (P.X i)) := by
    intro i h h'
    obtain rfl | rfl : i = -1 ∨ i = 0 := by omega
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)).prop_of_iso
        ((modulePullback R S g).mapIso i₀.symm) hM'
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf S)).prop_of_iso
        ((modulePullback R S g).mapIso i₁.symm) hN'
  have hiso : IsIso (pullbackDualRealization R S g P) :=
    pullbackDualRealization_isIso R S g P (-1) 0 hP hfree hfree'
  let ρ : DerivedCategory.Q.obj (((modulePullback R S g).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((sheafCochainDual R).obj (op P))) ≅ someDual :=
    @asIso _ _ _ _ (pullbackDualRealization R S g P) hiso
  refine ⟨ε, DerivedCategory.Q.mapIso ε ≪≫ ρ ≪≫ dualComparison.symm, hε, ?_⟩
  change (DerivedCategory.Q.map ε.hom ≫ ρ.hom ≫ dualComparison.inv) ≫ dualComparison.hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end HodgeAtoms.Stack
