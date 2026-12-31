module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- For a smooth morphism of schemes `q : Y ⟶ B`, the relative tangent sheaf `TY = Hom(Ω, 𝒪)`
on the small étale site of `schemeStack Y` is finite locally free, and placing `TY` in degree
zero computes the derived internal dual of `Ω[0]`. -/
@[blueprint "smooth_target_tangent_single_and_finite_locally_free"]
theorem smoothTargetTangentSingleAndFiniteLocallyFree
    {Y B : Scheme.{u}} (q : Y ⟶ B) [Smooth q]
    (hY : IsDeligneMumford (schemeStack Y))
    (hB : IsDeligneMumford (schemeStack B)) :
    let Y' := schemeStack Y
    let y := schemeStackMap q
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y hB hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let tangent := (ihom Ω₀).obj (𝟙_ Der[Y'])
    let TY : DifferentialStackModules Y' := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
    Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅ tangent) ∧
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) TY := by
  dsimp only
  let Y' := schemeStack Y
  let y := schemeStackMap q
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism y hB hY).structureMap).1
  let TY : DifferentialStackModules Y' := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
  have hΩ_gen : ∃ qGen : SheafOfModules.LocalGeneratorsData.{u + 1} Ω,
      qGen.IsLocallyFreeData ∧ ∀ i, Finite (qGen.generators i).I :=
    smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree q hY hB
  rcases hΩ_gen with ⟨qGen, hqLF, hqFin⟩
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y'.toSchPseudofunctor
  have : ∀ V : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor,
      HasSheafify ((etaleTopology Y'.toSchPseudofunctor).over V) AddCommGrpCat.{u + 1} :=
    fun _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (W : Over V),
      HasSheafify (((etaleTopology Y'.toSchPseudofunctor).over V).over W) AddCommGrpCat.{u + 1} :=
    fun _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : qGen.IsLocallyFreeData := hqLF
  have : qGen.IsFiniteType :=
    { isFiniteType := fun i => { finite := hqFin i } }
  have hΩLF : Ω.IsLocallyFree := qGen.isLocallyFree
  have hΩFT : Ω.IsFiniteType := qGen.isFiniteType
  have hTYfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) TY :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit Ω
  have hΩfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) Ω :=
    ⟨hΩLF, qGen.isFinitePresentation⟩
  have hSingle : Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
      (letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
       (ihom ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)).obj
         (𝟙_ Der[Y']))) := by
    let KΩ : CochainComplex (DifferentialStackModules Y') ℤ :=
      (CochainComplex.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    let KTY : CochainComplex (DifferentialStackModules Y') ℤ :=
      (CochainComplex.singleFunctor (DifferentialStackModules Y') 0).obj TY
    have hKΩ_zero : ∀ i : ℤ, (i < 0 ∨ 0 < i) → Limits.IsZero (KΩ.X i) := fun i hi =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Ω i (by omega)
    have hKΩ_free : ∀ i : ℤ, 0 ≤ i → i ≤ 0 →
        SheafOfModules.isFiniteLocallyFree
          (TauCeti.SheafOfModules.ringCatSheaf (Ret[Y'])) (KΩ.X i) := by
      intro i h1 h2
      have hi : i = 0 := le_antisymm h2 h1
      subst hi
      exact (SheafOfModules.isFiniteLocallyFree _).prop_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Ω).symm hΩfin
    have hDualIso :=
      derivedSheafDual_of_bounded_finite_locally_free (Ret[Y']) KΩ 0 0 hKΩ_zero hKΩ_free
    let mc₁ : MonoidalClosed Der[Y'] := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let mc₂ : MonoidalClosed Der[Y'] := derivedSheafMonoidalClosedData (Ret[Y'])
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    have hQΩ : DerivedCategory.Q.obj KΩ ≅ Ω₀ :=
      ((DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules Y') 0).app Ω).symm
    let eAdj : (mc₂.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) ≅
        (mc₁.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) :=
      ((mc₂.closed (DerivedCategory.Q.obj KΩ)).adj.rightAdjointUniq
        (mc₁.closed (DerivedCategory.Q.obj KΩ)).adj).app (𝟙_ Der[Y'])
    let ePre : (mc₁.closed (DerivedCategory.Q.obj KΩ)).rightAdj.obj (𝟙_ Der[Y']) ≅
        (mc₁.closed Ω₀).rightAdj.obj (𝟙_ Der[Y']) :=
      letI := mc₁
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ Der[Y'])).mapIso hQΩ.symm.op
    have hihomZero : ∀ M : DifferentialStackModules Y',
        Limits.IsZero M → Limits.IsZero ((ihom M).obj (𝟙_ (DifferentialStackModules Y'))) := by
      intro M hM
      rw [Limits.IsZero.iff_id_eq_zero]
      apply MonoidalClosed.uncurry_injective
      exact ((tensorRight _).map_isZero hM).eq_of_src _ _
    let eD : ∀ i : ℤ, ((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i ≅
        (ihom (KΩ.X (-i))).obj (𝟙_ (DifferentialStackModules Y')) :=
      fun i => CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) i
    let eDualComp : (sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ) ≅ KTY := by
      refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
      · by_cases hi : i = 0
        · subst hi
          have hNegZero : (-0 : ℤ) = 0 := neg_zero
          let eΩ : KΩ.X (-0) ≅ Ω :=
            KΩ.XIsoOfEq hNegZero ≪≫
              HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Ω
          let e0 : (ihom (KΩ.X (-0))).obj (𝟙_ (DifferentialStackModules Y')) ≅ TY :=
            (MonoidalClosed.internalHom.mapIso eΩ.symm.op).app (𝟙_ (DifferentialStackModules Y'))
          exact (eD 0) ≪≫ e0 ≪≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 TY).symm
        · have h1 : Limits.IsZero (((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i) :=
            (hihomZero _ (HomologicalComplex.isZero_single_obj_X
              (ComplexShape.up ℤ) 0 Ω (-i) (by omega))).of_iso (eD i)
          have h2 : Limits.IsZero (KTY.X i) :=
            HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 TY i hi
          exact h1.iso h2
      · by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by
            change (ComplexShape.up ℤ).Rel 0 j at hij
            dsimp [ComplexShape.up] at hij
            omega
          exact (HomologicalComplex.isZero_single_obj_X
            (ComplexShape.up ℤ) 0 TY j hj).eq_of_tgt _ _
        · have h1 : Limits.IsZero (((sheafCochainDual (Ret[Y'])).obj (Opposite.op KΩ)).X i) :=
            (hihomZero _ (HomologicalComplex.isZero_single_obj_X
              (ComplexShape.up ℤ) 0 Ω (-i) (by omega))).of_iso (eD i)
          exact h1.eq_of_src _ _
    let eQ : (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
        DerivedCategory.Q.obj KTY :=
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules Y') 0).app TY
    exact ⟨eQ ≪≫ (DerivedCategory.Q.mapIso eDualComp.symm) ≪≫ hDualIso.symm ≪≫ eAdj ≪≫ ePre⟩
  exact ⟨hSingle, hTYfin⟩

end HodgeAtoms.Stack
