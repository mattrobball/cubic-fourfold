module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalDerived.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w u

variable {D : Type (w+1)} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
  [HasSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
open HomologicalComplex CochainComplex CochainComplex.mappingCone
open CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
/-- The degree zero lift of an ideal section is obtained from the unit on underlying types. -/
theorem cotangentLift_unit {A B C : Sheaf J CommRingCat.{w+1}} (α : A ⟶ B) (β : B ⟶ C)
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf B))]
    [HasDerivedCategory.{w+1} (SheafOfModules.{w+1} (ringCatSheaf C))]
    (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :
    let g := ringedToposMorphismOfRingMap β
    let F := Sheaf.modulePullback B C g
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap α)
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w+1})).map β ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w+1} J).inv.app (ringCatSheaf C)
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B C g
    let Lα := cotangentCochainComplexOfSheafMap.{w+1} α
    let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let toUnderlying := eqToIso ((Sheaf.moduleDirectImage_comp_underlying g))
    let ηF : Lα.X 0 ⟶ (Sheaf.moduleDirectImage g).obj (X.X 0) := adj.unit.app (Lα.X 0)
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose J (forget AddCommGrpCat.{w+1})
    let ξ (V : D) (s : (cotangentKernelInSourceRing β).val.obj (op V)) :=
          let aSec : B.obj.obj (op V) :=
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{w+1} (F := 𝟭 D) ψ)).val.app (op V) s
          let ξB : (Lα.X 0).val.obj (op V) :=
            e₀.val.app (op V)
              (cotangentSheafGenerator α 0 V (MvPolynomial.X aSec) -
                cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
          let ξC : (X.X 0).val.obj (op V) :=
            (toUnderlying.hom.app (X.X 0)).hom.app (op V) ((flatB.map ηF).hom.app (op V) ξB)
          ξC
    ξ V s = (modulePullbackUnitOnTypes g (Lα.X 0)).hom.app (op V)
      (e₀.val.app (op V) (cotangentSheafGenerator α 0 V (MvPolynomial.X (cotangentKernelSectionValue β s)) -
        cotangentSheafGenerator α 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))) := by
  intro g F
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro X ψ adj Lα e₀ toUnderlying ηF flatB ξ
  rw [modulePullbackUnitOnTypes_apply]
  rfl
end HodgeAtoms.Stack.CotangentLocal
