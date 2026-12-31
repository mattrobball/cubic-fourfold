module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))



/-- The tensor–internal Hom transpose of the trace pairing in the derived category of
Zariski module sheaves on `S`. The first arrow of the pairing is the pullback–pushforward
transpose of the oplax tensor comparison `schemeDerivedPullbackOplax f` (uniquely determined
by `schemeDerivedPullbackOplaxUnique f`) composed with the tensor of the two counits. -/
noncomputable def schemeTraceVectorBundleDualityMorphism
    {S C : Scheme.{0}} (f : C ⟶ S) (V ω : C.Modules)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω) ⟶
      derivedStructureSheaf S) :
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      schemeDerivedClosed C
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let P := R[f].obj V0
    let Q := R[f].obj (dV0 ⊗ ω1)
    Q ⟶ (ihom P).obj (derivedStructureSheaf S) := by
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
  letI : SymmetricCategory (DerivedCategory C.Modules) :=
    derived_symmetric_monoidal_tensor C.sheaf
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : MonoidalClosed (DerivedCategory S.Modules) :=
    schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) :=
    schemeDerivedClosed C
  let singleC := DerivedCategory.singleFunctor C.Modules
  let V0 := (singleC 0).obj V
  let ω1 := (singleC (-1)).obj ω
  let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
  let evDerived : (dV0 ⊗ ω1) ⊗ V0 ⟶ ω1 :=
    (β_ (dV0 ⊗ ω1) V0).hom ≫ (α_ V0 dV0 ω1).inv ≫
      (((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules))) ▷ ω1) ≫ (λ_ ω1).hom
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  have _ := schemeDerivedPullbackOplaxUnique f
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  exact traceDualityMorphism (Scheme.Modules.derivedAdjunction f) evDerived tr

/-- The scheme trace-duality morphism is the transpose of the evaluation pairing
built from the derived internal Hom evaluation, under the derived pullback-pushforward
adjunction. -/
theorem schemeTraceVectorBundleDualityMorphism_eq_traceDualityMorphism
    {S C : Scheme.{0}} (f : C ⟶ S)
    (V ω : C.Modules)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω) ⟶
      derivedStructureSheaf S) :
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C.Modules)).HasLeftDerivedFunctor
        (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let evDerived : (dV0 ⊗ ω1) ⊗ V0 ⟶ ω1 :=
      (β_ (dV0 ⊗ ω1) V0).hom ≫ (α_ V0 dV0 ω1).inv ≫
        (((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules))) ▷ ω1) ≫ (λ_ ω1).hom
    schemeTraceVectorBundleDualityMorphism f V ω tr =
      traceDualityMorphism (Scheme.Modules.derivedAdjunction f) evDerived tr := by
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory C.Modules) :=
    derived_symmetric_monoidal_tensor C.sheaf
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasRightDerivedPushforward f).choose
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  have _ := schemeDerivedPullbackOplaxUnique f
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  rfl

/-- Naturality of the scheme trace-duality morphism in its sheaf argument. -/
theorem schemeTraceVectorBundleDualityMorphism_naturality
    {S C : Scheme.{0}} (f : C ⟶ S)
    (V W ω : C.Modules)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω) ⟶
      derivedStructureSheaf S)
    (φ : W ⟶ V) :
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let W0 := (singleC 0).obj W
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let dW0 := (ihom W0).obj (𝟙_ (DerivedCategory C.Modules))
    let PV := R[f].obj V0
    let PW := R[f].obj W0
    let dφ : dV0 ⟶ dW0 :=
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory C.Modules))).map
        (((singleC 0).map φ).op)
    let qφ : R[f].obj (dV0 ⊗ ω1) ⟶ R[f].obj (dW0 ⊗ ω1) :=
      R[f].map (tensorHom dφ (𝟙 ω1))
    let pφ : PW ⟶ PV := R[f].map ((singleC 0).map φ)
    let dualPφ : ((MonoidalClosed.internalHom.flip).obj
        (derivedStructureSheaf S)).obj (op PV) ⟶
      ((MonoidalClosed.internalHom.flip).obj
        (derivedStructureSheaf S)).obj (op PW) :=
      ((MonoidalClosed.internalHom.flip).obj
        (derivedStructureSheaf S)).map pφ.op
    qφ ≫ schemeTraceVectorBundleDualityMorphism f W ω tr =
      schemeTraceVectorBundleDualityMorphism f V ω tr ≫ dualPφ := by
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory C.Modules) :=
    derived_symmetric_monoidal_tensor C.sheaf
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasRightDerivedPushforward f).choose
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  let singleC := DerivedCategory.singleFunctor C.Modules
  let V0 := (singleC 0).obj V
  let W0 := (singleC 0).obj W
  let ω1 := (singleC (-1)).obj ω
  let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
  let dW0 := (ihom W0).obj (𝟙_ (DerivedCategory C.Modules))
  let PV := R[f].obj V0
  let PW := R[f].obj W0
  let dφ : dV0 ⟶ dW0 :=
    ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory C.Modules))).map
      (((singleC 0).map φ).op)
  let b : W0 ⟶ V0 := (singleC 0).map φ
  let d : dV0 ⟶ dW0 := (MonoidalClosed.pre b).app (𝟙_ (DerivedCategory C.Modules))
  let evV : (dV0 ⊗ ω1) ⊗ V0 ⟶ ω1 :=
    (β_ (dV0 ⊗ ω1) V0).hom ≫ (α_ V0 dV0 ω1).inv ≫
      (((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules))) ▷ ω1) ≫ (λ_ ω1).hom
  let evW : (dW0 ⊗ ω1) ⊗ W0 ⟶ ω1 :=
    (β_ (dW0 ⊗ ω1) W0).hom ≫ (α_ W0 dW0 ω1).inv ≫
      (((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules))) ▷ ω1) ≫ (λ_ ω1).hom
  have hdφ : dφ = d := rfl
  have hTensorMap : tensorHom dφ (𝟙 ω1) = d ▷ ω1 := by
    rw [hdφ]
    simp [MonoidalCategory.tensorHom_def']
  have hEvalBase :
      W0 ◁ d ≫ (ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) =
        b ▷ dV0 ≫ (ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) := by
    exact MonoidalClosed.id_tensor_pre_app_comp_ev b (𝟙_ (DerivedCategory C.Modules))
  have hAssocMid :
      W0 ◁ (d ▷ ω1) ≫ (α_ W0 dW0 ω1).inv =
        (α_ W0 dV0 ω1).inv ≫ (W0 ◁ d) ▷ ω1 := by
    have hNat := MonoidalCategory.associator_naturality_middle W0 d ω1
    calc
      _ = ((α_ W0 dV0 ω1).inv ≫ (α_ W0 dV0 ω1).hom) ≫
          (W0 ◁ (d ▷ ω1) ≫ (α_ W0 dW0 ω1).inv) := by simp
      _ = (α_ W0 dV0 ω1).inv ≫
          ((W0 ◁ d) ▷ ω1 ≫ (α_ W0 dW0 ω1).hom ≫ (α_ W0 dW0 ω1).inv) := by
            simpa only [Category.assoc] using
              congrArg (fun k => (α_ W0 dV0 ω1).inv ≫ k ≫ (α_ W0 dW0 ω1).inv) hNat.symm
      _ = (α_ W0 dV0 ω1).inv ≫ (W0 ◁ d) ▷ ω1 := by simp [Category.assoc]
  have hAssocLeft :
      b ▷ (dV0 ⊗ ω1) ≫ (α_ V0 dV0 ω1).inv =
        (α_ W0 dV0 ω1).inv ≫ (b ▷ dV0) ▷ ω1 := by
    have hNat := MonoidalCategory.associator_naturality_left b dV0 ω1
    calc
      _ = ((α_ W0 dV0 ω1).inv ≫ (α_ W0 dV0 ω1).hom) ≫
          (b ▷ (dV0 ⊗ ω1) ≫ (α_ V0 dV0 ω1).inv) := by simp
      _ = (α_ W0 dV0 ω1).inv ≫
          ((b ▷ dV0) ▷ ω1 ≫ (α_ V0 dV0 ω1).hom ≫ (α_ V0 dV0 ω1).inv) := by
            simpa only [Category.assoc] using
              congrArg (fun k => (α_ W0 dV0 ω1).inv ≫ k ≫ (α_ V0 dV0 ω1).inv) hNat.symm
      _ = (α_ W0 dV0 ω1).inv ≫ (b ▷ dV0) ▷ ω1 := by simp [Category.assoc]
  have hEvalWhisker :
      (W0 ◁ d) ▷ ω1 ≫ ((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) =
        (b ▷ dV0) ▷ ω1 ≫ ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) := by
    simpa using congrArg (fun k => k ▷ ω1) hEvalBase
  have hEval :
      tensorHom dφ (𝟙 ω1) ▷ W0 ≫ evW = (dV0 ⊗ ω1) ◁ b ≫ evV := by
    rw [hTensorMap]
    calc
      _ = (β_ (dV0 ⊗ ω1) W0).hom ≫ W0 ◁ (d ▷ ω1) ≫
          (α_ W0 dW0 ω1).inv ≫
            ((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom := by
              exact BraidedCategory.braiding_naturality_left_assoc (d ▷ ω1) W0
                ((α_ W0 dW0 ω1).inv ≫
                  ((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom)
      _ = (β_ (dV0 ⊗ ω1) W0).hom ≫ (α_ W0 dV0 ω1).inv ≫
          (W0 ◁ d) ▷ ω1 ≫
            ((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => (β_ (dV0 ⊗ ω1) W0).hom ≫ k ≫
                  ((ihom.ev W0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom)
                  hAssocMid
      _ = (β_ (dV0 ⊗ ω1) W0).hom ≫ (α_ W0 dV0 ω1).inv ≫
          (b ▷ dV0) ▷ ω1 ≫
            ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => (β_ (dV0 ⊗ ω1) W0).hom ≫ (α_ W0 dV0 ω1).inv ≫
                  k ≫ (λ_ ω1).hom) hEvalWhisker
      _ = (β_ (dV0 ⊗ ω1) W0).hom ≫ b ▷ (dV0 ⊗ ω1) ≫
          (α_ V0 dV0 ω1).inv ≫
            ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => (β_ (dV0 ⊗ ω1) W0).hom ≫ k ≫
                  ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom)
                  hAssocLeft.symm
      _ = (dV0 ⊗ ω1) ◁ b ≫ (β_ (dV0 ⊗ ω1) V0).hom ≫
          (α_ V0 dV0 ω1).inv ≫
            ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom := by
              simpa only [Category.assoc] using
                (BraidedCategory.braiding_naturality_right_assoc (dV0 ⊗ ω1) b
                  ((α_ V0 dV0 ω1).inv ≫
                    ((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules)) ▷ ω1) ≫ (λ_ ω1).hom)).symm
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  have _ := schemeDerivedPullbackOplaxUnique f
  letI : (L[f]).OplaxMonoidal := schemeDerivedPullbackOplax f
  change R[f].map (tensorHom dφ (𝟙 ω1)) ≫
      traceDualityMorphism (Scheme.Modules.derivedAdjunction f) evW tr =
    traceDualityMorphism (Scheme.Modules.derivedAdjunction f) evV tr ≫
      (MonoidalClosed.pre (R[f].map b)).app (derivedStructureSheaf S)
  exact traceDualityMorphism_natural (Scheme.Modules.derivedAdjunction f) evV evW tr
    (tensorHom dφ (𝟙 ω1)) b hEval



end HodgeAtoms
