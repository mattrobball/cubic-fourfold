module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.derived_sheaf_modules_coproducts_idempotent_complete

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import Mathlib.CategoryTheory.Idempotents.FunctorCategories
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cohomology.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.summands.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.two_splitting

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor











/-- Properties of the derived weight projectors `e_χ : K ⟶ K` for the trivial `T`-action on `Y`:
orthogonality, idempotence, naturality, commutation with cohomology (agreeing with the module
projectors and hence with affine-chart comodule projectors), the direct sum isomorphism
`⨁_{χ ∈ Λ} K_χ ≅ K` in `D_qc(Y)`, and termwise weight-`χ` subbundle presentations (including
two-term presentations in degrees `[-1, 0]`). -/
@[blueprint "split_torus_derived_weight_decomposition"]
theorem splitTorus_derivedWeightDecomposition {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    let hDerivedProd := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X Y').X
    let hDerivedTriple := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := T.X) YOver.toBase)
    letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)) :=
      (derivedSheafModules_hasCoproducts_and_isIdempotentComplete (ringCatSheaf RY)).1
    -- 1. Orthogonal idempotents
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc χ =
          derivedWeightProjector r Y hY K desc χ) ∧
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (χ χ' : TauCeti.SplitTorus.characterGroup (Fin r)), χ ≠ χ' →
        derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc χ' = 0) ∧
    -- 2. Naturality under equivariant derived morphisms
    (∀ {K₁ K₂ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)}
        (desc₁ : EquivariantActionGroupoidDescent S T.X hY act K₁ hTY hDerivedProd
          hTTY hDerivedTriple)
        (desc₂ : EquivariantActionGroupoidDescent S T.X hY act K₂ hTY hDerivedProd
          hTTY hDerivedTriple)
        (f : K₁ ⟶ K₂),
        IsEquivariantDerivedHom hY act desc₁ desc₂ f →
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          f ≫ derivedWeightProjector r Y hY K₂ desc₂ χ =
            derivedWeightProjector r Y hY K₁ desc₁ χ ≫ f) ∧
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple),
        DerivedWeightCohomologyCompat r Y hY K desc) ∧
    -- 4. Direct sum isomorphism `⨁_{χ ∈ Λ} K_χ ≅ K` and `D_qc` closure for any idempotent splittings
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (Kχ : TauCeti.SplitTorus.characterGroup (Fin r) →
          DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : ∀ χ, Kχ χ ⟶ K) (retract : ∀ χ, K ⟶ Kχ χ),
        (∀ χ, incl χ ≫ retract χ = 𝟙 (Kχ χ)) →
        (∀ χ, retract χ ≫ incl χ = derivedWeightProjector r Y hY K desc χ) →
        (∀ χ, IsDmSmallQcoh hY (Kχ χ)) ∧
        IsDmSmallQcoh hY
          (∐ fun χ : ULift.{u + 1} {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => Kχ χ.down.1) ∧
        IsIso (Limits.Sigma.desc
          (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => incl χ.down))) ∧
    -- 5. Termwise weight-`χ` subbundle presentation for any equivariant vector bundle presentation
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (V : EquivariantVectorBundlePresentation hY act hTY hTTY K desc)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (Kχ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : Kχ ⟶ K) (retract : K ⟶ Kχ),
        incl ≫ retract = 𝟙 Kχ →
        retract ≫ incl = derivedWeightProjector r Y hY K desc χ →
        ∃ e : DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ Kχ,
          e.hom ≫ incl = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom) ∧
    -- 6. Two-term presentation in degrees `[-1, 0]` gives a two-term presentation of `K_χ` (and `K_0`)
    (∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (pres : GlobalTwoTermPresentation YOver.X hY K)
        (lin : EquivariantTwoTermLinearization S T.X hY act K pres hTY)
        (_hSq : EquivariantTwoTermLinearization.PresentationSquare S T.X hY lin hDerivedProd desc)
        (hNegQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.neg)
        (hZeroQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.zero)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (Kχ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : Kχ ⟶ K) (retract : K ⟶ Kχ),
        incl ≫ retract = 𝟙 Kχ →
        retract ≫ incl = derivedWeightProjector r Y hY K desc χ →
        let linNeg : DmStackModuleLinearization S T.X hY act hTY hTTY pres.neg :=
          lin.linNeg
        let linZero : DmStackModuleLinearization S T.X hY act hTY hTTY pres.zero :=
          lin.linZero
        let dχ : moduleWeightSubsheaf r Y hY pres.neg hNegQc linNeg χ ⟶
            moduleWeightSubsheaf r Y hY pres.zero hZeroQc linZero χ :=
          moduleWeightSubsheafMap r Y hY hNegQc hZeroQc linNeg linZero pres.differential χ
        Nonempty (DerivedCategory.Q.obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            dχ (by decide)) ≅ Kχ)) := by
  -- Skeleton: the six conjuncts, each a separate `have` (proofs in progress).
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let act := trivialDmStackGroupAction T Y
  let hDerivedProd := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X Y').X
  let hDerivedTriple := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := T.X) YOver.toBase)
  letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)) :=
    (derivedSheafModules_hasCoproducts_and_isIdempotentComplete (ringCatSheaf RY)).1
  have hIdem : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc χ =
          derivedWeightProjector r Y hY K desc χ := by
    intro K desc χ
    classical
    exact (derivedWeightProjector_comp r Y hY desc χ χ).trans (ite_eq_left rfl)
  have hOrth : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (χ χ' : TauCeti.SplitTorus.characterGroup (Fin r)), χ ≠ χ' →
        derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc χ' = 0 := by
    intro K desc χ χ' h
    classical
    exact (derivedWeightProjector_comp r Y hY desc χ χ').trans (ite_eq_right h.symm)
  have hNat : ∀ {K₁ K₂ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)}
        (desc₁ : EquivariantActionGroupoidDescent S T.X hY act K₁ hTY hDerivedProd
          hTTY hDerivedTriple)
        (desc₂ : EquivariantActionGroupoidDescent S T.X hY act K₂ hTY hDerivedProd
          hTTY hDerivedTriple)
        (f : K₁ ⟶ K₂),
        IsEquivariantDerivedHom hY act desc₁ desc₂ f →
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          f ≫ derivedWeightProjector r Y hY K₂ desc₂ χ =
            derivedWeightProjector r Y hY K₁ desc₁ χ ≫ f :=
    fun desc₁ desc₂ f heq χ =>
      derivedWeightProjector_naturality r Y hY desc₁ desc₂ f heq χ
  have hCohom : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple),
        DerivedWeightCohomologyCompat r Y hY K desc :=
    fun _ desc => derivedWeight_cohomology r Y hY desc
  have hSum : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (Kχ : TauCeti.SplitTorus.characterGroup (Fin r) →
          DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : ∀ χ, Kχ χ ⟶ K) (retract : ∀ χ, K ⟶ Kχ χ),
        (∀ χ, incl χ ≫ retract χ = 𝟙 (Kχ χ)) →
        (∀ χ, retract χ ≫ incl χ = derivedWeightProjector r Y hY K desc χ) →
        (∀ χ, IsDmSmallQcoh hY (Kχ χ)) ∧
        IsDmSmallQcoh hY
          (∐ fun χ : ULift.{u + 1} {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => Kχ χ.down.1) ∧
        IsIso (Limits.Sigma.desc
          (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => incl χ.down)) :=
    fun K desc => derived_decomposition_summands r Y hY K desc (hCohom K desc)
  have hSub : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (V : EquivariantVectorBundlePresentation hY act hTY hTTY K desc)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (Kχ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : Kχ ⟶ K) (retract : K ⟶ Kχ),
        incl ≫ retract = 𝟙 Kχ →
        retract ≫ incl = derivedWeightProjector r Y hY K desc χ →
        ∃ e : DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ Kχ,
          e.hom ≫ incl = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom :=
    fun _ _ V => EquivariantVectorBundlePresentation.exists_weightSubbundleIso (r := r) (Y := Y) V
  have hTwo : ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (pres : GlobalTwoTermPresentation YOver.X hY K)
        (lin : EquivariantTwoTermLinearization S T.X hY act K pres hTY)
        (_hSq : EquivariantTwoTermLinearization.PresentationSquare S T.X hY lin hDerivedProd desc)
        (hNegQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.neg)
        (hZeroQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.zero)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (Kχ : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : Kχ ⟶ K) (retract : K ⟶ Kχ),
        incl ≫ retract = 𝟙 Kχ →
        retract ≫ incl = derivedWeightProjector r Y hY K desc χ →
        Nonempty (DerivedCategory.Q.obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            (moduleWeightSubsheafMap r Y hY hNegQc hZeroQc lin.linNeg lin.linZero
              pres.differential χ) (by decide)) ≅ Kχ) :=
    twoTerm_weight_splitting r Y hY
  exact ⟨hIdem, hOrth, hNat, hCohom, hSum, hSub, hTwo⟩

end HodgeAtoms
