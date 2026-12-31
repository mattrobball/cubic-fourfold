module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Topology.Algebra.ProperAction.Basic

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

/-- The group algebra sheaf `𝒪_Y[Λ] = ⨁_{χ ∈ Λ} 𝒪_Y` on the small étale site of `Y`. -/
def groupAlgebraSheaf (Y : StackInGroupoids.{u}) (r : ℕ) :
    DifferentialStackModules Y :=
  SheafOfModules.free (R := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
    (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)))

/-- The projection `𝒪_Y[Λ] ⟶ 𝒪_Y` extracting the `e^χ`-coefficient. -/
@[no_expose] def groupAlgebraCoordProj (Y : StackInGroupoids.{u}) (r : ℕ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    groupAlgebraSheaf Y r ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) := by
  classical
  exact Limits.Sigma.π
    (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    ⟨χ⟩

/-- The inclusion `𝒪_Y ⟶ 𝒪_Y[Λ]` of the `e^χ`-basis summand. -/
@[no_expose] def groupAlgebraCoordIncl (Y : StackInGroupoids.{u}) (r : ℕ) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⟶
      groupAlgebraSheaf Y r :=
  Limits.Sigma.ι
    (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    ⟨χ⟩

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor




/-- Projection formula package specialized to the split torus projection `p : T ×_S Y ⟶ Y`
and the group algebra sheaf `𝒪_Y[Λ]`. -/
abbrev SplitTorusProjectionFormulaData {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
    groupSchemeActionProjectionPseudofunctor T.X Y
  StackProjectionFormulaData p hY (private_decl% (groupSchemeActionProduct_isDeligneMumford T Y hY))
    (groupAlgebraSheaf Y.X r)


/-- The degree-zero basis inclusion followed by the inverse of the derived direct-image
identification equals the adjoint of the corresponding Laurent monomial multiplication,
with the pullback and degree-zero unit comparisons. -/
@[no_expose] def SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) : Prop :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X Y).X
  let hP := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y hY)
  let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
  let RX := structureSheafCommRing Y.X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism p hY hP
  let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
  letI : Ld.Braided := Sheaf.pullback_symmetric_monoidal RX RP φ
  let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
  ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
    let uP := HodgeAtoms.Stack.etaleDerivedTensorUnitIso P
    let uX := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X
    let t := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map
      (splitTorusMonomialMultiplication Y χ)
    let d := (Functor.Monoidal.εIso Ld).inv ≫ uP.hom ≫ t ≫ uP.inv
    (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
          (groupAlgebraCoordIncl Y.X r χ) ≫ pf.derivedDirectImageUnitIso.inv =
      uX.inv ≫ da.homEquiv _ _ d

/-- For a quasi-coherent module, the basis inclusion tensored with that module, followed
by the inverse projection isomorphism, gives the adjoint of Laurent monomial multiplication
on the pulled-back module. -/
@[no_expose] def SplitTorusProjectionFormulaData.ModuleFormulaMatchesMonomials {S : Scheme.{u}} {r : ℕ}
    {Y : StackOver S} {hY : IsDeligneMumford Y.X}
    (pf : SplitTorusProjectionFormulaData r Y hY) : Prop :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X Y).X
  let hP := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y hY)
  let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
  let RX := structureSheafCommRing Y.X.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism p hY hP
  let L := dmModulePullback p hY hP
  let R := Sheaf.moduleDirectImage φ
  let a : L ⊣ R := dmModulePullbackAdj p hY hP
  ∀ (H : DifferentialStackModules Y.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RX)) H)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
    let LH := L.obj H
    let e : R.obj LH ≅ groupAlgebraSheaf Y.X r ⊗ H :=
      @StackProjectionFormulaData.moduleProjectionIso P Y.X p hY hP (groupAlgebraSheaf Y.X r)
        pf H hH
    let t : LH ⟶ LH :=
      (λ_ LH).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ LH) ≫ (λ_ LH).hom
    let inclusion : H ⟶ R.obj LH :=
      (λ_ H).inv ≫ (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ e.inv
    inclusion = a.homEquiv H LH t





end HodgeAtoms
