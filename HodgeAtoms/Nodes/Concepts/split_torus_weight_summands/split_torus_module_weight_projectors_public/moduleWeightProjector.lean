module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- Apply the `e^χ`-coordinate projection `𝒪_X[Λ] ⊗ H ⟶ H`. -/
def groupAlgebraCoordApply {X : StackInGroupoids.{u}} (r : ℕ)
    (H : DifferentialStackModules X) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    groupAlgebraSheaf X r ⊗ H ⟶ H :=
  (groupAlgebraCoordProj X r χ ▷ H) ≫ (λ_ H).hom

/-- Adjoint coaction `H ⟶ p_* p^* H` associated to an endomorphism of `p^* H`. -/
def dmModuleCoaction {Z X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (H : DifferentialStackModules X)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H) :
    H ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hZ)).obj
      ((dmModulePullback p hX hZ).obj H) :=
  (dmModulePullbackAdj p hX hZ).homEquiv H ((dmModulePullback p hX hZ).obj H) α

/-- For the rank-`r` split torus with character group `TauCeti.SplitTorus.characterGroup (Fin r)`,
apply the projection formula with its group algebra sheaf `groupAlgebraSheaf X r` to the adjoint
module coaction. -/
def dmModuleCoactionOfProjFormula {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H) : H ⟶ groupAlgebraSheaf X r ⊗ H :=
  dmModuleCoaction p hX hZ H α ≫ (pf.moduleProjectionIso H hH).hom

/-- For `Λ = TauCeti.SplitTorus.characterGroup (Fin r)`, the `χ`-coefficient projector on `H`
formed from an endomorphism of `p^* H` using projection-formula data whose specified module is
the rank-`r` split torus group algebra sheaf `groupAlgebraSheaf X r`. -/
def dmModuleWeightProjectorOfProjFormula {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) : H ⟶ H :=
  dmModuleCoactionOfProjFormula r p hX hZ pf H hH α ≫
    groupAlgebraCoordApply r H χ

/-- For the trivial action of the rank-`r` split torus on `Y`, the global `χ`-weight projector
`e_χ : H ⟶ H` on a quasi-coherent linearized module is the composite of the adjoint coaction
`H ⟶ p_* p^* H`, the projection-formula identification with `groupAlgebraSheaf Y.X r ⊗ H`,
and projection to the basis coefficient indexed by
`χ : TauCeti.SplitTorus.characterGroup (Fin r)`. -/
def moduleWeightProjector {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) : H ⟶ H :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T YOver hY)
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X YOver).X YOver.X :=
    groupSchemeActionProjectionPseudofunctor T.X YOver
  let αH : (dmModulePullback p hY hTY).obj H ⟶ (dmModulePullback p hY hTY).obj H :=
    lin.lin.hom ≫
      (dmModulePullbackCongr hY hTY (private_decl% (trivialDmStackGroupAction_smul_eq_proj T Y))).hom.app H
  dmModuleWeightProjectorOfProjFormula r p hY hTY (splitTorusProjectionFormula r YOver hY) H hH αH χ

/-- The global `χ`-weight subsheaf `H_χ = im(e_χ)` of an equivariant quasi-coherent module `H`
for the trivial `T`-action. -/
def moduleWeightSubsheaf {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X :=
  Limits.image (moduleWeightProjector r Y hY H hH lin χ)



/-- Equivariance of a morphism `f : H₁ ⟶ H₂` between two `T`-linearized `𝒪_Y`-modules. -/
def IsEquivariantModuleHom {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {H₁ H₂ : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    (lin₁ : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H₁)
    (lin₂ : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H₂)
    (f : H₁ ⟶ H₂) : Prop :=
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y' hY)
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  (dmModulePullback p hY hTY).map f ≫ lin₂.lin.hom =
    lin₁.lin.hom ≫ (dmModulePullback (trivialDmStackGroupAction T Y).smul hY hTY).map f

/-- An affine étale chart of a stack in groupoids, with the scheme chart data stored by
`SchemeChartEtaleObjectData` and its chart scheme identified with `Spec A`. -/
structure AffineEtaleChart (X : StackInGroupoids.{u})
    extends SchemeChartEtaleObjectData X.toSchPseudofunctor where
  /-- The coordinate ring `A` of the affine chart `Spec A ⟶ X`. -/
  A : CommRingCat.{u}
  /-- Identification of the stored chart scheme with `Spec A`. -/
  specIso : U ≅ Spec A

/-- Scalars on an affine étale chart come from its specified presentation as a spectrum. -/
@[no_expose] def AffineEtaleChart.ringHom {X : StackInGroupoids.{u}} (U : AffineEtaleChart X) :
    U.A →+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object) :=
  ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op U.object)).hom.comp
      ((globalFunctionsMap (U.chart ≪≫ AlgSpace.ofScheme.mapIso U.specIso).hom.hom).comp
        ((representedGlobalSectionsEvaluation (Spec U.A)).symm.toRingHom.comp
          (Scheme.ΓSpecIso U.A).inv.hom))

/-- A comodule on the affine chart with coordinate ring `A` realizes a global coaction into the
rank-`r` split torus group algebra sheaf when its additive tensor comparison sends each basis
monomial to the corresponding global basis inclusion and intertwines coactions. -/
@[no_expose] def AffineEtaleChart.IsMonomialCoaction {X : StackInGroupoids.{u}} (r : ℕ)
    (U : AffineEtaleChart X) (H : DifferentialStackModules X)
    (δ : H ⟶ groupAlgebraSheaf X r ⊗ H)
    (coact : letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
      TauCeti.Comodule U.A (MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r)))
        (H.val.obj (op U.object))) : Prop :=
  letI := Module.compHom (H.val.obj (op U.object)) U.ringHom
  letI := coact
  let B := MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r))
  let M := H.val.obj (op U.object)
  ∃ e : TensorProduct U.A M B ≃+ (groupAlgebraSheaf X r ⊗ H).val.obj (op U.object),
    (∀ (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (h : M),
      e (TensorProduct.tmul U.A h (MonoidAlgebra.single (Multiplicative.ofAdd χ) 1)) =
        (((λ_ H).inv ≫ (groupAlgebraCoordIncl X r χ ▷ H)).val.app (op U.object)) h) ∧
    ∀ s : M, e ((TauCeti.Comodule.coact (R := U.A) (C := B) (M := M)) s) =
      (δ.val.app (op U.object)) s

/-- For a rank-`r` split torus acting trivially on a Deligne–Mumford stack over `S`, the global
weight coaction and projectors of every quasi-coherent linearized module agree on affine étale
charts with the character-group comodule weight projectors and weight spaces, compatibly with
chart restrictions. -/
@[no_expose] def ModuleWeightChartCompat {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) : Prop :=
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T YOver hY)
    let hTTY := private_decl% (groupSchemeActionTriple_isDeligneMumford T YOver hY)
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
        let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X YOver).X YOver.X :=
          groupSchemeActionProjectionPseudofunctor T.X YOver
        let α := lin.lin.hom ≫
          (dmModulePullbackCongr hY hTY (private_decl% (trivialDmStackGroupAction_smul_eq_proj T Y))).hom.app H
        let δ := dmModuleCoactionOfProjFormula r p hY hTY
          (splitTorusProjectionFormula r YOver hY) H hH α
        let modA := fun U : AffineEtaleChart YOver.X =>
          Module.compHom (H.val.obj (op U.object)) U.ringHom
        ∃ coact : ∀ (U : AffineEtaleChart YOver.X),
            letI := modA U
            TauCeti.Comodule U.A
              (MonoidAlgebra U.A (TauCeti.SplitTorus.characterGroup (Fin r)))
              (H.val.obj (op U.object)),
          (∀ U, AffineEtaleChart.IsMonomialCoaction r U H δ (coact U)) ∧
          (∀ (U : AffineEtaleChart YOver.X) (χ : TauCeti.SplitTorus.characterGroup (Fin r))
              (s : H.val.obj (op U.object)),
            letI := modA U
            letI := coact U
            ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s =
              TauCeti.Comodule.weightProj U.A
                (TauCeti.SplitTorus.characterGroup (Fin r))
                (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s) ∧
          (∀ (U : AffineEtaleChart YOver.X) (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
            letI := modA U
            letI := coact U
            Set.range ((Limits.image.ι
              (moduleWeightProjector r Y hY H hH lin χ)).val.app (op U.object)) =
              (TauCeti.DiagonalizableGroup.weightSpace (H.val.obj (op U.object))
                (CoalgHom.id U.A (MonoidAlgebra U.A
                  (TauCeti.SplitTorus.characterGroup (Fin r))))
                (Multiplicative.ofAdd χ) : Set (H.val.obj (op U.object)))) ∧
          (∀ (U V : AffineEtaleChart YOver.X) (f : V.object ⟶ U.object)
              (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (s : H.val.obj (op U.object)),
            letI := modA U
            letI := coact U
            letI := modA V
            letI := coact V
            (H.val.map f.op)
              (TauCeti.Comodule.weightProj U.A
                (TauCeti.SplitTorus.characterGroup (Fin r))
                (H.val.obj (op U.object)) (Multiplicative.ofAdd χ) s) =
              TauCeti.Comodule.weightProj V.A
                (TauCeti.SplitTorus.characterGroup (Fin r))
                (H.val.obj (op V.object)) (Multiplicative.ofAdd χ)
                ((H.val.map f.op) s))


end HodgeAtoms
