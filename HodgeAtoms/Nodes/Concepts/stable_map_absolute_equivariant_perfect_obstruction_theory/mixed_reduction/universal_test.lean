module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.joint.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.atlas_test
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
open CategoryTheory.Sheaf
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism

/-- It suffices to compare the two arrows on the universal curve before any
two-term resolution is chosen, at the actual atlases of the presentation. -/
theorem mixedUniversalAtlasTest
    {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y] (M B C : StackOver S)
    (p : StackInGroupoids.Hom M.X B.X) (q : StackInGroupoids.Hom C.X B.X)
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (s : StackInGroupoids.Hom M.X (schemeStack S₀))
    {D : StackInGroupoids.{0}} (hD : IsAlgebraicStack D)
    (f : StackInGroupoids.Hom M.X D) (e : StackInGroupoids.Hom D (schemeStack S))
    (he : M.toBase = f.vcomp e)
    (mark : Der[M.X] → Prop)
    (test : ∀ {W E L K : Der[M.X]}, (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C.X := TauCeti.Stack.twoFiberProduct.snd p q
    ∀ (F : StackInGroupoids.Hom U (schemeStack Y)) (hM : IsDeligneMumford M.X)
      (hU : IsDeligneMumford U) (hB : IsAlgebraicStack B.X) (hC : IsAlgebraicStack C.X)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp C.toBase))
      {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts π) (_htr : IsNormalizedSchemeTraceFamily tr)
      (hf : M.toBase = p.vcomp B.toBase) (pot : RelativePerfectObstructionTheory f hM hD),
    let h := C.toBase
    let comm := twoFibreProductComm p q
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
      (SDM S) (SDM Y)).structureMap).1
    let L := relativeMapObstructionComplex F π (SDM Y) hU hM Ω
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((modulePullback (Ret[schemeStack Y]) (Ret[U])
        (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω)
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj (system.descent π hU hM hc).data.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H)
    (∀ (a : SmoothAtlas B.X.toSchPseudofunctor) (a' : SmoothAtlas C.X.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
      let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
      let J := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
      let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q comm I J).val
      let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S) aS hU hC ρ hρ a' h F eF).val
      ∀ (φ : E ⟶ I.cotangentObject hM hB) (_i : E ≅ L),
        IsDmSmallQcoh hM E → IsDmSmallQcoh hM (I.cotangentObject hM hB) →
        UniversalCotangentMorphismBaseChange π hU hM p q ρ comm hB hC I J system hc A d c φ →
        mark L ∧
        ∀ (R : CochainComplex (Modules M.X) ℤ) (i : DerivedCategory.Q.obj R ≅ E),
      ∀ P : RelativeDmCotangentPresentation M.toBase,
      let c := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hD M.toBase f
        (𝟙 _) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) he)
        P pot.presentation).val
      let d := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hB M.toBase p
        (𝟙 _) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) hf)
        P I).val
      ∃ b : pot.presentation.cotangentObject hM hD ⟶ I.cotangentObject hM hB,
        c ≫ b = d ∧ test pot.morphism (i.hom ≫ φ) b) →
    mark L ∧
      ∀ (a : SmoothAtlas B.X.toSchPseudofunctor) (a' : SmoothAtlas C.X.toSchPseudofunctor)
        (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
        (I : RelativeDmCotangentPresentation p) (E' : Der[M.X]) (φ : E' ⟶ I.cotangentObject hM hB),
        Nonempty (E' ≅ L) →
        StableMapObstructionComplexWith y p q π ρ comm hM hU hB hC hρ h F eF system hc
          (fun condition => condition a a' aS)
          (fun _ I' E'' φ' => (⟨I', E'', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p)
            (E : Der[M.X]), E ⟶ I.cotangentObject hM hB) = ⟨I, E', φ⟩) →
        ∀ (R : CochainComplex (Modules M.X) ℤ) (i : DerivedCategory.Q.obj R ≅ E'),
      ∀ P : RelativeDmCotangentPresentation M.toBase,
      let c := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hD M.toBase f
        (𝟙 _) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) he)
        P pot.presentation).val
      let d := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hB M.toBase p
        (𝟙 _) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) hf)
        P I).val
      ∃ b : pot.presentation.cotangentObject hM hD ⟶ I.cotangentObject hM hB,
        c ≫ b = d ∧ test pot.morphism (i.hom ≫ φ) b := by
  intro U π ρ F hM hU hB hC hρ eF tr system hc htr hf pot h comm Ω L A H E htest
  obtain ⟨h₁,h₂,h₃⟩ := (nodalSchemeCharts_proper_flat_fp π hU hM hc).2
  have hπ : IsRepresentableWith (fun _ _ _ => True) π :=
    ⟨h₁,h₂, fun V z => (h₃ V z).elim fun R _ => ⟨R, trivial⟩⟩
  let check := fun (I : RelativeDmCotangentPresentation p) (E : Der[M.X])
      (φ : E ⟶ I.cotangentObject hM hB) =>
        ∀ (R : CochainComplex (Modules M.X) ℤ) (i : DerivedCategory.Q.obj R ≅ E),
      ∀ P : RelativeDmCotangentPresentation M.toBase,
      let c := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hD M.toBase f
        (𝟙 _) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) he)
        P pot.presentation).val
      let d := (RelativeDmCotangentDescent hM hM (schemeStack_isDeligneMumford S).isAlgebraicStack hB M.toBase p
        (𝟙 _) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) M.toBase ≪≫
          eqToIso (C := M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) hf)
        P I).val
      ∃ b : pot.presentation.cotangentObject hM hD ⟶ I.cotangentObject hM hB,
        c ≫ b = d ∧ test pot.morphism (i.hom ≫ φ) b
  exact mixedAtlasTestOfBaseChange y hM hU hB hC p q π ρ comm hq
    (twoFibreProduct_squareComparison_isEquivalence p q) hρ h F eF system hc htr s hπ mark check htest

end HodgeAtoms
