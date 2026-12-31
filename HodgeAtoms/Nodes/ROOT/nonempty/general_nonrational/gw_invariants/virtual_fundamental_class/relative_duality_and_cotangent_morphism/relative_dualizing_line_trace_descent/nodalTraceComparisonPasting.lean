module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalPastedOuterSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalChartLinePasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.hcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceComparisonPasting.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

/-- For the identity 2-cell on a composite `g.vcomp f`, the derived triangle comparison is
the inverse of `dmDerivedPullbackCompIso`. -/
private theorem dmEtaleDerivedTriangleComparison_refl_eq
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Y X)
    (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    dmEtaleDerivedTriangleComparison f g (g.vcomp f)
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := StackInGroupoids.toSchPseudofunctor Z)
          (G := StackInGroupoids.toSchPseudofunctor X)) (g.vcomp f))
        hY hX hZ =
      (dmDerivedPullbackCompIso f g hX hY hZ).symm := by
  obtain ⟨-, -, hvert, -, -, -, -, hCompEq⟩ :=
    HodgeAtoms.Stack.dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  let cell0 : Cell(Z,X; g.vcomp f, g.vcomp f) :=
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := StackInGroupoids.toSchPseudofunctor Z)
      (G := StackInGroupoids.toSchPseudofunctor X)) (g.vcomp f)
  have htwo_refl : dmEtaleDerivedTwoMorphism hX hZ cell0 = Iso.refl _ := by
    let e := dmEtaleDerivedTwoMorphism hX hZ cell0
    have he : e = e ≪≫ e := by
      have h := hvert hX hZ cell0 cell0
      simpa only [e, cell0, Iso.refl_trans] using h
    have h' : e ≪≫ e.symm = (e ≪≫ e) ≪≫ e.symm :=
      congrArg (fun x => x ≪≫ e.symm) he
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at h'
    exact h'.symm
  rw [dmEtaleDerivedTriangleComparison_eq, hCompEq hX hY hZ f g, htwo_refl, Iso.trans_refl]

/-- Pasting of shifted line pullbacks along a composite of two stack morphisms. -/
private theorem nodalTraceComparisonPasting_shifted
    {X Y Z : StackInGroupoids.{u}} {k : StackInGroupoids.Hom Y X}
    {l : StackInGroupoids.Hom Z Y}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (M : Mod[X]) (N : Mod[Y]) (P : Mod[Z])
    (b₁ : (P(E[k,hX,hY])).obj M ≅ N)
    (b₂ : (P(E[l,hY,hZ])).obj N ≅ P) :
    (dmDerivedPullbackCompIso k l hX hY hZ).hom.app ((Shift[X]).obj M) ≫
        (L(E[l,hY,hZ])).map (shiftedLinePullback E[k,hX,hY] M N b₁.hom) ≫
        shiftedLinePullback E[l,hY,hZ] N P b₂.hom =
      shiftedLinePullback E[l.vcomp k,hX,hZ] M P
        ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
          (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom) := by
  let A := (Shift[X]).obj M
  let B := (Shift[Y]).obj N
  let C := (Shift[Z]).obj P
  let ecomp := etaleRingedToposCompositionIso k l hX hY hZ
  let ψ := (modulePullback (Oet[Y]) (Oet[Z]) E[l,hY,hZ]).map b₁.hom ≫ b₂.hom
  let φ :=
    (CategoryTheory.Sheaf.modulePullbackCompIso.{u+1}
      (E[k,hX,hY]) (E[l,hY,hZ])).hom.app M ≫ ψ
  let cU : (L(E[k,hX,hY])).obj A ⟶ B := shiftedLinePullback E[k,hX,hY] M N b₁.hom
  let cR : (L(E[l,hY,hZ])).obj B ⟶ C := shiftedLinePullback E[l,hY,hZ] N P b₂.hom
  have htwo := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (e := ecomp) (n := -1) (M := M) (φ := φ)
  have hcomp' := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp
    (E[k,hX,hY]) (E[l,hY,hZ]) (-1) M (ψ := ψ)
  have hnat := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality
    (E[l,hY,hZ]) (-1) (M := (modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M)
    (N := N) b₁.hom
  have hdm : (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A =
      (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
        (totalPullbackCompositionComparison.{u+1}
          (E[k,hX,hY]) (E[l,hY,hZ])).hom.app A := by
    rw [dmDerivedPullbackCompIso_eq]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    rfl
  have hphi_eq : (CategoryTheory.Sheaf.modulePullbackTwoIso.{u+1} ecomp).hom.app M ≫ φ =
      (etaleModuleCompIso k l hX hY hZ).hom.app M ≫
        (modulePullback (Oet[Y]) (Oet[Z]) E[l,hY,hZ]).map b₁.hom ≫ b₂.hom := by
    change (modulePullbackTwoIso ecomp).hom.app M ≫
        ((modulePullbackCompIso (E[k,hX,hY]) (E[l,hY,hZ])).hom.app M ≫ ψ) =
      (etaleModuleCompIso k l hX hY hZ).hom.app M ≫ ψ
    rw [etaleModuleCompIso_hom_app]
    simp only [Category.assoc]
    rfl
  have htwo' : (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
      (ringedToposSinglePullbackComparison
        ((E[k,hX,hY]).comp (E[l,hY,hZ])) (-1) M) ≫
      (Shift[Z]).map φ =
    (ringedToposSinglePullbackComparison E[l.vcomp k,hX,hZ] (-1) M) ≫
      (Shift[Z]).map
        ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
          (modulePullback (Oet[Y]) (Oet[Z]) E[l,hY,hZ]).map b₁.hom ≫ b₂.hom) := by
    simpa only [hphi_eq] using htwo
  have hstep1 :
      (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map cU ≫ cR =
        (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          (L(E[l,hY,hZ])).map ((Shift[Y]).map b₁.hom) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1) N ≫
          (Shift[Z]).map b₂.hom := by
    simp only [cU, cR, shiftedLinePullback_def, Functor.map_comp, Category.assoc]
  have hstep2 :
      (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          (L(E[l,hY,hZ])).map ((Shift[Y]).map b₁.hom) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1) N ≫
          (Shift[Z]).map b₂.hom =
        (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ((L(E[l,hY,hZ])).map ((Shift[Y]).map b₁.hom) ≫
            ringedToposSinglePullbackComparison E[l,hY,hZ] (-1) N) ≫
          (Shift[Z]).map b₂.hom := by
    simp only [Category.assoc]
  have hstep3 :
      (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ((L(E[l,hY,hZ])).map ((Shift[Y]).map b₁.hom) ≫
            ringedToposSinglePullbackComparison E[l,hY,hZ] (-1) N) ≫
          (Shift[Z]).map b₂.hom =
        (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          (ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
            (Shift[Z]).map
              ((modulePullback (Oet[Y]) (Oet[Z]) E[l,hY,hZ]).map b₁.hom)) ≫
          (Shift[Z]).map b₂.hom := by
    rw [hnat]
  have hstep4 :
      (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          (ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
            (Shift[Z]).map
              ((modulePullback (Oet[Y]) (Oet[Z]) E[l,hY,hZ]).map b₁.hom)) ≫
          (Shift[Z]).map b₂.hom =
        (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
          (Shift[Z]).map ψ := by
    simp only [Category.assoc]
    rw [← Functor.map_comp]
  have hstep5 :
      (dmDerivedPullbackCompIso k l hX hY hZ).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
          (Shift[Z]).map ψ =
        (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
          (totalPullbackCompositionComparison.{u+1}
            (E[k,hX,hY]) (E[l,hY,hZ])).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
          (Shift[Z]).map ψ := by
    simp only [hdm, Category.assoc]
  have hstep6 :
      (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
          (totalPullbackCompositionComparison.{u+1}
            (E[k,hX,hY]) (E[l,hY,hZ])).hom.app A ≫
          (L(E[l,hY,hZ])).map
            (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) ≫
          ringedToposSinglePullbackComparison E[l,hY,hZ] (-1)
            ((modulePullback (Oet[X]) (Oet[Y]) E[k,hX,hY]).obj M) ≫
          (Shift[Z]).map ψ =
        (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
          (ringedToposSinglePullbackComparison
            ((E[k,hX,hY]).comp (E[l,hY,hZ])) (-1) M) ≫
          (Shift[Z]).map φ := by
    rw [← hcomp']
  have hfinal :
      (totalPullbackTwoMorphismComparison.{u+1} ecomp).hom.app A ≫
          (ringedToposSinglePullbackComparison
            ((E[k,hX,hY]).comp (E[l,hY,hZ])) (-1) M) ≫
          (Shift[Z]).map φ =
        shiftedLinePullback E[l.vcomp k,hX,hZ] M P
          ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
            (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom) := by
    rw [htwo']
    exact (HodgeAtoms.shiftedLinePullback_def (E[l.vcomp k,hX,hZ]) M P
      ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
        (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom)).symm
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans (hstep6.trans hfinal)))))

/-- Pasting of the derived trace base-change maps along two composable squares. -/
private theorem nodalTraceComparisonPasting_derived
    {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g])
    (curveCell : Cell(Z,X; l.vcomp k, l.vcomp k))
    (baseCell : Cell(V,S; h.vcomp g, h.vcomp g))
    (hcurveCell : curveCell = @Iso.refl _
      (Pseudofunctor.StrongTrans.homCategory
        (F := StackInGroupoids.toSchPseudofunctor Z)
        (G := StackInGroupoids.toSchPseudofunctor X)) (l.vcomp k))
    (hbaseCell : baseCell = @Iso.refl _
      (Pseudofunctor.StrongTrans.homCategory
        (F := StackInGroupoids.toSchPseudofunctor V)
        (G := StackInGroupoids.toSchPseudofunctor S)) (h.vcomp g))
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell sq =
      (Pseudofunctor.StrongTrans.associator l k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator l p g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator q h g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseCell)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (M : Mod[X]) (N : Mod[Y]) (P : Mod[Z])
    (b₁ : (P(E[k,hX,hY])).obj M ≅ N)
    (b₂ : (P(E[l,hY,hZ])).obj N ≅ P) :
    (dmDerivedPullbackCompIso g h hS hT hV).hom.app (nodalLineImage f hX hS M) ≫
        (L(E[h,hT,hV])).map
          (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
            sq₁ M N b₁.hom) ≫
        nodalCartesianTraceBaseChange (hX := hY) (hS := hT) (hY := hZ) (hT := hV)
          sq₂ N P b₂.hom =
      nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hZ) (hT := hV)
        sq M P
        ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
          (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom) := by
  have htri_inv (K) :
      (dmEtaleDerivedTriangleComparison g h (h.vcomp g) baseCell hT hS hV).inv.app K =
        (dmDerivedPullbackCompIso g h hS hT hV).hom.app K := by
    rw [hbaseCell, dmEtaleDerivedTriangleComparison_refl_eq g h hS hT hV]
    rfl
  have htri_k_inv :
      (dmEtaleDerivedTriangleComparison k l (l.vcomp k) curveCell hY hX hZ).inv.app ((Shift[X]).obj M) =
        (dmDerivedPullbackCompIso k l hX hY hZ).hom.app ((Shift[X]).obj M) := by
    rw [hcurveCell, dmEtaleDerivedTriangleComparison_refl_eq k l hX hY hZ]
    rfl
  have hhc' :
      (dmEtaleDerivedTriangleComparison k l (l.vcomp k) curveCell hY hX hZ).inv.app
          ((Shift[X]).obj M) ≫
        (L(E[l,hY,hZ])).map (shiftedLinePullback E[k,hX,hY] M N b₁.hom) ≫
        shiftedLinePullback E[l,hY,hZ] N P b₂.hom =
      shiftedLinePullback E[l.vcomp k,hX,hZ] M P
        ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
          (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom) := by
    rw [htri_k_inv]
    exact nodalTraceComparisonPasting_shifted hX hY hZ M N P b₁ b₂
  have hcoe := nodalCartesianCoefficientComparison_paste
    (X := X) (S := S) (Y := Y) (T := T) (Z := Z) (W := V)
    (f := f) (k := k) (g := g) (q := p) (i := l) (j := h) (r := q)
    (kOuter := l.vcomp k) (gOuter := h.vcomp g)
    sq₁ sq₂ sq curveCell baseCell hcoh
    hX hS hY hT hZ hV
    (B := (Shift[X]).obj M) (B₁ := (Shift[Y]).obj N) (B₂ := (Shift[Z]).obj P)
    (shiftedLinePullback E[k,hX,hY] M N b₁.hom)
    (shiftedLinePullback E[l,hY,hZ] N P b₂.hom)
    (shiftedLinePullback E[l.vcomp k,hX,hZ] M P
      ((etaleModuleCompIso k l hX hY hZ).hom.app M ≫
        (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom))
    hhc'
  rw [htri_inv] at hcoe
  simp only [nodalCartesianTraceBaseChange_def]
  simp only [Functor.map_comp, Category.assoc] at hcoe ⊢
  exact hcoe

/-- Abstract categorical diagram chase showing that pasting two trace-intertwining derived
maps along a pullback compositor preserves the trace intertwining equation. -/
private theorem trace_pasting_chase
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (Lg : C₁ ⥤ C₂) (Lh : C₂ ⥤ C₃) (Lhg : C₁ ⥤ C₃)
    (α : Lhg ⟶ Lg ⋙ Lh)
    {A U₁ : C₁} {B U₂ : C₂} {C U₃ : C₃}
    (t₁ : A ⟶ U₁) (t₂ : B ⟶ U₂) (t₃ : C ⟶ U₃)
    (tr₁ : Lg.obj A ⟶ B) (tr₂ : Lh.obj B ⟶ C) (tr' : Lhg.obj A ⟶ C)
    (u_g : Lg.obj U₁ ⟶ U₂) (u_h : Lh.obj U₂ ⟶ U₃) (u_hg : Lhg.obj U₁ ⟶ U₃)
    (hderived : α.app A ≫ Lh.map tr₁ ≫ tr₂ = tr')
    (htr₁ : tr₁ ≫ t₂ = Lg.map t₁ ≫ u_g)
    (htr₂ : tr₂ ≫ t₃ = Lh.map t₂ ≫ u_h)
    (hunit : α.app U₁ ≫ Lh.map u_g ≫ u_h = u_hg) :
    tr' ≫ t₃ = Lhg.map t₁ ≫ u_hg := by
  calc
    tr' ≫ t₃
      = (α.app A ≫ Lh.map tr₁ ≫ tr₂) ≫ t₃ := by rw [← hderived]
    _ = α.app A ≫ Lh.map tr₁ ≫ (tr₂ ≫ t₃) := by simp only [Category.assoc]
    _ = α.app A ≫ Lh.map tr₁ ≫ (Lh.map t₂ ≫ u_h) := by rw [htr₂]
    _ = α.app A ≫ Lh.map (tr₁ ≫ t₂) ≫ u_h := by
          simp only [Functor.map_comp, Category.assoc]
    _ = α.app A ≫ Lh.map (Lg.map t₁ ≫ u_g) ≫ u_h := by rw [htr₁]
    _ = (α.app A ≫ (Lg ⋙ Lh).map t₁) ≫ Lh.map u_g ≫ u_h := by
          simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
    _ = (Lhg.map t₁ ≫ α.app U₁) ≫ Lh.map u_g ≫ u_h := by
          rw [← α.naturality t₁]
    _ = Lhg.map t₁ ≫ (α.app U₁ ≫ Lh.map u_g ≫ u_h) := by
          simp only [Category.assoc]
    _ = Lhg.map t₁ ≫ u_hg := by rw [hunit]

/-- Reassociating the composite line comparison along a triple pullback using the module
compositor associativity and naturality. -/
private theorem nodalTraceComparisonPasting_chart_step1
    {X Y Z W₀ : StackInGroupoids.{u}} {k : StackInGroupoids.Hom Y X}
    {l : StackInGroupoids.Hom Z Y} {r : StackInGroupoids.Hom W₀ Z}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W₀)
    {M : Mod[X]} {N : Mod[Y]} {P : Mod[Z]} {E : Mod[W₀]}
    (b₁ : (P(E[k,hX,hY])).obj M ≅ N)
    (b₂ : (P(E[l,hY,hZ])).obj N ≅ P)
    (chartW : (P(E[r,hZ,hW])).obj P ⟶ E) :
    (etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW).hom.app M ≫
        ((etaleModuleCompIso (l.vcomp k) r hX hZ hW).hom.app M ≫
          (P(E[r,hZ,hW])).map
            (((etaleModuleCompIso k l hX hY hZ).app M ≪≫
              (P(E[l,hY,hZ])).mapIso b₁ ≪≫ b₂).hom) ≫
          chartW) =
      (etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
        ((P(E[r.vcomp l,hY,hW])).map b₁.hom ≫
          ((etaleModuleCompIso l r hY hZ hW).hom.app N ≫
            (P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) := by
  have hassoc_iso := etaleModuleCompIso_assoc (k := k) (l := l) (r := r) hX hY hZ hW
  have hassoc := congrArg (fun e => e.hom.app M) hassoc_iso
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.comp_id] at hassoc
  have hnat := (etaleModuleCompIso l r hY hZ hW).hom.naturality b₁.hom
  calc
    (etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW).hom.app M ≫
        ((etaleModuleCompIso (l.vcomp k) r hX hZ hW).hom.app M ≫
          (P(E[r,hZ,hW])).map
            (((etaleModuleCompIso k l hX hY hZ).app M ≪≫
              (P(E[l,hY,hZ])).mapIso b₁ ≪≫ b₂).hom) ≫
          chartW)
      = ((etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW).hom.app M ≫
          (etaleModuleCompIso (l.vcomp k) r hX hZ hW).hom.app M ≫
          (P(E[r,hZ,hW])).map ((etaleModuleCompIso k l hX hY hZ).hom.app M)) ≫
        ((P(E[r,hZ,hW])).map ((P(E[l,hY,hZ])).map b₁.hom) ≫
          ((P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) := by
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    _ = ((etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
          (etaleModuleCompIso l r hY hZ hW).hom.app ((P(E[k,hX,hY])).obj M)) ≫
        ((P(E[r,hZ,hW])).map ((P(E[l,hY,hZ])).map b₁.hom) ≫
          ((P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) := by
        rw [← hassoc]
    _ = (etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
        (((etaleModuleCompIso l r hY hZ hW).hom.app ((P(E[k,hX,hY])).obj M) ≫
          (P(E[r,hZ,hW])).map ((P(E[l,hY,hZ])).map b₁.hom)) ≫
          ((P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) := by
        simp only [Category.assoc]
    _ = (etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
        (((P(E[r.vcomp l,hY,hW])).map b₁.hom ≫
          (etaleModuleCompIso l r hY hZ hW).hom.app N) ≫
          ((P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) :=
        congrArg (fun m => _ ≫ (m ≫ _)) hnat.symm
    _ = (etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
        ((P(E[r.vcomp l,hY,hW])).map b₁.hom ≫
          ((etaleModuleCompIso l r hY hZ hW).hom.app N ≫
            (P(E[r,hZ,hW])).map b₂.hom ≫ chartW)) := by
        simp only [Category.assoc]

/-- Cancelling a natural isomorphism component on the left of a morphism equality. -/
private theorem eq_of_iso_app_comp_eq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) {Y : D} {f g : G.obj X ⟶ Y}
    (h : e.hom.app X ≫ f = e.hom.app X ≫ g) : f = g := by
  have h' := congrArg (fun m => e.inv.app X ≫ m) h
  simpa only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using h'

/-- Unpacking `lineBaseChangeOnChart` directly into the chart line equation on the composite
nodal scheme chart. -/
private theorem lineBaseChangeOnChart_chart_eq
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {tr : SchemeNodalTraceFamily.{u}}
    (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (D : NodalTraceDescent f hX hS tr)
    (D' : NodalTraceDescent p hY hT tr)
    (b : (P(E[k,hX,hY])).obj D.data.line ≅ D'.data.line)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a])
    (hchart : D.lineBaseChangeOnChart D' sq b V outer)
    (houter : cartesianSquareCell outer = (@asIso _ _ _ _
      (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell V.cartesian).hom))) :
    (etaleModuleCompIso k V.toCurve hX hY (DM[V.curve])).hom.app D.data.line ≫
        (P(E[V.toCurve,hY,DM[V.curve]])).map b.hom ≫ (D'.data.chart V).line.hom =
      (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
        V.toBase.vcomp a, V.toCurve.vcomp k, V.family, V.prestable, outer⟩).line.hom :=
  ((NodalTraceDescent.lineBaseChangeOnChart_iff D D' sq b V outer).mp hchart houter).trans
    (NodalTraceDescent.lineOnCompositeChart_eq D V outer)

/-- Assembling the pasted chart line identification from the two square chart equations and
the associator chart pasting identity. -/
private theorem nodalTraceComparisonPasting_chart_assemble
    {X Y Z W₀ : StackInGroupoids.{u}} {k : StackInGroupoids.Hom Y X}
    {l : StackInGroupoids.Hom Z Y} {r : StackInGroupoids.Hom W₀ Z}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W₀)
    {M : Mod[X]} {N : Mod[Y]} {P : Mod[Z]} {E : Mod[W₀]}
    (b₁ : (P(E[k,hX,hY])).obj M ≅ N)
    (b₂ : (P(E[l,hY,hZ])).obj N ≅ P)
    (chartW : (P(E[r,hZ,hW])).obj P ⟶ E)
    (chartU₂ : (P(E[r.vcomp l,hY,hW])).obj N ⟶ E)
    (chartU : (P(E[(r.vcomp l).vcomp k,hX,hW])).obj M ⟶ E)
    (chartV : (P(E[r.vcomp (l.vcomp k),hX,hW])).obj M ⟶ E)
    (hN₂ : (etaleModuleCompIso l r hY hZ hW).hom.app N ≫
        (P(E[r,hZ,hW])).map b₂.hom ≫ chartW = chartU₂)
    (hN₁ : (etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M ≫
        (P(E[r.vcomp l,hY,hW])).map b₁.hom ≫ chartU₂ = chartU)
    (hpast : (etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW).hom.app M ≫
        chartV = chartU) :
    (etaleModuleCompIso (l.vcomp k) r hX hZ hW).hom.app M ≫
        (P(E[r,hZ,hW])).map
          (((etaleModuleCompIso k l hX hY hZ).app M ≪≫
            (P(E[l,hY,hZ])).mapIso b₁ ≪≫ b₂).hom) ≫
        chartW =
      chartV := by
  apply eq_of_iso_app_comp_eq
    (etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW) M
  have hc1 := nodalTraceComparisonPasting_chart_step1 hX hY hZ hW b₁ b₂ chartW
  have hc2 := whisker_eq
    ((etaleModuleCompIso k (r.vcomp l) hX hY hW).hom.app M)
    (whisker_eq ((P(E[r.vcomp l,hY,hW])).map b₁.hom) hN₂)
  exact hc1.trans (hc2.trans (hN₁.trans hpast.symm))

set_option backward.isDefEq.respectTransparency true in
/-- The composite line comparison satisfies the chart identification on every nodal scheme
chart of the final base change. -/
private theorem nodalTraceComparisonPasting_chart
    {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    {tr : SchemeNodalTraceFamily.{u}}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g])
    (hcell : cartesianSquareCell sq =
      (@asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)
        (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
          (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
    (δ : NodalTraceDescent f hX hS tr)
    (δ' : NodalTraceDescent p hY hT tr)
    (δ'' : NodalTraceDescent q hZ hV tr)
    (b₁ : (P(E[k,hX,hY])).obj δ.data.line ≅ δ'.data.line)
    (b₂ : (P(E[l,hY,hZ])).obj δ'.data.line ≅ δ''.data.line)
    (hb₁chart : ∀ (U : NodalSchemeChart p)
      (outer : Square[(schemeStack U.curve).toSchPseudofunctor;
        U.toCurve.vcomp k, schemeStackMap U.family; f, U.toBase.vcomp g]),
      δ.lineBaseChangeOnChart δ' sq₁ b₁ U outer)
    (hb₂chart : ∀ (W : NodalSchemeChart q)
      (outer : Square[(schemeStack W.curve).toSchPseudofunctor;
        W.toCurve.vcomp l, schemeStackMap W.family; p, W.toBase.vcomp h]),
      δ'.lineBaseChangeOnChart δ'' sq₂ b₂ W outer) :
    ∀ (W : NodalSchemeChart q)
      (outer : Square[(schemeStack W.curve).toSchPseudofunctor;
        W.toCurve.vcomp (l.vcomp k), schemeStackMap W.family; f, W.toBase.vcomp (h.vcomp g)]),
      δ.lineBaseChangeOnChart δ'' sq
        ((etaleModuleCompIso k l hX hY hZ).app δ.data.line ≪≫
          (P(E[l,hY,hZ])).mapIso b₁ ≪≫ b₂) W outer := by
  intro W outer
  rw [NodalTraceDescent.lineBaseChangeOnChart_iff]
  intro houter
  obtain ⟨outer₂, houter₂⟩ := nodalPastedOuterSquare sq₂ W
  obtain ⟨outer₁, houter₁⟩ := nodalPastedOuterSquare sq₁
    ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      W.toBase.vcomp h, W.toCurve.vcomp l, W.family, W.prestable, outer₂⟩
  have hu : (cartesianSquareCell outer₁).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom
        (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
          (cartesianSquareCell sq₂).hom (cartesianSquareCell W.cartesian).hom) := by
    rw [houter₁]
    change (asIso (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell outer₂).hom)).hom = _
    rw [houter₂]
    rfl
  have hv : (cartesianSquareCell outer).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
          (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)
        (cartesianSquareCell W.cartesian).hom := by
    rw [houter, hcell]
    rfl
  have hpast := nodalChartLinePasting δ W sq₁ sq₂ outer₁ outer hu hv
  have hN₂ := lineBaseChangeOnChart_chart_eq sq₂ hY hT hZ hV δ' δ'' b₂ W outer₂
    (hb₂chart W outer₂) houter₂
  have hN₁ := lineBaseChangeOnChart_chart_eq sq₁ hX hS hY hT δ δ' b₁
    ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      W.toBase.vcomp h, W.toCurve.vcomp l, W.family, W.prestable, outer₂⟩ outer₁
    (hb₁chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      W.toBase.vcomp h, W.toCurve.vcomp l, W.family, W.prestable, outer₂⟩ outer₁) houter₁
  dsimp only at hN₁
  have hres := nodalTraceComparisonPasting_chart_assemble
    (X := X) (Y := Y) (Z := Z) (W₀ := schemeStack W.curve)
    (k := k) (l := l) (r := W.toCurve)
    hX hY hZ (DM[W.curve])
    (M := δ.data.line) (N := δ'.data.line) (P := δ''.data.line) (E := W.etaleLine)
    b₁ b₂
    (δ''.data.chart W).line.hom
    (δ'.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      W.toBase.vcomp h, W.toCurve.vcomp l, W.family, W.prestable, outer₂⟩).line.hom
    (δ.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      (W.toBase.vcomp h).vcomp g, (W.toCurve.vcomp l).vcomp k, W.family, W.prestable,
      outer₁⟩).line.hom
    (δ.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
      W.toBase.vcomp (h.vcomp g), W.toCurve.vcomp (l.vcomp k), W.family, W.prestable,
      outer⟩).line.hom
    (by with_reducible exact hN₂)
    (by with_reducible exact hN₁)
    (by with_reducible exact hpast)
  with_reducible
    exact hres.trans (NodalTraceDescent.lineOnCompositeChart_eq
      (Y := Z) (T := V) (a := h.vcomp g) (k := l.vcomp k) (p := q) δ W outer).symm

/-- For two horizontally composable squares and the outer square with the pasted cell, the two successive line comparisons and the two successive derived trace comparisons equal the outer ones after the respective pullback compositors. -/
theorem nodalTraceComparisonPasting (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    (descent : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S), hasAffineNodalSchemeCharts f →
    NodalTraceDescent f hX hS tr)
    (lineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}, Square[Y.toSchPseudofunctor; k, p; f, a] →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      (P(E[k,hX,hY])).obj (descent f hX hS hf).data.line ≅ (descent p hY hT hp).data.line)
    (traceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    IsIso traceMap ∧ traceMap ≫ D'.trace =
      (L(E[a,hS,hT])).map D.trace ≫ etaleStructureSheafPullback a hS hT)
    (normalizedLineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
    (descent f hX hS hf).lineBaseChangeOnChart (descent p hY hT hp) sq
      (lineBaseChange sq hX hS hY hT hf hp) V outer) :
    ∀ {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g]),
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom
    cartesianSquareCell sq = (@asIso _ _ _ _ pasted
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
      (hq : hasAffineNodalSchemeCharts q),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let D'' := (descent q hZ hV hq).data
      let b₁ := lineBaseChange sq₁ hX hS hY hT hf hp
      let b₂ := lineBaseChange sq₂ hY hT hZ hV hp hq
      let b := lineBaseChange sq hX hS hZ hV hf hq
      (etaleModuleCompIso k l hX hY hZ).hom.app D.line ≫
        (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom = b.hom ∧
      (dmDerivedPullbackCompIso g h hS hT hV).hom.app (nodalLineImage f hX hS D.line) ≫
          (L(E[h,hT,hV])).map
            (nodalCartesianTraceBaseChange sq₁ D.line D'.line b₁.hom) ≫
          nodalCartesianTraceBaseChange sq₂ D'.line D''.line b₂.hom =
        nodalCartesianTraceBaseChange sq D.line D''.line b.hom := by
  classical
  let _ := htr
  intro X S Y T Z V f g k p h l q sq₁ sq₂ sq pasted hcell
    hX hS hY hT hZ hV hf hp hq
  let δ : NodalTraceDescent f hX hS tr := descent f hX hS hf
  let δ' : NodalTraceDescent p hY hT tr := descent p hY hT hp
  let δ'' : NodalTraceDescent q hZ hV tr := descent q hZ hV hq
  let D : NodalTraceData f hX hS tr := δ.data
  let D' : NodalTraceData p hY hT tr := δ'.data
  let D'' : NodalTraceData q hZ hV tr := δ''.data
  let b₁ := lineBaseChange sq₁ hX hS hY hT hf hp
  let b₂ := lineBaseChange sq₂ hY hT hZ hV hp hq
  let b := lineBaseChange sq hX hS hZ hV hf hq
  let b'hom : (P(E[l.vcomp k,hX,hZ])).obj D.line ⟶ D''.line :=
    (etaleModuleCompIso k l hX hY hZ).hom.app D.line ≫
      (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom
  let b' : (P(E[l.vcomp k,hX,hZ])).obj D.line ≅ D''.line :=
    (etaleModuleCompIso k l hX hY hZ).app D.line ≪≫
      (P(E[l,hY,hZ])).mapIso b₁ ≪≫ b₂
  have hb'hom : b'.hom = b'hom := rfl
  let tr₁ := nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hY) (hT := hT)
    sq₁ D.line D'.line b₁.hom
  let tr₂ := nodalCartesianTraceBaseChange (hX := hY) (hS := hT) (hY := hZ) (hT := hV)
    sq₂ D'.line D''.line b₂.hom
  let trO := nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hZ) (hT := hV)
    sq D.line D''.line b.hom
  have htr₁_eq : tr₁ ≫ D'.trace =
      (L(E[g,hS,hT])).map D.trace ≫ etaleStructureSheafPullback g hS hT := by
    simpa only [tr₁, D, D', δ, δ', b₁] using (traceBaseChange sq₁ hX hS hY hT hf hp).2
  have htr₂_eq : tr₂ ≫ D''.trace =
      (L(E[h,hT,hV])).map D'.trace ≫ etaleStructureSheafPullback h hT hV := by
    simpa only [tr₂, D', D'', δ', δ'', b₂] using (traceBaseChange sq₂ hY hT hZ hV hp hq).2
  have htr_eq : trO ≫ D''.trace = (L(E[h.vcomp g,hS,hV])).map D.trace ≫
      etaleStructureSheafPullback (h.vcomp g) hS hV := by
    simpa only [trO, D, D'', δ, δ'', b] using (traceBaseChange sq hX hS hZ hV hf hq).2
  have htr_iso : IsIso trO := by
    simpa only [trO, D, D'', δ, δ'', b] using (traceBaseChange sq hX hS hZ hV hf hq).1
  let curveCell : Cell(Z,X; l.vcomp k, l.vcomp k) :=
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := StackInGroupoids.toSchPseudofunctor Z)
      (G := StackInGroupoids.toSchPseudofunctor X)) (l.vcomp k)
  let baseCell : Cell(V,S; h.vcomp g, h.vcomp g) :=
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := StackInGroupoids.toSchPseudofunctor V)
      (G := StackInGroupoids.toSchPseudofunctor S)) (h.vcomp g)
  have hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        curveCell f ≪≫ cartesianSquareCell sq =
      (Pseudofunctor.StrongTrans.associator l k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator l p g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator q h g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseCell := by
    have hwR : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f =
        Iso.refl _ := by
      apply Iso.ext
      simp only [Bicategory.whiskerRightIso_hom, curveCell, Iso.refl_hom,
        Bicategory.id_whiskerRight]
    have hwL : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseCell =
        Iso.refl _ := by
      apply Iso.ext
      simp only [Bicategory.whiskerLeftIso_hom, baseCell, Iso.refl_hom,
        Bicategory.whiskerLeft_id]
    have hpaste := rightAdjointSquare_hcomp_iso_paste
      (α := cartesianSquareCell sq₁) (β := cartesianSquareCell sq₂)
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)
    calc
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫ cartesianSquareCell sq
        = (Iso.refl _) ≪≫ cartesianSquareCell sq := by rw [hwR]
      _ = cartesianSquareCell sq := Iso.refl_trans _
      _ = @asIso _ _ _ _ (Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
            (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)
          (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
            (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom) := hcell
      _ = (Pseudofunctor.StrongTrans.associator l k f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l (cartesianSquareCell sq₁) ≪≫
            (Pseudofunctor.StrongTrans.associator l p g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
            Pseudofunctor.StrongTrans.associator q h g) := hpaste
      _ = (Pseudofunctor.StrongTrans.associator l k f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l (cartesianSquareCell sq₁) ≪≫
            (Pseudofunctor.StrongTrans.associator l p g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
            Pseudofunctor.StrongTrans.associator q h g) ≪≫ Iso.refl _ :=
          (Iso.trans_refl _).symm
      _ = (Pseudofunctor.StrongTrans.associator l k f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l (cartesianSquareCell sq₁) ≪≫
            (Pseudofunctor.StrongTrans.associator l p g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
            Pseudofunctor.StrongTrans.associator q h g) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseCell := by
          rw [hwL]
          rfl
  have hderived_b' :
      (dmDerivedPullbackCompIso g h hS hT hV).hom.app (nodalLineImage f hX hS D.line) ≫
          (L(E[h,hT,hV])).map tr₁ ≫ tr₂ =
        nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hZ) (hT := hV)
          sq D.line D''.line b'.hom := by
    rw [hb'hom]
    have h := nodalTraceComparisonPasting_derived sq₁ sq₂ sq curveCell baseCell
      rfl rfl hcoh
      hX hS hY hT hZ hV D.line D'.line D''.line b₁ b₂
    simpa only [tr₁, tr₂, b'hom] using h
  have hb'chart : ∀ (W : NodalSchemeChart q)
      (outer : Square[(schemeStack W.curve).toSchPseudofunctor;
        W.toCurve.vcomp (l.vcomp k), schemeStackMap W.family; f, W.toBase.vcomp (h.vcomp g)]),
      δ.lineBaseChangeOnChart δ'' sq b' W outer :=
    nodalTraceComparisonPasting_chart sq₁ sq₂ sq hcell hX hS hY hT hZ hV
      δ δ' δ'' b₁ b₂
      (normalizedLineBaseChange sq₁ hX hS hY hT hf hp)
      (normalizedLineBaseChange sq₂ hY hT hZ hV hp hq)
  have hunit_paste :
      (dmDerivedPullbackCompIso g h hS hT hV).hom.app
          ((DerivedCategory.singleFunctor (Mod[S]) 0).obj
            (SheafOfModules.unit (ringCatSheaf (Oet[S])))) ≫
          (L(E[h,hT,hV])).map (etaleStructureSheafPullback g hS hT) ≫
          etaleStructureSheafPullback h hT hV =
        etaleStructureSheafPullback (h.vcomp g) hS hV := by
    have hp := etaleStructureSheafPullback_paste g h (h.vcomp g) baseCell hT hS hV
    rw [dmEtaleDerivedTriangleComparison_refl_eq g h hS hT hV] at hp
    change (dmDerivedPullbackCompIso g h hS hT hV).inv.app _ ≫ _ = _ at hp
    rw [← hp, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hb'tr : nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hZ) (hT := hV)
        sq D.line D''.line b'.hom ≫ D''.trace =
      (L(E[h.vcomp g,hS,hV])).map D.trace ≫ etaleStructureSheafPullback (h.vcomp g) hS hV :=
    trace_pasting_chase
      (L(E[g,hS,hT]))
      (L(E[h,hT,hV]))
      (L(E[h.vcomp g,hS,hV]))
      (dmDerivedPullbackCompIso g h hS hT hV).hom
      D.trace D'.trace D''.trace
      tr₁ tr₂
      (nodalCartesianTraceBaseChange (hX := hX) (hS := hS) (hY := hZ) (hT := hV)
        sq D.line D''.line b'.hom)
      (etaleStructureSheafPullback g hS hT)
      (etaleStructureSheafPullback h hT hV)
      (etaleStructureSheafPullback (h.vcomp g) hS hV)
      hderived_b' htr₁_eq htr₂_eq hunit_paste
  have hb_eq : b' = b :=
    nodalLineBaseChangeUniqueOfChartTrace sq hX hS hZ hV δ δ'' b b'
      (normalizedLineBaseChange sq hX hS hZ hV hf hq) htr_eq htr_iso hb'chart hb'tr
  have hhom : b'hom = b.hom := by
    rw [← hb'hom, congrArg Iso.hom hb_eq]
  constructor
  · exact hhom
  · have h := hderived_b'
    rw [show b'.hom = b.hom from congrArg Iso.hom hb_eq] at h
    exact h

end HodgeAtoms
