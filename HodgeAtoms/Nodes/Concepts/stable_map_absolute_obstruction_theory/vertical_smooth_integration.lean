module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_relative
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_smooth
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_chart_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

open Pretriangulated Limits


open TauCeti.AlgebraicGeometry.Spaces

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the change of target along a smooth tower. An étale product
trivialization over each chart supplies all local splitting hypotheses. -/
theorem verticalSmoothIntegrationBundle
    {Y Z S : Scheme.{0}} (y : Y ⟶ S) (p : Y ⟶ Z) (b : Z ⟶ S)
    [Smooth y] [Smooth p] [Smooth b] (hf : p ≫ b = y)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack Z))
    (hS : IsDeligneMumford (schemeStack S))
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hr : IsRepresentableWith (fun _ _ _ => True) π)
    (hc : hasAffineNodalSchemeCharts π)
    (v : StackInGroupoids.Hom M (schemeStack Z))
    (ev : StackInGroupoids.Hom U (schemeStack Y))
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
      (ev.vcomp (schemeStackMap p)) (π.vcomp v))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap y))
    (ey : 𝟙 (schemeStack Y).toSchPseudofunctor ≫ schemeStackMap y ≅
      schemeStackMap p ≫ schemeStackMap b)
    (N : DifferentialStackModules U)
    [TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Ret[U])) N] :
    let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
      hY hB.isAlgebraicStack (schemeStackSmoothAtlas Z)
    let q := (dmDerivedPullbackIdentityIso (schemeStack Y) hY).inv.app
        (A₀.cotangentObject hY hS.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hY hY hS.isAlgebraicStack hB.isAlgebraicStack
        (schemeStackMap y) (schemeStackMap p) (𝟙 _) (schemeStackMap b) ey A₀ P₀).val
    let W := Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U])
      (inducedEtaleRingedToposMorphism ev hY hU)
    let E := W.obj (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) hS hY).structureMap).1
    let F := W.obj (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap p) hB hY).structureMap).1
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj E
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj F
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N
    ∀ (i : A ≅ (dmStackDerivedPullback ev hY hU).obj (A₀.cotangentObject hY hS.isAlgebraicStack))
      (z : B ≅ (dmStackDerivedPullback ev hY hU).obj (P₀.cotangentObject hY hB.isAlgebraicStack)),
    let f := i.hom ≫ (dmStackDerivedPullback ev hY hU).map q ≫ z.inv
    ∀ (X X' : D[U]) (P P' : D[M]) (l : X ⟶ X') (m : P ⟶ P')
    (d : A ⟶ X) (d' : B ⟶ X')
    (c : (dmStackDerivedPullback π hM hU).obj P ⟶ X)
    (c' : (dmStackDerivedPullback π hM hU).obj P' ⟶ X')
    [IsIso c] [IsIso c']
    [IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H P)]
    [IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H P')]
    (_ : f ≫ d' = d ≫ l)
    (_ : (dmStackDerivedPullback π hM hU).map m ≫ c' = c ≫ l)
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M]) [IsIso trace]
    (_cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (_cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (_dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (_ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (_hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) M)
    (htC : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (_hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, htC i⟩))
    (_ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (_dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    {X₀ : Scheme.{0}} (g : X₀ ⟶ S)
    (_chart : ∀ k, ∃ (V : Scheme.{0}) (a : V ⟶ Z) (_ : Etale a)
      (l : StackInGroupoids.Hom (schemeStack (T k)) (schemeStack V)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (T k)).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
        ((t k).vcomp v) (l.vcomp (schemeStackMap a))) ∧
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _),
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ V : DifferentialStackModules M,
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) V ∧
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V
    Nonempty (K ≅ (dmStackDerivedPullback v hB hM).obj
      (dmEtaleCotangentComplex (schemeStackMap b) hB hS)) ∧
    ∃ (u : R.obj (A ⊗ H) ⟶ R.obj (B ⊗ H)) (a : K ⟶ R.obj (A ⊗ H))
      (w : R.obj (B ⊗ H) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (C := D[M]) a u w ∈ distTriang (D[M]) ∧
      (DerivedCategory.homologyFunctor _ (-1)).map w = 0 ∧
      (∀ k, (dmStackDerivedPullback (t k) hM
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).map w = 0) ∧
      u ≫ universalCotangentMorphismComposite π hU hM B H X' P' d' c' trace =
        universalCotangentMorphismComposite π hU hM A H X P d c trace ≫ m := by
  intro P₀ q W E F A B H i z f X X' P P' l m d d' c c' ic ic' ig ig' hd hcomp trace itr
    cx cs dx ds hsch I T t htC hcov ct dt X₀ g chart R
  obtain ⟨a₀, w₀, ht⟩ := verticalSmoothTargetTriangle hY hB hS (schemeStackMap p)
    b (schemeStackMap y) A₀ ey
  have he := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism ev hY hU)
    (etaleNodalTargetDifferentials_isFiniteLocallyFree y hY hS)
  have he' := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism ev hY hU)
    (etaleNodalTargetDifferentials_isFiniteLocallyFree p hY hB)
  have hv := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
    (inducedEtaleRingedToposMorphism v hB hM)
    (etaleNodalTargetDifferentials_isFiniteLocallyFree b hB hS)
  let k := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism v hB hM) 0
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap b) hS hB).structureMap).1
  have hk : IsIso k := ((smoothEtaleCotangentComparison b hB hS).2.2 hM v).1
  obtain ⟨hp, hfl⟩ := nodalSchemeCharts_proper_flat_fp π hU hM hc
  have flat : IsRepresentableWith (HoldsViaSome @Flat) π :=
    ⟨hfl.1, hfl.2.1, fun T t => let ⟨R, A, hA⟩ := hfl.2.2 T t; ⟨R, A, hA.1⟩⟩
  have fp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π :=
    ⟨hfl.1, hfl.2.1, fun T t => let ⟨R, A, hA⟩ := hfl.2.2 T t; ⟨R, A, hA.2⟩⟩
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap b) hS hB
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
  have hα : IsIso α := (smoothEtaleCotangentComparison b hB hS).1
  refine ⟨_, hv, ⟨(asIso k).symm ≪≫ (dmStackDerivedPullback v hB hM).mapIso (asIso α).symm⟩,
    @verticalRelativeComparison Y Z p hY hB U M π hU hM
    hr hc E F N _ he he' hv (by infer_instance) v ev e _ (asIso k).symm _ _ a₀ q w₀ ht i z
    X X' P P' l m d d' c c' ic ic' ig ig' hd hcomp trace itr
    cx cs dx ds hp flat fp hsch I T t htC hcov ct dt ?_⟩
  intro j
  obtain ⟨V, a, ha, r, hl, u, hu⟩ := chart j
  exact ⟨V, a, r, hl, verticalTargetChartSplit p b y hf g a hY hB.isAlgebraicStack
    hS.isAlgebraicStack A₀ P₀ ey u hu⟩

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the change of target along a smooth tower. An étale product
trivialization over each chart supplies all local splitting hypotheses. -/
theorem verticalSmoothIntegration
    {Y Z S : Scheme.{0}} (y : Y ⟶ S) (p : Y ⟶ Z) (b : Z ⟶ S)
    [Smooth y] [Smooth p] [Smooth b] (hf : p ≫ b = y)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack Z))
    (hS : IsDeligneMumford (schemeStack S))
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hr : IsRepresentableWith (fun _ _ _ => True) π)
    (hc : hasAffineNodalSchemeCharts π)
    (v : StackInGroupoids.Hom M (schemeStack Z))
    (ev : StackInGroupoids.Hom U (schemeStack Y))
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
      (ev.vcomp (schemeStackMap p)) (π.vcomp v))
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap y))
    (ey : 𝟙 (schemeStack Y).toSchPseudofunctor ≫ schemeStackMap y ≅
      schemeStackMap p ≫ schemeStackMap b)
    (N : DifferentialStackModules U)
    [TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Ret[U])) N] :
    let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap p)
      hY hB.isAlgebraicStack (schemeStackSmoothAtlas Z)
    let q := (dmDerivedPullbackIdentityIso (schemeStack Y) hY).inv.app
        (A₀.cotangentObject hY hS.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hY hY hS.isAlgebraicStack hB.isAlgebraicStack
        (schemeStackMap y) (schemeStackMap p) (𝟙 _) (schemeStackMap b) ey A₀ P₀).val
    let W := Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U])
      (inducedEtaleRingedToposMorphism ev hY hU)
    let E := W.obj (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) hS hY).structureMap).1
    let F := W.obj (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap p) hB hY).structureMap).1
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj E
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj F
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N
    ∀ (i : A ≅ (dmStackDerivedPullback ev hY hU).obj (A₀.cotangentObject hY hS.isAlgebraicStack))
      (z : B ≅ (dmStackDerivedPullback ev hY hU).obj (P₀.cotangentObject hY hB.isAlgebraicStack)),
    let f := i.hom ≫ (dmStackDerivedPullback ev hY hU).map q ≫ z.inv
    ∀ (X X' : D[U]) (P P' : D[M]) (l : X ⟶ X') (m : P ⟶ P')
    (d : A ⟶ X) (d' : B ⟶ X')
    (c : (dmStackDerivedPullback π hM hU).obj P ⟶ X)
    (c' : (dmStackDerivedPullback π hM hU).obj P' ⟶ X')
    [IsIso c] [IsIso c']
    [IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H P)]
    [IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H P')]
    (_ : f ≫ d' = d ≫ l)
    (_ : (dmStackDerivedPullback π hM hU).map m ≫ c' = c ≫ l)
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M]) [IsIso trace]
    (_cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (_cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (_dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (_ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (_hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) M)
    (htC : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (_hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, htC i⟩))
    (_ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (_dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    {X₀ : Scheme.{0}} (g : X₀ ⟶ S)
    (_chart : ∀ k, ∃ (V : Scheme.{0}) (a : V ⟶ Z) (_ : Etale a)
      (l : StackInGroupoids.Hom (schemeStack (T k)) (schemeStack V)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (T k)).toSchPseudofunctor) (G := (schemeStack Z).toSchPseudofunctor))
        ((t k).vcomp v) (l.vcomp (schemeStackMap a))) ∧
      ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _),
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ V : DifferentialStackModules M,
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V
    ∃ (u : R.obj (A ⊗ H) ⟶ R.obj (B ⊗ H)) (a : K ⟶ R.obj (A ⊗ H))
      (w : R.obj (B ⊗ H) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (C := D[M]) a u w ∈ distTriang (D[M]) ∧
      (DerivedCategory.homologyFunctor _ (-1)).map w = 0 ∧
      (∀ k, (dmStackDerivedPullback (t k) hM
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).map w = 0) ∧
      u ≫ universalCotangentMorphismComposite π hU hM B H X' P' d' c' trace =
        universalCotangentMorphismComposite π hU hM A H X P d c trace ≫ m := by
  intro P₀ q W E F A B H i z f X X' P P' l m d d' c c' ic ic' ig ig' hd hcomp trace itr
    cx cs dx ds hsch I T t htC hcov ct dt X₀ g chart R
  obtain ⟨V, _, _, h⟩ := @verticalSmoothIntegrationBundle Y Z S y p b _ _ _ hf hY hB hS
    U M π hU hM hr hc v ev e A₀ ey N _ i z X X' P P' l m d d' c c' ic ic' ig ig' hd hcomp
    trace itr cx cs dx ds hsch I T t htC hcov ct dt X₀ g chart
  exact ⟨V,h⟩

end HodgeAtoms.Stack
