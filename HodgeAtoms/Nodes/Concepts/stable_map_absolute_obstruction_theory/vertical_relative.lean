module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_coefficient
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_morphism
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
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
/-- Integrate the target comparison on the universal curve. The same arrow
appears in the distinguished triangle and in the comparison of obstruction
morphisms. Local splitting is required only on target charts. -/
theorem verticalRelativeComparison
    {Y S : Scheme.{0}} (p : Y ⟶ S)
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsDeligneMumford (schemeStack S))
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hr : IsRepresentableWith (fun _ _ _ => True) π)
    (hc : hasAffineNodalSchemeCharts π)
    (E F N : DifferentialStackModules U) (V : DifferentialStackModules M)
    (he : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U])) E)
    (hf' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[U])) F)
    (hv : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) V)
    [TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Ret[U])) N] :
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj E
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj F
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj N
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj V
    ∀ (v : StackInGroupoids.Hom M (schemeStack S))
      (ev : StackInGroupoids.Hom U (schemeStack Y))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
        (ev.vcomp (schemeStackMap p)) (π.vcomp v))
      (L : D[schemeStack S]) (_ : K ≅ (dmStackDerivedPullback v hS hM).obj L)
      {A₀ B₀ : D[schemeStack Y]}
      (a₀ : (dmStackDerivedPullback (schemeStackMap p) hS hY).obj L ⟶ A₀)
      (q : A₀ ⟶ B₀)
      (w₀ : B₀ ⟶ ((dmStackDerivedPullback (schemeStackMap p) hS hY).obj L)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk (C := D[schemeStack Y]) a₀ q w₀ ∈ distTriang (D[schemeStack Y]))
      (i : A ≅ (dmStackDerivedPullback ev hY hU).obj A₀)
      (z : B ≅ (dmStackDerivedPullback ev hY hU).obj B₀),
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
    (_hp : IsProperStack π)
    (_hf : IsRepresentableWith (HoldsViaSome @Flat) π)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π)
    (_hsch : ∀ (V : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack V) M),
      ∃ (R : SpaceRep π v) (U : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj U))
    {I : Type*} (T : I → Scheme.{0}) (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) M)
    (htC : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (_hcov : (etaleTopology M.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, htC i⟩))
    (_ct : ∀ i, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T i))))
    (_dt : ∀ i, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T i)))
    (_hchart : ∀ j, ∃ (Z : Scheme.{0}) (a : Z ⟶ S)
        (b : StackInGroupoids.Hom (schemeStack (T j)) (schemeStack Z)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack (T j)).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
        ((t j).vcomp v) (b.vcomp (schemeStackMap a))) ∧
      IsSplitEpi ((dmStackDerivedPullback (schemeStackMap (pullback.fst p a)) hY
        (schemeStack_isDeligneMumford _)).map q)),
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ (u : R.obj (A ⊗ H) ⟶ R.obj (B ⊗ H)) (a : K ⟶ R.obj (A ⊗ H))
      (w : R.obj (B ⊗ H) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (C := D[M]) a u w ∈ distTriang (D[M]) ∧
      (DerivedCategory.homologyFunctor _ (-1)).map w = 0 ∧
      (∀ k, (dmStackDerivedPullback (t k) hM
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (T k)))).map w = 0) ∧
      u ≫ universalCotangentMorphismComposite π hU hM B H X' P' d' c' trace =
        universalCotangentMorphismComposite π hU hM A H X P d c trace ≫ m := by
  intro A B H K v ev e L k A₀ B₀ a₀ q w₀ ht i z f X X' P P' l m d d' c c'
    ic ic' ig ig' hd hcomp trace itr cx cs dx ds hp hf hfp hsch I T t htC hcov ct dt hchart R
  obtain ⟨⟨g, h, tr⟩, split⟩ := verticalCoefficientTriangle hU hM hY hS π v ev
    (schemeStackMap p) e L K k a₀ q w₀ ht i z
  have hs : ∀ j (hP : IsDeligneMumford (twoFibreProductStack π (t j))),
      let r := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π (t j)
      IsSplitEpi ((dmStackDerivedPullback r hU hP).map f) := by
    intro j hP r
    obtain ⟨Z, a, b, ⟨δ⟩, ha⟩ := hchart j
    obtain ⟨u, ⟨hu⟩⟩ := verticalEvaluationChartLift π ev v p a (t j) b e δ
    exact split hP (schemeStack_isDeligneMumford _) r (schemeStackMap (pullback.fst p a)) u hu ha
  obtain ⟨a, w, rel, edge, edge'⟩ := verticalBundleObstructionTriangle π hU hM hr hc E F N V
    he hf' hv f g h tr trace cx cs dx ds hp hf hfp hsch T t htC hcov ct dt hs
  exact ⟨R.map (f ▷ H), a, w, rel, edge, edge', verticalObstructionMorphism π hU hM
    A B H X X' P P' f l m d d' c c' trace hd hcomp⟩

end HodgeAtoms.Stack
