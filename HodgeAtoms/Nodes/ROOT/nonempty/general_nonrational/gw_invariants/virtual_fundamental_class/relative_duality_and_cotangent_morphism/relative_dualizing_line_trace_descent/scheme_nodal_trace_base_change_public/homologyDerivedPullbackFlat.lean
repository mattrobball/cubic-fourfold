module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompIsoOnHomotopyCategory
import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.TrianglesComparison
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback pullbackComp)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)
local notation "Pc[" f "]" =>
  Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ)
local notation "D[" f "]" => (Scheme.Modules.pullback f).mapDerivedCategory

/-- The chase behind the compatibility with composition. -/
private theorem comp_chase {A B : Type*} [Category* A] [Category* B]
    (Lf Df : B ⥤ A) (γf : Lf ⟶ Df) {e a : A} {b₀ b₁ b₂ b₃ : B} {x y z w v : A}
    (c : Lf.obj b₀ ⟶ e) (g3 : e ⟶ a) (φ3 : a ⟶ v)
    (g2 : b₀ ⟶ b₁) (φ2 : b₁ ⟶ b₂) (α2 : b₀ ⟶ b₃) (r2 : b₃ ⟶ b₂)
    (φ1 : Df.obj b₂ ⟶ x) (cc : x ⟶ v) (D' : Df.obj b₁ ⟶ a)
    (α1 : Lf.obj b₂ ⟶ y) (r1 : y ⟶ x) (α1' : Lf.obj b₃ ⟶ z) (r2' : z ⟶ y)
    (α3 : e ⟶ w) (r3 : w ⟶ v) (cp : z ⟶ w)
    (h3 : g3 ≫ φ3 = α3 ≫ r3) (h2 : g2 ≫ φ2 = α2 ≫ r2) (h1 : γf.app b₂ ≫ φ1 = α1 ≫ r1)
    (hc : c ≫ α3 = Lf.map α2 ≫ α1' ≫ cp) (hD : D' ≫ φ3 = Df.map φ2 ≫ φ1 ≫ cc)
    (hn : Lf.map r2 ≫ α1 = α1' ≫ r2') (hq : cp ≫ r3 = r2' ≫ r1 ≫ cc) :
    (c ≫ g3) ≫ φ3 = (Lf.map g2 ≫ γf.app b₁ ≫ D') ≫ φ3 := by
  have e1 : (c ≫ g3) ≫ φ3 = Lf.map α2 ≫ α1' ≫ cp ≫ r3 := by
    rw [Category.assoc, h3, ← Category.assoc, hc, Category.assoc, Category.assoc]
  have e2 : (Lf.map g2 ≫ γf.app b₁ ≫ D') ≫ φ3 = Lf.map α2 ≫ (Lf.map r2 ≫ α1) ≫ r1 ≫ cc := by
    calc (Lf.map g2 ≫ γf.app b₁ ≫ D') ≫ φ3
        = Lf.map g2 ≫ (γf.app b₁ ≫ Df.map φ2) ≫ φ1 ≫ cc := by
          simp only [Category.assoc, hD]
      _ = Lf.map (g2 ≫ φ2) ≫ (γf.app b₂ ≫ φ1) ≫ cc := by
          rw [← γf.naturality φ2]; simp only [Category.assoc, Functor.map_comp]
      _ = _ := by rw [h2, h1]; simp only [Category.assoc, Functor.map_comp]
  rw [e1, e2, hn, hq]
  simp only [Category.assoc]

/-- Along a flat morphism the derived pullback is the derived functor of ordinary pullback. -/
private theorem exists_derivedPullback_iso_flat_aux {X Y : Scheme.{u}} (q : X ⟶ Y) [Flat q] :
    ∃ γ : L[q] ≅ D[q],
      ∀ K : CochainComplex Y.Modules ℤ,
        γ.hom.app (DerivedCategory.Q.obj K) ≫
            (pullback q).mapDerivedCategoryFactors.hom.app K = (α[q]).app K := by
  let _ := (Scheme.Modules.hasAbsoluteLeftDerivedPullback q).choose
  have hl : (pullback q).mapDerivedCategory.IsLeftDerivedFunctor
      (pullback q).mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ _
  refine ⟨Functor.leftDerivedNatIso L[q] D[q] α[q]
    (pullback q).mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) (Iso.refl _), fun K => ?_⟩
  simpa using
    (Functor.leftDerivedNatTrans_app L[q] D[q] α[q]
      (pullback q).mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) (Iso.refl _).hom K)

/-- Along a flat morphism, cohomology commutes with the derived pullback, naturally and compatibly
with composition. -/
theorem exists_homology_derivedPullback_flat (n : ℤ) :
    ∃ β : ∀ {X Y : Scheme.{u}} (q : X ⟶ Y) [Flat q],
        L[q] ⋙ DerivedCategory.homologyFunctor X.Modules n ≅
          DerivedCategory.homologyFunctor Y.Modules n ⋙ pullback q,
      ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g]
        (E : DerivedCategory Z.Modules),
        (DerivedCategory.homologyFunctor X.Modules n).map ((derivedPullbackComp f g).hom.app E) ≫
            (β (f ≫ g)).hom.app E =
          (β f).hom.app (L[g].obj E) ≫ (pullback f).map ((β g).hom.app E) ≫
            (Scheme.Modules.pullbackComp f g).hom.app
              ((DerivedCategory.homologyFunctor Z.Modules n).obj E) := by
  choose γ hγ using @exists_derivedPullback_iso_flat_aux.{u}
  have key : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [Flat g]
      (E : DerivedCategory Z.Modules),
      (derivedPullbackComp f g).hom.app E ≫ (γ (f ≫ g)).hom.app E =
        L[f].map ((γ g).hom.app E) ≫ (γ f).hom.app (D[g].obj E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (pullbackComp f g)).hom.app E := by
    intro X Y Z f g _ _ E
    have hN : (derivedPullbackComp f g).hom ≫ (γ (f ≫ g)).hom =
        Functor.whiskerRight (γ g).hom L[f] ≫
          Functor.whiskerLeft D[g] (γ f).hom ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (pullbackComp f g)).hom := by
      refine Localization.natTrans_ext DerivedCategory.Q
        (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) fun K => ?_
      rw [← cancel_mono ((pullback (f ≫ g)).mapDerivedCategoryFactors.hom.app K)]
      have hD := Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_Q
        (pullbackComp f g) K
      have hD' : (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (pullbackComp f g)).hom.app (DerivedCategory.Q.obj K) ≫
            (pullback (f ≫ g)).mapDerivedCategoryFactors.hom.app K =
          D[f].map ((pullback g).mapDerivedCategoryFactors.hom.app K) ≫
            (pullback f).mapDerivedCategoryFactors.hom.app ((Pc[g]).obj K) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
              (pullbackComp f g) (ComplexShape.up ℤ)).hom.app K) := by
        rw [hD]
        simp only [Category.assoc, Iso.inv_hom_id_app]
        erw [Category.comp_id]
      exact comp_chase L[f] D[f] (γ f).hom
        ((derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj K))
        ((γ (f ≫ g)).hom.app (DerivedCategory.Q.obj K))
        ((pullback (f ≫ g)).mapDerivedCategoryFactors.hom.app K)
        ((γ g).hom.app (DerivedCategory.Q.obj K))
        ((pullback g).mapDerivedCategoryFactors.hom.app K)
        ((α[g]).app K) (𝟙 _)
        ((pullback f).mapDerivedCategoryFactors.hom.app ((Pc[g]).obj K))
        (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (pullbackComp f g) (ComplexShape.up ℤ)).hom.app K))
        ((Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
          (pullbackComp f g)).hom.app (DerivedCategory.Q.obj K))
        ((α[f]).app ((Pc[g]).obj K)) (𝟙 _)
        ((α[f]).app ((Pc[g]).obj K)) (𝟙 _)
        ((α[f ≫ g]).app K) (𝟙 _)
        (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (pullbackComp f g) (ComplexShape.up ℤ)).hom.app K))
        (by simpa using hγ (f ≫ g) K)
        (by simpa using hγ g K)
        (by simpa using hγ f ((Pc[g]).obj K))
        (Scheme.Modules.derivedPullbackComp_hom_app_counit f g K)
        hD' (by simp) (by simp)
    exact NatTrans.congr_app hN E
  refine ⟨fun {X Y} q _ => Functor.isoWhiskerRight (γ q) _ ≪≫
    Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback q) n,
    fun {X Y Z} f g _ _ E => ?_⟩
  change (DerivedCategory.homologyFunctor X.Modules n).map ((derivedPullbackComp f g).hom.app E) ≫
      ((DerivedCategory.homologyFunctor X.Modules n).map ((γ (f ≫ g)).hom.app E) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (pullback (f ≫ g)) n).hom.app E) =
    ((DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (L[g].obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
          (L[g].obj E)) ≫
      (pullback f).map ((DerivedCategory.homologyFunctor Y.Modules n).map ((γ g).hom.app E) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback g) n).hom.app E) ≫
      (pullbackComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E)
  have h1 := Stacks.MapDerivedHomologyCompat.mapDerivedCategoryHomologyIso_hom_app_of_comp_iso
    (pullback (f ≫ g)) (pullback g) (pullback f) (pullbackComp f g) n E
  have h3' : (DerivedCategory.homologyFunctor X.Modules n).map (L[f].map ((γ g).hom.app E)) ≫
        (DerivedCategory.homologyFunctor X.Modules n).map
          ((γ f).hom.app (D[g].obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
          (D[g].obj E) =
      ((DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (L[g].obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
          (L[g].obj E)) ≫
        (pullback f).map
          ((DerivedCategory.homologyFunctor Y.Modules n).map ((γ g).hom.app E)) := by
    have h4 := (Functor.isoWhiskerRight (γ f) (DerivedCategory.homologyFunctor X.Modules n) ≪≫
      Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.naturality
        ((γ g).hom.app E)
    exact h4
  calc
    (DerivedCategory.homologyFunctor X.Modules n).map ((derivedPullbackComp f g).hom.app E) ≫
        ((DerivedCategory.homologyFunctor X.Modules n).map ((γ (f ≫ g)).hom.app E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
            (pullback (f ≫ g)) n).hom.app E) =
        (DerivedCategory.homologyFunctor X.Modules n).map
          ((derivedPullbackComp f g).hom.app E ≫ (γ (f ≫ g)).hom.app E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
            (pullback (f ≫ g)) n).hom.app E := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (DerivedCategory.homologyFunctor X.Modules n).map
          (L[f].map ((γ g).hom.app E) ≫ (γ f).hom.app (D[g].obj E) ≫
            (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
              (pullbackComp f g)).hom.app E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
            (pullback (f ≫ g)) n).hom.app E := by rw [key f g E]
    _ = (DerivedCategory.homologyFunctor X.Modules n).map (L[f].map ((γ g).hom.app E)) ≫
          (DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (D[g].obj E)) ≫
          ((DerivedCategory.homologyFunctor X.Modules n).map
            ((Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
              (pullbackComp f g)).hom.app E) ≫
            (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
              (pullback (f ≫ g)) n).hom.app E) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (DerivedCategory.homologyFunctor X.Modules n).map (L[f].map ((γ g).hom.app E)) ≫
          (DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (D[g].obj E)) ≫
          ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
            (D[g].obj E) ≫
            (pullback f).map ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
              (pullback g) n).hom.app E) ≫
            (pullbackComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E)) := by
      rw [h1]
    _ = ((DerivedCategory.homologyFunctor X.Modules n).map (L[f].map ((γ g).hom.app E)) ≫
          (DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (D[g].obj E)) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
            (D[g].obj E)) ≫
        (pullback f).map ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (pullback g) n).hom.app E) ≫
        (pullbackComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E) := by
      simp only [Category.assoc]
    _ = (((DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (L[g].obj E)) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (pullback f) n).hom.app
            (L[g].obj E)) ≫
        (pullback f).map ((DerivedCategory.homologyFunctor Y.Modules n).map ((γ g).hom.app E))) ≫
        (pullback f).map ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (pullback g) n).hom.app E) ≫
        (pullbackComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E) := by
      rw [h3']
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms
