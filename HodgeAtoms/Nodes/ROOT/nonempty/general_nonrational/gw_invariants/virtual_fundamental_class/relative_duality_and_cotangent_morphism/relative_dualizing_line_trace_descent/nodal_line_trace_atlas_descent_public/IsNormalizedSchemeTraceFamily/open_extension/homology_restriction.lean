module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedRestrictComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompIsoOnHomotopyCategory
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

open Scheme.Modules (pullbackComp derivedPullbackComp restrictFunctor restrictFunctorComp
  restrictFunctorIsoPullback)


set_option quotPrecheck false in
local notation "αs[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
local notation "Rc[" j "]" => Functor.mapHomologicalComplex (restrictFunctor j) (ComplexShape.up ℤ)
local notation "Pc[" j "]" =>
  Functor.mapHomologicalComplex (Scheme.Modules.pullback j) (ComplexShape.up ℤ)
local notation "ρ[" j "]" =>
  NatIso.mapHomologicalComplex (restrictFunctorIsoPullback j) (ComplexShape.up ℤ)

/-- Along an open immersion the derived pullback is the restriction functor, with the comparison
read on complexes. -/
theorem exists_derivedPullback_iso_restrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    ∃ γ : Ls[j] ≅ (restrictFunctor j).mapDerivedCategory,
      ∀ K : CochainComplex Y.Modules ℤ,
        γ.hom.app (DerivedCategory.Q.obj K) ≫
            (restrictFunctor j).mapDerivedCategoryFactors.hom.app K =
          (αs[j]).app K ≫ DerivedCategory.Q.map ((ρ[j]).inv.app K) := by
  let _ := (Scheme.Modules.hasAbsoluteLeftDerivedPullback j).choose
  have hl : (restrictFunctor j).mapDerivedCategory.IsLeftDerivedFunctor
      (restrictFunctor j).mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ _
  refine ⟨Functor.leftDerivedNatIso Ls[j] (restrictFunctor j).mapDerivedCategory αs[j]
    (restrictFunctor j).mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (ρ[j]).symm DerivedCategory.Q), fun K => ?_⟩
  exact Functor.leftDerivedNatTrans_app Ls[j] (restrictFunctor j).mapDerivedCategory αs[j]
    (restrictFunctor j).mapDerivedCategoryFactors.hom
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (ρ[j]).symm DerivedCategory.Q).hom K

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

/-- The chase passing to cohomology. -/
private theorem homology_chase {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B)
    {a₀ a₁ a₂ a₃ : A} {b₁ b₂ b₃ b₄ : B}
    (c : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (g2 : a₀ ⟶ a₃) (d : a₃ ⟶ a₂)
    (m : H.obj a₂ ⟶ b₁) (r : b₁ ⟶ b₂) (ri : b₂ ⟶ b₁)
    (mf : H.obj a₃ ⟶ b₃) (Rm : b₃ ⟶ b₂) (mf' : H.obj a₀ ⟶ b₄) (Rg : b₄ ⟶ b₃)
    (hr : ri ≫ r = 𝟙 _)
    (h1 : H.map d ≫ m = mf ≫ Rm ≫ ri) (h2 : H.map (c ≫ g) = H.map (g2 ≫ d))
    (h3 : H.map g2 ≫ mf = mf' ≫ Rg) :
    H.map c ≫ (H.map g ≫ m) ≫ r = mf' ≫ Rg ≫ Rm := by
  have e : H.map c ≫ (H.map g ≫ m) ≫ r = H.map (c ≫ g) ≫ m ≫ r := by
    simp only [Functor.map_comp, Category.assoc]
  rw [e, h2, Functor.map_comp, Category.assoc, reassoc_of% h1, hr, Category.comp_id,
    reassoc_of% h3]

/-- Along open immersions, cohomology commutes with the derived pullback, naturally and
compatibly with composition. -/
theorem exists_homology_derivedPullback_restrict (n : ℤ) :
    ∃ β : ∀ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j],
        Ls[j] ⋙ DerivedCategory.homologyFunctor X.Modules n ≅
          DerivedCategory.homologyFunctor Y.Modules n ⋙ restrictFunctor j,
      ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
        (E : DerivedCategory Z.Modules),
        (DerivedCategory.homologyFunctor X.Modules n).map ((derivedPullbackComp f g).hom.app E) ≫
            (β (f ≫ g)).hom.app E ≫
            (restrictFunctorComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E) =
          (β f).hom.app (Ls[g].obj E) ≫ (restrictFunctor f).map ((β g).hom.app E) := by
  choose γ hγ using @exists_derivedPullback_iso_restrict.{u}
  have key : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
      (E : DerivedCategory Z.Modules),
      (derivedPullbackComp f g).hom.app E ≫ (γ (f ≫ g)).hom.app E =
        Ls[f].map ((γ g).hom.app E) ≫ (γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (restrictFunctorComp f g).symm).hom.app E := by
    intro X Y Z f g _ _ E
    have hN : (derivedPullbackComp f g).hom ≫ (γ (f ≫ g)).hom =
        Functor.whiskerRight (γ g).hom Ls[f] ≫
          Functor.whiskerLeft (restrictFunctor g).mapDerivedCategory (γ f).hom ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (restrictFunctorComp f g).symm).hom := by
      refine Localization.natTrans_ext DerivedCategory.Q
        (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)) fun K => ?_
      rw [← cancel_mono ((restrictFunctor (f ≫ g)).mapDerivedCategoryFactors.hom.app K)]
      have hD := Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_app_Q
        (restrictFunctorComp f g).symm K
      have hD' : (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (restrictFunctorComp f g).symm).hom.app (DerivedCategory.Q.obj K) ≫
            (restrictFunctor (f ≫ g)).mapDerivedCategoryFactors.hom.app K =
          (restrictFunctor f).mapDerivedCategory.map
              ((restrictFunctor g).mapDerivedCategoryFactors.hom.app K) ≫
            (restrictFunctor f).mapDerivedCategoryFactors.hom.app ((Rc[g]).obj K) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
              (restrictFunctorComp f g).symm (ComplexShape.up ℤ)).hom.app K) := by
        rw [hD]
        simp only [Category.assoc, Iso.inv_hom_id_app]
        erw [Category.comp_id]
      have hq : DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (pullbackComp f g)
            (ComplexShape.up ℤ)).hom.app K) ≫ DerivedCategory.Q.map ((ρ[f ≫ g]).inv.app K) =
          DerivedCategory.Q.map ((Pc[f]).map ((ρ[g]).inv.app K)) ≫
            DerivedCategory.Q.map ((ρ[f]).inv.app ((Rc[g]).obj K)) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
              (restrictFunctorComp f g).symm (ComplexShape.up ℤ)).hom.app K) := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        congr 1
        refine HomologicalComplex.hom_ext _ _ fun i => ?_
        have h := Stacks.AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_comp_app
          f g (K.X i)
        have h' := congrArg (fun φ => (pullbackComp f g).hom.app (K.X i) ≫ φ) h
        rw [Iso.hom_inv_id_app_assoc] at h'
        exact h'
      exact comp_chase Ls[f] (restrictFunctor f).mapDerivedCategory (γ f).hom
        ((derivedPullbackComp f g).hom.app (DerivedCategory.Q.obj K))
        ((γ (f ≫ g)).hom.app (DerivedCategory.Q.obj K))
        ((restrictFunctor (f ≫ g)).mapDerivedCategoryFactors.hom.app K)
        ((γ g).hom.app (DerivedCategory.Q.obj K))
        ((restrictFunctor g).mapDerivedCategoryFactors.hom.app K)
        ((αs[g]).app K) (DerivedCategory.Q.map ((ρ[g]).inv.app K))
        ((restrictFunctor f).mapDerivedCategoryFactors.hom.app ((Rc[g]).obj K)) _ _
        ((αs[f]).app ((Rc[g]).obj K)) (DerivedCategory.Q.map ((ρ[f]).inv.app ((Rc[g]).obj K)))
        ((αs[f]).app ((Pc[g]).obj K)) (DerivedCategory.Q.map ((Pc[f]).map ((ρ[g]).inv.app K)))
        ((αs[f ≫ g]).app K) (DerivedCategory.Q.map ((ρ[f ≫ g]).inv.app K)) _
        (hγ (f ≫ g) K) (hγ g K) (hγ f ((Rc[g]).obj K))
        (Scheme.Modules.derivedPullbackComp_hom_app_counit f g K) hD'
        ((αs[f]).naturality ((ρ[g]).inv.app K)) hq
    exact NatTrans.congr_app hN E
  refine ⟨fun {X Y} j _ => Functor.isoWhiskerRight (γ j) _ ≪≫
    Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor j) n,
    fun {X Y Z} f g _ _ E => ?_⟩
  change (DerivedCategory.homologyFunctor X.Modules n).map ((derivedPullbackComp f g).hom.app E) ≫
      ((DerivedCategory.homologyFunctor X.Modules n).map ((γ (f ≫ g)).hom.app E) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (restrictFunctor (f ≫ g)) n).hom.app E) ≫
        (restrictFunctorComp f g).hom.app ((DerivedCategory.homologyFunctor Z.Modules n).obj E) =
    ((DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (Ls[g].obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor f) n).hom.app
          (Ls[g].obj E)) ≫
      (restrictFunctor f).map ((DerivedCategory.homologyFunctor Y.Modules n).map ((γ g).hom.app E) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor g) n).hom.app E)
  rw [Functor.map_comp (restrictFunctor f)]
  have h1 := Stacks.MapDerivedHomologyCompat.mapDerivedCategoryHomologyIso_hom_app_of_comp_iso
    (restrictFunctor (f ≫ g)) (restrictFunctor g) (restrictFunctor f) (restrictFunctorComp f g).symm n E
  have h2 := congrArg (DerivedCategory.homologyFunctor X.Modules n).map (key f g E)
  have h1' : (DerivedCategory.homologyFunctor X.Modules n).map
        ((γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E) ≫
          (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
            (restrictFunctorComp f g).symm).hom.app E) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (restrictFunctor (f ≫ g)) n).hom.app E =
      ((DerivedCategory.homologyFunctor X.Modules n).map
          ((γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor f) n).hom.app
          ((restrictFunctor g).mapDerivedCategory.obj E)) ≫
        (restrictFunctor f).map ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
          (restrictFunctor g) n).hom.app E) ≫
        (restrictFunctorComp f g).symm.hom.app
          ((DerivedCategory.homologyFunctor Z.Modules n).obj E) := by
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun φ => (DerivedCategory.homologyFunctor X.Modules n).map
          ((γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E)) ≫ φ) h1
  have h3' : (DerivedCategory.homologyFunctor X.Modules n).map (Ls[f].map ((γ g).hom.app E)) ≫
        (DerivedCategory.homologyFunctor X.Modules n).map
          ((γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor f) n).hom.app
          ((restrictFunctor g).mapDerivedCategory.obj E) =
      ((DerivedCategory.homologyFunctor X.Modules n).map ((γ f).hom.app (Ls[g].obj E)) ≫
        (Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor f) n).hom.app
          (Ls[g].obj E)) ≫
        (restrictFunctor f).map
          ((DerivedCategory.homologyFunctor Y.Modules n).map ((γ g).hom.app E)) := by
    have h4 := (Functor.isoWhiskerRight (γ f) (DerivedCategory.homologyFunctor X.Modules n) ≪≫
      Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso (restrictFunctor f) n).hom.naturality
        ((γ g).hom.app E)
    exact h4
  exact homology_chase (DerivedCategory.homologyFunctor X.Modules n)
    ((derivedPullbackComp f g).hom.app E) ((γ (f ≫ g)).hom.app E) (Ls[f].map ((γ g).hom.app E))
    ((γ f).hom.app ((restrictFunctor g).mapDerivedCategory.obj E) ≫
      (Stacks.CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso
        (restrictFunctorComp f g).symm).hom.app E)
    _ _ _ _ _ _ _ ((restrictFunctorComp f g).symm.hom_inv_id_app _) h1' h2 h3'

/-- The restriction of a zero module along an open immersion is zero. -/
private theorem isZero_restrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] {M : Y.Modules}
    (h : IsZero M) : IsZero ((restrictFunctor j).obj M) :=
  (restrictFunctor j).map_isZero h

/-- The derived pullback along an open immersion keeps an upper bound on the degrees. -/
theorem isLE_derivedPullback_openImmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (E : DerivedCategory Y.Modules) (n : ℤ) [E.IsLE n] :
    DerivedCategory.IsLE (Ls[j].obj E) n := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  obtain ⟨β, -⟩ := exists_homology_derivedPullback_restrict.{u} i
  exact (isZero_restrict j (E.isZero_of_isLE n i hi)).of_iso ((β j).app E)

/-- The derived pullback along an open immersion keeps a lower bound on the degrees. -/
theorem isGE_derivedPullback_openImmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (E : DerivedCategory Y.Modules) (n : ℤ) [E.IsGE n] :
    DerivedCategory.IsGE (Ls[j].obj E) n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  obtain ⟨β, -⟩ := exists_homology_derivedPullback_restrict.{u} i
  exact (isZero_restrict j (E.isZero_of_isGE n i hi)).of_iso ((β j).app E)

end HodgeAtoms
