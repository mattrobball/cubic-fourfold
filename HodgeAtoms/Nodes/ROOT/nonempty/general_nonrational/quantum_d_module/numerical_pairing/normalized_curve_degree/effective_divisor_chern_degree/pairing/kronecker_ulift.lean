module

public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso

public section

open AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- Evaluating a `ULift ℤ`-valued singular cohomology class after moving both chains and values to
`ℤ` via `singularCochainULiftIso` on a `ULift ℤ` homology class moved via `TauCeti.uliftIntHomologyIso`
gives the underlying integer of the `ULift ℤ` Kronecker pairing. -/
theorem singularKronecker_ulift (X : TopCat.{0}) (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.singularKronecker ℤ n
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℤ X).1).hom α)).hom
      ((TauCeti.uliftIntHomologyIso X n).hom x) =
    ((X.singularKronecker ℤ n α).hom x).down := by
  rw [uliftIntHomologyIso_eq_mapIso]
  let BU : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let K := TopCat.toSSet.obj X
  let eIso : BU ≅ B := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let ch : K.chainComplex B ⟶ K.chainComplex BU :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eIso.inv).app K
  let vA : (K.chainComplex BU).linearYonedaObj ℤ BU ⟶ (K.chainComplex BU).linearYonedaObj ℤ B :=
    (K.chainComplex BU).linearYonedaObjMap ℤ eIso.hom
  let vB : (K.chainComplex BU).linearYonedaObj ℤ B ⟶ (K.chainComplex B).linearYonedaObj ℤ B :=
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ B).map ch.op
  have hcoch : (singularCochainULiftIso ℤ X).1.hom = vA ≫ vB := by
    ext m f
    apply SSet.chainComplex_hom_ext
    intro σ
    ext
    have hspec := (singularCochainULiftIso ℤ X).2 m f σ
    have hι : SSet.ιChainComplex (R := B) K σ ≫ ch.f m =
        eIso.inv ≫ SSet.ιChainComplex (R := BU) K σ := by
      simp [ch, SSet.chainComplexFunctor, SSet.ιChainComplex]
    have hA : ((vA.f m).hom f : (K.chainComplex BU).X m ⟶ B) = f ≫ eIso.hom :=
      (K.chainComplex BU).linearYonedaObjMap_f_hom_apply ℤ eIso.hom m f
    have hB : ∀ g : ((K.chainComplex BU).linearYonedaObj ℤ B).X m,
        (vB.f m).hom g = ch.f m ≫ (g : (K.chainComplex BU).X m ⟶ B) := fun g =>
      TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
        (X := Opposite.op (K.chainComplex BU)) (X' := Opposite.op (K.chainComplex B))
        ℤ B ch.op m g
    have hR : (((vA ≫ vB).f m).hom f : (K.chainComplex B).X m ⟶ B) =
        ch.f m ≫ f ≫ eIso.hom :=
      (hB ((vA.f m).hom f)).trans (congrArg (ch.f m ≫ ·) hA)
    change (SSet.ιChainComplex (R := B) K σ ≫
        (((singularCochainULiftIso ℤ X).1.hom.f m).hom f : (K.chainComplex B).X m ⟶ B)).hom 1 =
      (SSet.ιChainComplex (R := B) K σ ≫
        (((vA ≫ vB).f m).hom f : (K.chainComplex B).X m ⟶ B)).hom 1
    rw [hspec, hR, ← Category.assoc, hι]
    rfl
  have hsplit :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℤ X).1).hom α =
      (HomologicalComplex.homologyMap vB n).hom
        ((HomologicalComplex.homologyMap vA n).hom α) := by
    have h1 :
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℤ X).1).hom =
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map (vA ≫ vB) := by
      exact congrArg
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map) hcoch
    rw [h1, Functor.map_comp]
    rfl
  rw [hsplit]
  have hnatB : X.singularKronecker ℤ n
      ((HomologicalComplex.homologyMap vB n).hom
        ((HomologicalComplex.homologyMap vA n).hom α)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map eIso.inv).app X ≫
        X.singularKronecker ℤ n ((HomologicalComplex.homologyMap vA n).hom α) :=
    X.singularKronecker_singularCohomologyChainCoefficientMap ℤ eIso.inv n _
  have hnatA : X.singularKronecker ℤ n
      ((HomologicalComplex.homologyMap vA n).hom α) =
      X.singularKronecker ℤ n α ≫ eIso.hom :=
    X.singularKronecker_coefficient_naturality ℤ eIso.hom n α
  rw [hnatB, hnatA]
  have hcancel :
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map eIso.inv).app X).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso eIso).app X).hom x) = x := by
    change ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso eIso).app X).hom ≫
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso eIso).app X).inv).hom x = x
    rw [Iso.hom_inv_id]
    rfl
  change eIso.hom.hom
    ((X.singularKronecker ℤ n α).hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map eIso.inv).app X).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso eIso).app X).hom x))) = _
  rw [hcancel]
  rfl

end HodgeAtoms
