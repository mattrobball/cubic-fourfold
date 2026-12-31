module

public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

public section

open AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- Evaluating a `ULift k`-valued singular cohomology class after moving both chains and values to
`k` via `singularCochainULiftIso` on a `ULift k` homology class moved via the homology
isomorphism induced by `ULift k ≃ k` gives the underlying element of the `ULift k` Kronecker
pairing. -/
theorem singularKronecker_ulift_general (k : Type) [CommRing k] (X : TopCat.{0}) (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k (ULift.{0} k))).obj X) :
    (X.singularKronecker k n
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom α)).hom
      ((((singularHomologyFunctor (ModuleCat.{0} k) n).mapIso
        ((ULift.moduleEquiv (R := k) (M := k)).toModuleIso)).app X).hom x) =
    ((X.singularKronecker k n α).hom x).down := by
  let BU : ModuleCat.{0} k := ModuleCat.of k (ULift.{0} k)
  let B : ModuleCat.{0} k := ModuleCat.of k k
  let K := TopCat.toSSet.obj X
  let eIso : BU ≅ B := (ULift.moduleEquiv (R := k) (M := k)).toModuleIso
  let ch : K.chainComplex B ⟶ K.chainComplex BU :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map eIso.inv).app K
  let vA : (K.chainComplex BU).linearYonedaObj k BU ⟶ (K.chainComplex BU).linearYonedaObj k B :=
    (K.chainComplex BU).linearYonedaObjMap k eIso.hom
  let vB : (K.chainComplex BU).linearYonedaObj k B ⟶ (K.chainComplex B).linearYonedaObj k B :=
    (TauCeti.ChainComplex.linearYonedaFunctor k B).map ch.op
  have hcoch : (singularCochainULiftIso k X).1.hom = vA ≫ vB := by
    ext m f
    apply SSet.chainComplex_hom_ext
    intro σ
    ext
    have hspec := (singularCochainULiftIso k X).2 m f σ
    have hι : SSet.ιChainComplex (R := B) K σ ≫ ch.f m =
        eIso.inv ≫ SSet.ιChainComplex (R := BU) K σ := by
      simp [ch, SSet.chainComplexFunctor, SSet.ιChainComplex]
    have hA : ((vA.f m).hom f : (K.chainComplex BU).X m ⟶ B) = f ≫ eIso.hom :=
      (K.chainComplex BU).linearYonedaObjMap_f_hom_apply k eIso.hom m f
    have hB : ∀ g : ((K.chainComplex BU).linearYonedaObj k B).X m,
        (vB.f m).hom g = ch.f m ≫ (g : (K.chainComplex BU).X m ⟶ B) := fun g =>
      TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
        (X := Opposite.op (K.chainComplex BU)) (X' := Opposite.op (K.chainComplex B))
        k B ch.op m g
    have hR : (((vA ≫ vB).f m).hom f : (K.chainComplex B).X m ⟶ B) =
        ch.f m ≫ f ≫ eIso.hom :=
      (hB ((vA.f m).hom f)).trans (congrArg (ch.f m ≫ ·) hA)
    change (SSet.ιChainComplex (R := B) K σ ≫
        (((singularCochainULiftIso k X).1.hom.f m).hom f : (K.chainComplex B).X m ⟶ B)).hom 1 =
      (SSet.ιChainComplex (R := B) K σ ≫
        (((vA ≫ vB).f m).hom f : (K.chainComplex B).X m ⟶ B)).hom 1
    rw [hspec, hR, ← Category.assoc, hι]
    rfl
  have hsplit :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom α =
      (HomologicalComplex.homologyMap vB n).hom
        ((HomologicalComplex.homologyMap vA n).hom α) := by
    have h1 :
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k X).1).hom =
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).map
          (vA ≫ vB) := by
      exact congrArg
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).map) hcoch
    rw [h1, Functor.map_comp]
    rfl
  rw [hsplit]
  have hnatB : X.singularKronecker k n
      ((HomologicalComplex.homologyMap vB n).hom
        ((HomologicalComplex.homologyMap vA n).hom α)) =
      ((singularHomologyFunctor (ModuleCat.{0} k) n).map eIso.inv).app X ≫
        X.singularKronecker k n ((HomologicalComplex.homologyMap vA n).hom α) :=
    X.singularKronecker_singularCohomologyChainCoefficientMap k eIso.inv n _
  have hnatA : X.singularKronecker k n
      ((HomologicalComplex.homologyMap vA n).hom α) =
      X.singularKronecker k n α ≫ eIso.hom :=
    X.singularKronecker_coefficient_naturality k eIso.hom n α
  rw [hnatB, hnatA]
  have hcancel :
      (((singularHomologyFunctor (ModuleCat.{0} k) n).map eIso.inv).app X).hom
        ((((singularHomologyFunctor (ModuleCat.{0} k) n).mapIso eIso).app X).hom x) = x := by
    change ((((singularHomologyFunctor (ModuleCat.{0} k) n).mapIso eIso).app X).hom ≫
      (((singularHomologyFunctor (ModuleCat.{0} k) n).mapIso eIso).app X).inv).hom x = x
    rw [Iso.hom_inv_id]
    rfl
  change eIso.hom.hom
    ((X.singularKronecker k n α).hom
      ((((singularHomologyFunctor (ModuleCat.{0} k) n).map eIso.inv).app X).hom
        ((((singularHomologyFunctor (ModuleCat.{0} k) n).mapIso eIso).app X).hom x))) = _
  rw [hcancel]
  rfl

end HodgeAtoms
