module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Lifted and unlifted ring coefficients in singular cochains

For a commutative ring `k : Type` and a space `X : TopCat.{0}`, the Tau Ceti singular cochain
complex can be formed with chains and values in `ULift.{0} k` (the universe-general convention
of `singularCoefficientChange`) or in `k` itself (`ModuleCat.of k k`, the unit object used by
the cup product `TopCat.singularCup`).  The `k`-linear isomorphism `ULift k ≃ k` identifies the
two: on chains through the coefficient functor `SSet.chainComplexFunctor`, on values by
postcomposition (`ChainComplex.linearYonedaObjMap`).  The resulting isomorphism of cochain
complexes keeps the value of every cochain on every singular simplex, and induces the
isomorphisms of singular cohomology in all degrees.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

/-- For a commutative ring `k` and a space `X` in universe `0`, the isomorphism of Tau Ceti
singular cochain complexes from chains and values in `ULift.{0} k` to chains and values in `k`,
induced by `ULift k ≃ k`; it keeps the value of each cochain on each singular simplex.  Taking
homology gives the comparison of singular cohomology in every degree. -/
@[blueprint "def.singular_cohomology_coefficient_change.ulift_comparison"]
noncomputable def singularCochainULiftIso (k : Type) [CommRing k] (X : TopCat.{0}) :
    let BU := ModuleCat.of k (ULift.{0} k)
    let B := ModuleCat.of k k
    { E : X.singularCochainComplex BU k BU ≅ X.singularCochainComplex B k B //
      ∀ (n : ℕ) (f : ((TopCat.toSSet.obj X).chainComplex BU).X n ⟶ BU)
        (σ : (TopCat.toSSet.obj X) _⦋n⦌),
        (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj X) σ ≫
            ((E.hom.f n).hom f : ((TopCat.toSSet.obj X).chainComplex B).X n ⟶ B)).hom 1 =
          ((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj X) σ ≫ f).hom (ULift.up 1)).down } := by
  intro BU B
  let K := TopCat.toSSet.obj X
  let e : BU ≅ B := (ULift.moduleEquiv (R := k) (M := k)).toModuleIso
  let ch : K.chainComplex B ≅ K.chainComplex BU :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} k)).mapIso e.symm).app K
  let VA : (K.chainComplex BU).linearYonedaObj k BU ≅ (K.chainComplex BU).linearYonedaObj k B :=
    { hom := (K.chainComplex BU).linearYonedaObjMap k e.hom
      inv := (K.chainComplex BU).linearYonedaObjMap k e.inv
      hom_inv_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, e.hom_inv_id,
          ChainComplex.linearYonedaObjMap_id]
      inv_hom_id := by
        rw [← ChainComplex.linearYonedaObjMap_comp, e.inv_hom_id,
          ChainComplex.linearYonedaObjMap_id] }
  let VB : (K.chainComplex BU).linearYonedaObj k B ≅ (K.chainComplex B).linearYonedaObj k B :=
    (TauCeti.ChainComplex.linearYonedaFunctor k B).mapIso ch.op
  refine ⟨VA ≪≫ VB, ?_⟩
  intro n f σ
  have hι : SSet.ιChainComplex (R := B) K σ ≫ ch.hom.f n =
      e.inv ≫ SSet.ιChainComplex (R := BU) K σ := by
    simp [ch, SSet.chainComplexFunctor, SSet.ιChainComplex]
  have hA : ((VA.hom.f n).hom f : (K.chainComplex BU).X n ⟶ B) = f ≫ e.hom :=
    (K.chainComplex BU).linearYonedaObjMap_f_hom_apply k e.hom n f
  have hB : ∀ g : ((K.chainComplex BU).linearYonedaObj k B).X n,
      (VB.hom.f n).hom g = ch.hom.f n ≫ (g : (K.chainComplex BU).X n ⟶ B) := fun g =>
    TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
      (X := Opposite.op (K.chainComplex BU)) (X' := Opposite.op (K.chainComplex B))
      k B ch.hom.op n g
  have hE : (((VA ≪≫ VB).hom.f n).hom f : (K.chainComplex B).X n ⟶ B) =
      ch.hom.f n ≫ f ≫ e.hom :=
    (hB ((VA.hom.f n).hom f)).trans (congrArg (ch.hom.f n ≫ ·) hA)
  rw [hE, ← Category.assoc, hι]
  rfl

end HodgeAtoms
