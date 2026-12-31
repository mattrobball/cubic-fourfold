module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Order.Basic
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

set_option synthInstance.maxSize 512 in
/-- A map from the signed ordinary cochain dual to the derived dual is induced by
evaluation if its adjoint is the localization of the ordinary tensor pairing,
computed using flat-term K-flat replacements of both factors. -/
@[blueprint "derived_cochain_dual_evaluation"]
def isDerivedCochainDualEvaluation {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (_ : Q.obj ((sheafCochainDual R).obj (op P)) ⟶
      (ihom (Q.obj P)).obj (𝟙_ _)), Prop := by
  intro Q candidate
  letI := derived_monoidal_structure R
  letI := (derivedSheafMonoidalClosed R).some
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
  let D := (sheafCochainDual R).obj (op P)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
  let unitIso : 𝟙_ (DerivedCategory.{w} A) ≅ Q.obj I :=
    (DerivedCategory.quotientCompQhIso A).app I
  exact ∃ (evaluation : HomologicalComplex.tensorObj P D ⟶ I)
    (P₀ D₀ : CochainComplex A ℤ) (p : P₀ ⟶ P) (d : D₀ ⟶ D)
    (hp : P₀.IsKFlat ∧ ∀ i, _root_.Flat R (P₀.X i))
    (hd : D₀.IsKFlat ∧ ∀ i, _root_.Flat R (D₀.X i)),
    IsIso (Q.map p) ∧ IsIso (Q.map d) ∧
    (∀ i : ℤ,
      let e : P.X i ⟶ P.X (-(-i)) := eqToHom (congrArg P.X (neg_neg i).symm)
      let dualTerm : D.X (-i) ≅ (ihom (P.X (-(-i)))).obj (𝟙_ A) :=
        CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
      HomologicalComplex.ιTensorObj P D i (-i) 0 (add_neg_cancel i) ≫
          evaluation.f 0 ≫ unit₀.hom =
        (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
          (ihom.ev (P.X (-(-i)))).app (𝟙_ A)))) ∧
    (Q.map p ⊗ₘ Q.map d) ≫ MonoidalClosed.uncurry candidate =
      (ringedSiteDerivedFlatTensorIso R P₀ D₀ hp hd).hom ≫
        Q.map (HomologicalComplex.tensorHom p d ≫ evaluation) ≫ unitIso.inv

end HodgeAtoms.Stack
