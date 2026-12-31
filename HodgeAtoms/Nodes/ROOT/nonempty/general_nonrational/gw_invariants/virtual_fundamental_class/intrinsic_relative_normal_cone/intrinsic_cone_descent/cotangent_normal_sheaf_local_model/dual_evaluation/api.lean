module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

set_option synthInstance.maxSize 512 in
/-- Unfolding equation for `isDerivedCochainDualEvaluation`: it says there are flat-term
K-flat replacements of `P` and of its signed cochain dual, a degreewise signed evaluation, and
the tensor comparison equation in the derived category. -/
theorem isDerivedCochainDualEvaluation_eq
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    let Q := DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))
    ∀ (e : Q.obj ((sheafCochainDual R).obj (op P)) ⟶ (ihom (Q.obj P)).obj (𝟙_ _)),
      isDerivedCochainDualEvaluation R P e =
        (letI := derived_monoidal_structure R
         letI := (derivedSheafMonoidalClosed R).some
         let A := SheafOfModules.{u} (ringCatSheaf R)
         let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
         let D := (sheafCochainDual R).obj (op P)
         letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
         let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
         let unitIso : 𝟙_ (DerivedCategory.{w} A) ≅ Q.obj I :=
           (DerivedCategory.quotientCompQhIso A).app I
         ∃ (evaluation : HomologicalComplex.tensorObj P D ⟶ I)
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
           (Q.map p ⊗ₘ Q.map d) ≫ MonoidalClosed.uncurry e =
             (ringedSiteDerivedFlatTensorIso R P₀ D₀ hp hd).hom ≫
               Q.map (HomologicalComplex.tensorHom p d ≫ evaluation) ≫ unitIso.inv) := by
  intro Q e
  rfl

end HodgeAtoms.Stack
