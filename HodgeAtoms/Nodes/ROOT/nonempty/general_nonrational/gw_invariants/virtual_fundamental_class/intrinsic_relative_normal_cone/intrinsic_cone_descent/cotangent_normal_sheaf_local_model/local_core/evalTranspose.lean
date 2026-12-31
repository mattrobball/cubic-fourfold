module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- A transpose between signed cochain duals intertwines derived evaluations
under change of ringed topos. The original comparison need not be invertible. -/
theorem isDerivedCochainDualEvaluation_transpose
    (X X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (γ : X₀ ⟶ (sheafCochainDual R).obj (op X))
    (γ' : Z₀ ⟶ (sheafCochainDual S).obj (op Z)) :
    let Fc := (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (w : Z₀ ⟶ Fc.obj X₀) (q : Fc.obj X ⟶ Z),
    w ≫ Fc.map γ ≫ pullbackCochainDualComparison R S f X =
      γ' ≫ (sheafCochainDual S).map q.op →
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : (ringedToposTotalLeftPullback R S f).Monoidal :=
      (pullback_symmetric_monoidal R S f).toMonoidal
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S f
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z) (b : L.obj Y ⟶ Y'),
      L.map y ≫ c.app X ≫ Q'.map q = b ≫ y' →
      ∀ (u : Q'.obj Z₀ ⟶ L.obj (Q.obj X₀)), u ≫ c.app X₀ = Q'.map w →
      u ≫ L.map (Q.map γ ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)) ≫
        monoidalInternalDualComparison L Y =
          (Q'.map γ' ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)) ≫
            (pre b).app (𝟙_ _) := by
  intro Fc w q hw L Q Q' c Y Y' y y' b hb u hu
  let _ := derived_monoidal_structure R
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed R).some
  let _ := (derivedSheafMonoidalClosed S).some
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S f).toMonoidal
  let δ := Fc.map γ ≫ pullbackCochainDualComparison R S f X
  let z := L.map y ≫ c.app X
  have h := isDerivedCochainDualEvaluation_restrict f X X₀ (Fc.obj X) (Fc.obj X₀)
    γ δ (𝟙 _) (𝟙 _) (by simp [δ, Fc]) y z (𝟙 _) (by simp [z, L, c])
    _ (isDerivedCochainDualEvaluation_derivedDualEvaluation R X)
    _ (isDerivedCochainDualEvaluation_derivedDualEvaluation S (Fc.obj X))
  have hn := isDerivedCochainDualEvaluation_naturality S q _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation S Z) _
    (isDerivedCochainDualEvaluation_derivedDualEvaluation S (Fc.obj X))
  have hp : z ≫ Q'.map q = b ≫ y' := (Category.assoc _ _ _).trans hb
  have hd : Q'.map w ≫ Q'.map δ = Q'.map γ' ≫ Q'.map ((sheafCochainDual S).map q.op) := by
    rw [← Q'.map_comp, ← Q'.map_comp, hw]
  have he := congrArg (fun t => (pre t).app (𝟙_ _)) hp
  rw [pre_map z, pre_map b, NatTrans.comp_app, NatTrans.comp_app] at he
  have paste : ∀ {A B C D E F G H I : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      {u : A ⟶ B} {c : B ⟶ C} {w : A ⟶ C} {d : C ⟶ D} {g : A ⟶ E} {k : E ⟶ D}
      {e : D ⟶ F} {e' : E ⟶ G} {i : G ⟶ F} {j : F ⟶ H} {r : G ⟶ I} {s : I ⟶ H}
      {a : C ⟶ C} {b : H ⟶ H} {l : B ⟶ H},
      l = c ≫ a ≫ (d ≫ e ≫ j) ≫ b → a = 𝟙 _ → b = 𝟙 _ →
      u ≫ c = w → w ≫ d = g ≫ k → k ≫ e = e' ≫ i → i ≫ j = r ≫ s →
      u ≫ l = (g ≫ e' ≫ r) ≫ s := by
    intro A B C D E F G H I u c w d g k e e' i j r s a b l hl ha hb hu hd hn he
    rw [hl, ha, hb, Category.id_comp, Category.comp_id, ← Category.assoc, hu,
      ← Category.assoc, hd, Category.assoc, ← Category.assoc k, hn]
    simp only [Category.assoc, he]
  exact paste h (Q'.map_id _) (by rw [pre_id, NatTrans.id_app]) hu hd hn he

end HodgeAtoms.Stack
