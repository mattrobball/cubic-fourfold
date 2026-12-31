module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.flat_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.Single
import TauCeti.Algebra.Homology.Bifunctor.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

set_option synthInstance.maxSize 512 in
/-- The pairing of the signed cochain dual is independent of the choice of flat-term K-flat
replacements of both factors, for any chain maps from flat-term K-flat complexes and any
degreewise signed evaluation map. -/
theorem isDerivedCochainDualEvaluation_pairing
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
    isDerivedCochainDualEvaluation R P e →
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op P)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let unitIso : 𝟙_ (DerivedCategory.{w} A) ≅ Q.obj I :=
      (DerivedCategory.quotientCompQhIso A).app I
    ∀ (P₁ D₁ : CochainComplex A ℤ)
      (hp₁ : P₁.IsKFlat ∧ ∀ i, _root_.Flat R (P₁.X i))
      (hd₁ : D₁.IsKFlat ∧ ∀ i, _root_.Flat R (D₁.X i))
      (p₁ : P₁ ⟶ P) (d₁ : D₁ ⟶ D),
      ∀ (ev : HomologicalComplex.tensorObj P D ⟶ I),
        (∀ i : ℤ,
          let e : P.X i ⟶ P.X (-(-i)) := eqToHom (congrArg P.X (neg_neg i).symm)
          let dualTerm : D.X (-i) ≅ (ihom (P.X (-(-i)))).obj (𝟙_ A) :=
            CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i)
          HomologicalComplex.ιTensorObj P D i (-i) 0 (add_neg_cancel i) ≫
              ev.f 0 ≫ unit₀.hom =
            (((-1 : ℤ) ^ i.natAbs) • ((e ⊗ₘ dualTerm.hom) ≫
              (ihom.ev (P.X (-(-i)))).app (𝟙_ A)))) →
        (Q.map p₁ ⊗ₘ Q.map d₁) ≫ MonoidalClosed.uncurry e =
          (ringedSiteDerivedFlatTensorIso R P₁ D₁ hp₁ hd₁).hom ≫
            Q.map (HomologicalComplex.tensorHom p₁ d₁ ≫ ev) ≫ unitIso.inv := by
  intro Q e he A D I unit₀ unitIso P₁ D₁ hp₁ hd₁ p₁ d₁ ev hev
  letI := derived_monoidal_structure R
  letI := (derivedSheafMonoidalClosed R).some
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  have hspec := Eq.mp (isDerivedCochainDualEvaluation_eq R P e) he
  obtain ⟨evaluation, P₀, D₀, p, d, hp, hd, hpIso, hdIso, heval, hpair⟩ := hspec
  have hev_eq : ev = evaluation := by
    apply HomologicalComplex.to_single_hom_ext
    rw [← cancel_mono unit₀.hom]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i + j = 0 at hij
    obtain rfl : j = -i := by omega
    exact (hev i).trans (heval i).symm
  obtain ⟨P₂, a, b, hp₂, haIso, ⟨hP_hom⟩⟩ := exists_flat_roof R p₁ p hpIso
  obtain ⟨D₂, a', b', hd₂, ha'Iso, ⟨hD_hom⟩⟩ := exists_flat_roof R d₁ d hdIso
  have hP_homQ : Q.map (a ≫ p₁) = Q.map (b ≫ p) :=
    DerivedCategory.Q_map_eq_of_homotopy A hP_hom
  have hD_homQ : Q.map (a' ≫ d₁) = Q.map (b' ≫ d) :=
    DerivedCategory.Q_map_eq_of_homotopy A hD_hom
  have hTensorHomotopy : Homotopy
      (HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁))
      (HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d)) := by
    have h₁ : Homotopy
        (HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁))
        (HomologicalComplex.tensorHom (b ≫ p) (a' ≫ d₁)) :=
      HomologicalComplex.mapBifunctorMapHomotopy₁ hP_hom (a' ≫ d₁)
        (MonoidalCategory.curriedTensor A) (ComplexShape.up ℤ)
    have h₂ : Homotopy
        (HomologicalComplex.tensorHom (b ≫ p) (a' ≫ d₁))
        (HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d)) :=
      HomologicalComplex.mapBifunctorMapHomotopy₂ (b ≫ p) hD_hom
        (MonoidalCategory.curriedTensor A) (ComplexShape.up ℤ)
    exact h₁.trans h₂
  have hTensorHomQ :
      Q.map (HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁)) =
      Q.map (HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d)) :=
    DerivedCategory.Q_map_eq_of_homotopy A hTensorHomotopy
  have hNatB := ringedSiteDerivedFlatTensorIso_naturality R b b' hp₂ hd₂ hp hd
  have hNatA := ringedSiteDerivedFlatTensorIso_naturality R a a' hp₂ hd₂ hp₁ hd₁
  have htensorB : HomologicalComplex.tensorHom b b' ≫
        HomologicalComplex.tensorHom p d =
      HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d) :=
    (HomologicalComplex.mapBifunctorMap_comp
      (F := MonoidalCategory.curriedTensor A) (c := ComplexShape.up ℤ)
      b p b' d).symm
  have htensorB' : HomologicalComplex.tensorHom b b' ≫
        (HomologicalComplex.tensorHom p d ≫ ev) =
      HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d) ≫ ev := by
    rw [← Category.assoc, htensorB]
  have hQcomp : Q.map (HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d) ≫ ev) =
      Q.map (HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁) ≫ ev) := by
    rw [Q.map_comp, Q.map_comp, hTensorHomQ]
  have htensorA : HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁) =
      HomologicalComplex.tensorHom a a' ≫ HomologicalComplex.tensorHom p₁ d₁ :=
    HomologicalComplex.mapBifunctorMap_comp
      (F := MonoidalCategory.curriedTensor A) (c := ComplexShape.up ℤ)
      a p₁ a' d₁
  have hMain : (Q.map a ⊗ₘ Q.map a') ≫
        ((Q.map p₁ ⊗ₘ Q.map d₁) ≫ MonoidalClosed.uncurry e)
      = (Q.map a ⊗ₘ Q.map a') ≫
        ((ringedSiteDerivedFlatTensorIso R P₁ D₁ hp₁ hd₁).hom ≫
          Q.map (HomologicalComplex.tensorHom p₁ d₁ ≫ ev) ≫ unitIso.inv) := by
    calc
      (Q.map a ⊗ₘ Q.map a') ≫
          ((Q.map p₁ ⊗ₘ Q.map d₁) ≫ MonoidalClosed.uncurry e)
          = ((Q.map a ⊗ₘ Q.map a') ≫ (Q.map p₁ ⊗ₘ Q.map d₁)) ≫
              MonoidalClosed.uncurry e := by rw [← Category.assoc]
      _ = ((Q.map a ≫ Q.map p₁) ⊗ₘ (Q.map a' ≫ Q.map d₁)) ≫
              MonoidalClosed.uncurry e := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom]
      _ = (Q.map (a ≫ p₁) ⊗ₘ Q.map (a' ≫ d₁)) ≫
              MonoidalClosed.uncurry e := by
            rw [← Q.map_comp, ← Q.map_comp]
      _ = (Q.map (b ≫ p) ⊗ₘ Q.map (b' ≫ d)) ≫
              MonoidalClosed.uncurry e := by
            rw [hP_homQ, hD_homQ]
      _ = ((Q.map b ⊗ₘ Q.map b') ≫ (Q.map p ⊗ₘ Q.map d)) ≫
              MonoidalClosed.uncurry e := by
            rw [Q.map_comp, Q.map_comp, ← MonoidalCategory.tensorHom_comp_tensorHom]
      _ = (Q.map b ⊗ₘ Q.map b') ≫
            ((Q.map p ⊗ₘ Q.map d) ≫ MonoidalClosed.uncurry e) := by
            rw [Category.assoc]
      _ = (Q.map b ⊗ₘ Q.map b') ≫
            ((ringedSiteDerivedFlatTensorIso R P₀ D₀ hp hd).hom ≫
              Q.map (HomologicalComplex.tensorHom p d ≫ ev) ≫ unitIso.inv) := by
            rw [hpair, ← hev_eq]
      _ = ((Q.map b ⊗ₘ Q.map b') ≫
              (ringedSiteDerivedFlatTensorIso R P₀ D₀ hp hd).hom) ≫
            Q.map (HomologicalComplex.tensorHom p d ≫ ev) ≫ unitIso.inv := by
            rw [← Category.assoc]
      _ = ((ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
              Q.map (HomologicalComplex.tensorHom b b')) ≫
            Q.map (HomologicalComplex.tensorHom p d ≫ ev) ≫ unitIso.inv := by
            rw [hNatB]
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            (Q.map (HomologicalComplex.tensorHom b b') ≫
              Q.map (HomologicalComplex.tensorHom p d ≫ ev)) ≫ unitIso.inv := by
            simp only [Category.assoc]
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            Q.map (HomologicalComplex.tensorHom b b' ≫
              (HomologicalComplex.tensorHom p d ≫ ev)) ≫ unitIso.inv := by
            rw [← Q.map_comp]
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            Q.map (HomologicalComplex.tensorHom (b ≫ p) (b' ≫ d) ≫ ev) ≫
              unitIso.inv := by
            rw [htensorB']
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            Q.map (HomologicalComplex.tensorHom (a ≫ p₁) (a' ≫ d₁) ≫ ev) ≫
              unitIso.inv := by
            rw [hQcomp]
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            Q.map ((HomologicalComplex.tensorHom a a' ≫
              HomologicalComplex.tensorHom p₁ d₁) ≫ ev) ≫ unitIso.inv := by
            rw [htensorA]
      _ = (ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
            Q.map (HomologicalComplex.tensorHom a a' ≫
              (HomologicalComplex.tensorHom p₁ d₁ ≫ ev)) ≫ unitIso.inv := by
            rw [Category.assoc]
      _ = ((ringedSiteDerivedFlatTensorIso R P₂ D₂ hp₂ hd₂).hom ≫
              Q.map (HomologicalComplex.tensorHom a a')) ≫
            (Q.map (HomologicalComplex.tensorHom p₁ d₁ ≫ ev) ≫ unitIso.inv) := by
            rw [Q.map_comp]
            simp only [Category.assoc]
      _ = ((Q.map a ⊗ₘ Q.map a') ≫
              (ringedSiteDerivedFlatTensorIso R P₁ D₁ hp₁ hd₁).hom) ≫
            (Q.map (HomologicalComplex.tensorHom p₁ d₁ ≫ ev) ≫ unitIso.inv) := by
            rw [hNatA]
      _ = (Q.map a ⊗ₘ Q.map a') ≫
            ((ringedSiteDerivedFlatTensorIso R P₁ D₁ hp₁ hd₁).hom ≫
              Q.map (HomologicalComplex.tensorHom p₁ d₁ ≫ ev) ≫ unitIso.inv) := by
            rw [Category.assoc]
  haveI : IsIso (Q.map a) := haIso
  haveI : IsIso (Q.map a') := ha'Iso
  haveI : IsIso (Q.map a ⊗ₘ Q.map a') := inferInstance
  exact (cancel_epi (Q.map a ⊗ₘ Q.map a')).mp hMain

end HodgeAtoms.Stack
