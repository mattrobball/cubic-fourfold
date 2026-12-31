module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

private lemma tilde_iso_eq_of_eq_on_surj {B : Type u} [CommRing B]
    (A₁ : ModuleCat.{u} (CommRingCat.of B))
    {F : (Spec (CommRingCat.of B)).Modules}
    {ι : Type u} (mk : ι → A₁) (hmk : Function.Surjective mk)
    (s : ι → Γ(F, ⊤))
    (e₁ e₂ : F ≅ tilde A₁)
    (h₁ : ∀ x, e₁.hom.app ⊤ (s x) = tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (mk x))
    (h₂ : ∀ x, e₂.hom.app ⊤ (s x) = tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (mk x)) :
    e₂ = e₁ := by
  apply Iso.ext
  suffices hcomp : e₁.inv ≫ e₂.hom = 𝟙 (tilde A₁) by
    rw [← Category.id_comp e₂.hom, ← e₁.hom_inv_id, Category.assoc, hcomp, Category.comp_id]
  apply TauCeti.AlgebraicGeometry.tilde_hom_ext (R := CommRingCat.of B) (M := A₁)
  intro m
  obtain ⟨x, rfl⟩ := hmk m
  have hid : e₁.inv.val.app (.op ⊤) (e₁.hom.val.app (.op ⊤) (s x)) = s x := by
    have := congrArg (fun φ : F ⟶ F => φ.val.app (.op ⊤) (s x)) e₁.hom_inv_id
    exact this
  have h1x : e₁.hom.val.app (.op ⊤) (s x) = tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (mk x) :=
    h₁ x
  have h2x : e₂.hom.val.app (.op ⊤) (s x) = tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (mk x) :=
    h₂ x
  have step1 : (e₁.inv ≫ e₂.hom).val.app (.op ⊤) (tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (mk x)) =
      e₂.hom.val.app (.op ⊤) (e₁.inv.val.app (.op ⊤) (e₁.hom.val.app (.op ⊤) (s x))) := by
    rw [h1x]; rfl
  exact step1.trans ((congrArg (e₂.hom.val.app (.op ⊤)) hid).trans h2x)

/-- The prescribed values on ideal classes determine the comparison isomorphism. -/
@[blueprint "affine_chart_cotangent_conormal_iso_unique"]
theorem HodgeAtoms.affineChartCotangentConormalIsoUnique
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let g := v ≫ i
    let hU : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤ g ⁻¹ᵁ U := by
      dsimp only [g, U]
      rw [hA.w]
      change _ ≤ (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) ⁻¹ᵁ
        (a ⁻¹ᵁ (a ''ᵁ ⊤))
      rw [a.preimage_image_eq, Scheme.Hom.preimage_top]
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let pull (M : P.Modules) (x : Γ(M, U)) :
        Γ((Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback i).obj M), ⊤) :=
      let y := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U x
      let z := ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hU).op y
      ((Scheme.Modules.pullbackComp v i).inv.app M).app ⊤ z
    let A₁ := ModuleCat.of B A.Cotangent
    (hI : ∀ x : A.ker, eA.symm x.1 ∈ i.ker.sections U) →
    ∀ e₁ e₂ : (Scheme.Modules.pullback v).obj i.conormal.obj ≅ tilde A₁,
      (∀ x : A.ker,
        e₁.hom.app ⊤ (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
            (pull i.ker.sheaf (i.ker.sectionMk (eA.symm x.1) (hI x)))) =
          tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x)) →
      (∀ x : A.ker,
        e₂.hom.app ⊤ (((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
            (pull i.ker.sheaf (i.ker.sectionMk (eA.symm x.1) (hI x)))) =
          tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x)) →
      e₂ = e₁ := by
  intro U g hU eA pull A₁ hI e₁ e₂ h₁ h₂
  exact tilde_iso_eq_of_eq_on_surj A₁ Algebra.Extension.Cotangent.mk
    Algebra.Extension.Cotangent.mk_surjective
    (fun x => ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
      (pull i.ker.sheaf (i.ker.sectionMk (eA.symm x.1) (hI x))))
    e₁ e₂ h₁ h₂

end
