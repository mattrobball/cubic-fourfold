module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

@[expose] public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Limits

@[blueprint "projective_complex_scheme_iso_over"]
theorem projectiveComplexSchemeIsoOver (K : Type) [Field K] [IsAlgClosed K]
    (Y : Over (Spec (CommRingCat.of K))) [IsIntegral Y.left] [IsProper Y.hom] (n : ℕ)
    (hY : Nonempty (Y.left ≅ ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of K)))) :
    Nonempty (Y ≅ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of K)))) := by
  obtain ⟨e⟩ := hY
  let S := Spec (CommRingCat.of K)
  let P := ProjectiveSpace (Fin (n + 1)) S
  let p := ProjectiveSpace.toBase (Fin (n + 1)) S
  -- Each structure morphism identifies the global functions with the constants.
  have appTopIso (X : Scheme) (g : X ⟶ S) [IsIntegral X] [IsProper g] : IsIso g.appTop := by
    let : X.Over S := ⟨g⟩
    let : UniversallyClosed (X ↘ S) := show UniversallyClosed g from inferInstance
    exact (ConcreteCategory.isIso_iff_bijective g.appTop).2
      (X.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K)
  have hYΓ : IsIso Y.hom.appTop := appTopIso Y.left Y.hom
  have hpΓ : IsIso p.appTop := by
    have : IsIntegral P := IsIntegral.of_isIso e.hom
    exact appTopIso P (ProjectiveSpace.toBase (Fin (n + 1)) S)
  have hbase : ∃ σ : S ≅ S, e.hom ≫ p ≫ σ.hom = Y.hom := by
    let f : Y.left ⟶ S := e.hom ≫ p
    have : IsIso f.appTop := by
      change IsIso (e.hom ≫ p).appTop
      have : IsIso e.hom.appTop := (Scheme.Γ.mapIso e.op).isIso_hom
      rw [Scheme.Hom.comp_appTop]
      infer_instance
    let baseIso (g : Y.left ⟶ S) [IsIso g.appTop] :=
      asIso (Spec.map g.appTop) ≪≫ S.isoSpec.symm
    have factor (g : Y.left ⟶ S) [IsIso g.appTop] :
        Y.left.toSpecΓ ≫ (baseIso g).hom = g := by
      change Y.left.toSpecΓ ≫ Spec.map g.appTop ≫ S.isoSpec.inv = g
      rw [← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
    refine ⟨(baseIso f).symm ≪≫ baseIso Y.hom, ?_⟩
    rw [← Category.assoc]
    change f ≫ (baseIso f).inv ≫ (baseIso Y.hom).hom = Y.hom
    nth_rw 1 [← factor f]
    rw [Category.assoc, Iso.hom_inv_id_assoc, factor]
  obtain ⟨σ, hσ⟩ := hbase
  -- Lift the base automorphism via the pullback defining projective space.
  have hlift : ∃ τ : P ≅ P, τ.hom ≫ p = p ≫ σ.hom := by
    let lift : P ⟶ P :=
      pullback.map (terminal.from S) _ (terminal.from S) _
        σ.hom (𝟙 _) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have : IsIso lift := by
      dsimp only [lift]
      apply pullback.map_isIso
    exact ⟨asIso lift, pullback.lift_fst _ _ _⟩
  obtain ⟨τ, hτ⟩ := hlift
  refine ⟨Over.isoMk (e ≪≫ τ) ?_⟩
  change (e.hom ≫ τ.hom) ≫ p = Y.hom
  rw [Category.assoc, hτ, hσ]

end HodgeAtoms
