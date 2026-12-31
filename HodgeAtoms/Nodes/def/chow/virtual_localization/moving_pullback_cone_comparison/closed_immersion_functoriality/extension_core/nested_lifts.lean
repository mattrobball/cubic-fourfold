module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_lifts
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Lift compatible frames for two nested immersions to equations with literally
the same first block. Also retain the equations on the intermediate scheme. -/
theorem coneSpecialization_nestedLifts {P U Z : Scheme.{0}} [IsAffine P] [IsAffine U]
    (i : U ⟶ P) (j : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.IsClosedImmersion j] {σ τ : Type}
    (w : σ → Γ(i.conormal.obj, ⊤)) (u : σ ⊕ τ → Γ((j ≫ i).conormal.obj, ⊤))
    (left : ∀ k (v : Γ(i.ker.sheaf, ⊤)) (t : Γ((j ≫ i).ker.sheaf, ⊤)),
      w k = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ v) →
      (j ≫ i).ker.sheafι.app ⊤ t = i.ker.sheafι.app ⊤ v →
      u (.inl k) = Scheme.Modules.Hom.app (j ≫ i).conormalObjIsoPullbackKer.inv ⊤
        ((j ≫ i).pullbackSections (j ≫ i).ker.sheaf ⊤ t)) :
    ∃ (v : σ → Γ(i.ker.sheaf, ⊤)) (t : σ ⊕ τ → Γ((j ≫ i).ker.sheaf, ⊤))
      (a : τ → Γ(j.ker.sheaf, ⊤)),
      (∀ k, w k = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤ (i.pullbackSections i.ker.sheaf ⊤ (v k))) ∧
      (∀ k, u k = Scheme.Modules.Hom.app (j ≫ i).conormalObjIsoPullbackKer.inv ⊤
        ((j ≫ i).pullbackSections (j ≫ i).ker.sheaf ⊤ (t k))) ∧
      (∀ k, (j ≫ i).ker.sheafι.app ⊤ (t (.inl k)) = i.ker.sheafι.app ⊤ (v k)) ∧
      (∀ k, j.ker.sheafι.app ⊤ (a k) = i.appTop ((j ≫ i).ker.sheafι.app ⊤ (t (.inr k)))) := by
  have mem {A B : Scheme.{0}} [IsAffine B] (f : A ⟶ B) (x : Γ(B, ⊤)) :
      (∃ v, f.ker.sheafι.app ⊤ v = x) ↔ f.appTop x = 0 := by
    change x ∈ Set.range (f.ker.sheafι.app ⊤) ↔ x ∈ RingHom.ker f.appTop.hom
    rw [f.ker.range_sheafι_app, f.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top B⟩,
      f.ker_appTop_eq_ideal_ker]
    rfl
  obtain ⟨v,hv⟩ := coneSpecialization_frameLifts i w
  obtain ⟨r,hr⟩ := coneSpecialization_frameLifts (j ≫ i) (fun k : τ => u (.inr k))
  have l (k : σ) : ∃ t, (j ≫ i).ker.sheafι.app ⊤ t = i.ker.sheafι.app ⊤ (v k) := by
    apply (mem _ _).mpr
    have h := (mem i _).mp ⟨v k,rfl⟩
    rw [Scheme.Hom.comp_appTop]
    exact (congrArg j.appTop.hom h).trans (map_zero j.appTop.hom)
  have b (k : τ) : ∃ a, j.ker.sheafι.app ⊤ a = i.appTop ((j ≫ i).ker.sheafι.app ⊤ (r k)) := by
    apply (mem _ _).mpr
    have h := (mem (j ≫ i) _).mp ⟨r k,rfl⟩
    rw [Scheme.Hom.comp_appTop] at h
    exact h
  choose t ht using l
  choose a ha using b
  refine ⟨v,Sum.elim t r,a,hv,?_,ht,ha⟩
  rintro (k|k)
  · exact left k _ _ (hv k) (ht k)
  · exact hr k

end HodgeAtoms.Stack
