module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Embedding the target preserves the contraction after forgetting a mark. -/
theorem isForgottenMarkFiberContraction_postcomp_mono {V S W : Scheme.{u}}
    {q : V ⟶ S} {r : W ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m}
    (x : Fin n) {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (h : V ⟶ W) [Mono h] (hh : h ≫ r = q) :
    IsForgottenMarkFiberContraction (F.postcomp h hh) (G.postcomp h hh) x ρ hρ := by
  refine (isForgottenMarkFiberContraction_iff _ _ _ _ _).2 ?_
  intro K _ _ t
  obtain ⟨h₁, h₂, h₃⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
  let p := pullback.map q t r t h (𝟙 _) (𝟙 _) (by simp [hh]) (by simp)
  have : Mono p := by
    constructor
    intro Z a b e
    apply pullback.hom_ext
    · apply (cancel_mono h).1
      simpa [p] using congrArg (fun z => z ≫ pullback.fst r t) e
    · simpa [p] using congrArg (fun z => z ≫ pullback.snd r t) e
  have hm : ((F.postcomp h hh).pullback t).map = (F.pullback t).map ≫ p := by
    apply pullback.hom_ext
    · erw [PrestableMap.pullback_map_fst, PrestableMap.postcomp_map, Category.assoc,
        show p ≫ pullback.fst r t = pullback.fst q t ≫ h by simp [p]]
      exact ((PrestableMap.pullback_map_fst_assoc F t h).trans (Category.assoc _ _ _)).symm
    · erw [PrestableMap.w, Category.assoc, show p ≫ pullback.snd r t = pullback.snd q t by simp [p],
        PrestableMap.w]
      rfl
  have hc (E : Set (F.pullback t).curve.total) :
      ((F.postcomp h hh).pullback t).IsContractedComponent E ↔
      (F.pullback t).IsContractedComponent E := by
    refine (PrestableMap.isContractedComponent_iff ((F.postcomp h hh).pullback t) (E := E)).trans
      (Iff.trans ?_ (PrestableMap.isContractedComponent_iff (F.pullback t) (E := E)).symm)
    rw [hm]
    refine ⟨fun he => ⟨he.1, ?_⟩, fun he => ⟨he.1, ?_⟩⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      apply p.injective
      exact he.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg (⇑p) (he.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  refine ⟨h₁.imp_right ?_, ⟨fun he => h₂.mp ?_, fun hn => ?_⟩, fun E hE => h₃ E ((hc E).mp hE)⟩
  · rintro ⟨E, hE, hx, hs⟩
    exact ⟨E, (hc E).mpr hE, hx, hs⟩
  · obtain ⟨E, hE, hx, hs⟩ := he
    exact ⟨E, (hc E).mp hE, hx, hs⟩
  · obtain ⟨E, hE, hx, hs⟩ := h₂.mpr hn
    exact ⟨E, (hc E).mpr hE, hx, hs⟩

end HodgeAtoms
