module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_glue

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- Base change in two steps: along `W → T` and then along `T → T'`. -/
theorem exists_iso_pullback_pullback {T T' W : Scheme.{u}} (t : T ⟶ T') (w : W ⟶ T) (w' : W ⟶ T')
    (hw : w ≫ t = w') {X' : SchemePresheaf.{u}} (π' : X' ⟶ yoneda.obj T') :
    ∃ e : pullback π' (yoneda.map w') ≅ pullback (pullback.snd π' (yoneda.map t)) (yoneda.map w),
      e.inv ≫ pullback.fst π' (yoneda.map w') =
        pullback.fst (pullback.snd π' (yoneda.map t)) (yoneda.map w) ≫ pullback.fst π' (yoneda.map t) ∧
      e.inv ≫ pullback.snd π' (yoneda.map w') =
        pullback.snd (pullback.snd π' (yoneda.map t)) (yoneda.map w) := by
  have hc := (IsPullback.of_hasPullback (pullback.snd π' (yoneda.map t)) (yoneda.map w)).paste_horiz
    (IsPullback.of_hasPullback π' (yoneda.map t))
  rw [← yoneda.map_comp, hw] at hc
  exact ⟨(IsPullback.of_hasPullback π' (yoneda.map w')).isoIsPullback _ _ hc,
    IsPullback.isoIsPullback_inv_fst _ _ _ hc, IsPullback.isoIsPullback_inv_snd _ _ _ hc⟩

/-- A map of sheaves over a scheme is an isomorphism if its base change to every scheme that maps to a member of
a covering family is an isomorphism. -/
theorem isIso_of_isIso_charts {ι : Type u} {T : Scheme.{u}} {X Y : SchemePresheaf.{u}}
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X) (hY : Presheaf.IsSheaf Scheme.fppfTopology Y)
    {π : X ⟶ yoneda.obj T} {ρ : Y ⟶ yoneda.obj T} {φ : X ⟶ Y} (hφ : φ ≫ ρ = π) {U : ι → Scheme.{u}}
    (f : ∀ p, U p ⟶ T) (cover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (χ : ∀ {W : Scheme.{u}} (w : W ⟶ T), pullback π (yoneda.map w) ⟶ pullback ρ (yoneda.map w))
    (hfst : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      χ w ≫ pullback.fst ρ (yoneda.map w) = pullback.fst π (yoneda.map w) ≫ φ)
    (hsnd : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      χ w ≫ pullback.snd ρ (yoneda.map w) = pullback.snd π (yoneda.map w))
    (iso : ∀ {W : Scheme.{u}} (w : W ⟶ T) (p : ι) (g : W ⟶ U p), g ≫ f p = w → IsIso (χ w)) :
    IsIso φ := by
  have hp : ∀ p, IsIso (χ (f p)) := fun p => iso (f p) p (𝟙 _) (Category.id_comp _)
  have isnd : ∀ p, inv (χ (f p)) ≫ pullback.snd π (yoneda.map (f p)) = pullback.snd ρ (yoneda.map (f p)) :=
    fun p => by rw [IsIso.inv_comp_eq, hsnd]
  obtain ⟨ψ, ⟨hψ, hψf⟩, -⟩ := sheafHomGlue f cover hX ρ π
    (fun p => inv (χ (f p)) ≫ pullback.fst π (yoneda.map (f p)))
    (fun p => by rw [Category.assoc, pullback.condition, ← Category.assoc, isnd])
    (fun W q i k g h hg hh =>
      (chart_compat_step χ hfst hsnd U f (fun p => inv (χ (f p))) (fun p => IsIso.hom_inv_id _) q
        (iso q i g hg) g hg _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
      (chart_compat_step χ hfst hsnd U f (fun p => inv (χ (f p))) (fun p => IsIso.hom_inv_id _) q
        (iso q k h hh) h hh _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).symm)
  obtain ⟨_, -, uX⟩ := sheafHomGlue f cover hX π π (fun p => pullback.fst π (yoneda.map (f p)))
    (fun p => pullback.condition) (fun W q i k g h hg hh => by rw [pullback.lift_fst, pullback.lift_fst])
  obtain ⟨_, -, uY⟩ := sheafHomGlue f cover hY ρ ρ (fun p => pullback.fst ρ (yoneda.map (f p)))
    (fun p => pullback.condition) (fun W q i k g h hg hh => by rw [pullback.lift_fst, pullback.lift_fst])
  have h₁ : φ ≫ ψ = 𝟙 X := by
    refine (uX _ ⟨by rw [Category.assoc, hψ, hφ], fun p => ?_⟩).trans
      (uX _ ⟨Category.id_comp _, fun p => Category.comp_id _⟩).symm
    rw [← Category.assoc, ← hfst, Category.assoc, hψf, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have h₂ : ψ ≫ φ = 𝟙 Y := by
    refine (uY _ ⟨by rw [Category.assoc, hφ, hψ], fun p => ?_⟩).trans
      (uY _ ⟨Category.id_comp _, fun p => Category.comp_id _⟩).symm
    rw [← Category.assoc, hψf, Category.assoc, ← hfst, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  exact ⟨ψ, h₁, h₂⟩

end HodgeAtoms
