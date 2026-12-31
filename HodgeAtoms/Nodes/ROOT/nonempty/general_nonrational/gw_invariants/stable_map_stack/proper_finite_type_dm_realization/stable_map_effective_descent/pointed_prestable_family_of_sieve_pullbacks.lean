module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.prestable_scheme_model_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import TauCeti.AlgebraicGeometry.Sites.FppfAlgClosed
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

/-- A scheme over the base of a covering sieve whose pullbacks along the sieve are the total
spaces of pointed prestable families, with markings restricting to the local markings and genus
zero fibres locally, is itself a genus-zero pointed prestable family. -/
@[blueprint "pointed_prestable_family_of_sieve_pullbacks"]
theorem pointedPrestableFamilyOfSievePullbacks {B0 : Scheme.{0}} {S : Over B0}
    {C : Scheme.{0}} {π : C ⟶ S.left} {n : ℕ}
    (R : Sieve S) (hR : R ∈ Scheme.fppfTopology.over B0 S)
    (P : ∀ i : R.arrows.category, PointedPrestableFamily i.obj.left.left n)
    (A : ∀ i, (P i).total ⟶ C)
    (hsq : ∀ i, IsPullback (A i) (P i).toBase π i.obj.hom.left)
    (σ : Fin n → (S.left ⟶ C))
    (hσ : ∀ (i : R.arrows.category) (k : Fin n),
      (P i).marking k ≫ A i = i.obj.hom.left ≫ σ k)
    (hσπ : ∀ k, σ k ≫ π = 𝟙 S.left)
    (hgenus : ∀ i, GenusZero (P i).toBase) :
    ∃ hpre : PrestableFamily π, letI := hpre
      (Pairwise fun i j => Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
      (∀ j, Set.range (σ j) ⊆ π.smoothLocus) ∧ GenusZero π := by
  have hR₀ : Sieve.overEquiv S R ∈ Scheme.fppfTopology S.left := by
    rwa [GrothendieckTopology.mem_over_iff] at hR
  set idx : (Sieve.overEquiv S R).arrows.category → R.arrows.category :=
    fun a => ⟨Over.mk (Over.homMk a.obj.hom rfl :
      Over.mk (a.obj.hom ≫ S.hom) ⟶ S),
      (Sieve.overEquiv_iff R a.obj.hom).mp a.property⟩ with idx_def
  have hcover : Sieve.ofArrows (fun a : (Sieve.overEquiv S R).arrows.category => a.obj.left)
      (fun a => a.obj.hom) ∈ Scheme.fppfTopology S.left := by
    simpa only [Sieve.ofArrows_category] using hR₀
  have ha_marking : ∀ (a : (Sieve.overEquiv S R).arrows.category) (j : Fin n),
      ((MarkedCurveFamily.ofPointed (P (idx a))).marking j).hom ≫
        yoneda.map (A (idx a)) =
        yoneda.map a.obj.hom ≫ yoneda.map (σ j) := by
    intro a j
    have h1 : ((MarkedCurveFamily.ofPointed (P (idx a))).marking j).hom =
        yoneda.map ((P (idx a)).marking j) :=
      Spaces.AlgSpace.ofScheme_map_hom _
    have h2 : yoneda.map ((P (idx a)).marking j) ≫ yoneda.map (A (idx a)) =
        yoneda.map a.obj.hom ≫ yoneda.map (σ j) :=
      (yoneda.map_comp _ _).symm.trans
        ((congrArg yoneda.map (hσ (idx a) j)).trans (yoneda.map_comp _ _))
    exact (congrArg (fun t => t ≫ yoneda.map (A (idx a))) h1).trans h2
  have hid : IsPullback (𝟙 (yoneda.obj C)) (yoneda.map π) (yoneda.map π)
      (yoneda.map (𝟙 S.left)) := by
    rw [← yoneda.map_id C]
    exact (IsPullback.id_horiz π).map yoneda
  obtain ⟨hpre, σ', hσ', hdisj, hsm, hmark'⟩ := prestable_scheme_model_descent
    (fun a : (Sieve.overEquiv S R).arrows.category => a.obj.hom) hcover
    (yoneda.obj C) (yoneda.map π) (fun j => yoneda.map (σ j))
    (fun j => by rw [← yoneda.map_comp, hσπ j, yoneda.map_id])
    (fun a => MarkedCurveFamily.ofPointed (P (idx a)))
    (fun a => yoneda.map (A (idx a)))
    (fun a => (hsq (idx a)).map yoneda)
    ha_marking (𝟙 S.left) π (𝟙 (yoneda.obj C)) hid
  have hσeq : σ' = σ := by
    funext j
    apply yoneda.map_injective
    have h := hmark' j
    rw [Category.comp_id, yoneda.map_id, Category.id_comp] at h
    exact h
  subst hσeq
  refine ⟨hpre, hdisj, hsm, ?_⟩
  -- Genus zero: check on geometric fibres, lifting through the sieve.
  intro K _ _ s
  have htop : (Sieve.overEquiv S R).pullback s = ⊤ :=
    Scheme.eq_top_of_mem_fppfTopology_of_isAlgClosed K _
      (Scheme.fppfTopology.pullback_stable s hR₀)
  have hs_mem : (Sieve.overEquiv S R).arrows s := by
    have h1 : (Sieve.overEquiv S R).pullback s |>.arrows (𝟙 (Spec (.of K))) :=
      (Sieve.id_mem_iff_eq_top).mpr htop
    simpa using h1
  set a₀ : (Sieve.overEquiv S R).arrows.category := ⟨Over.mk s, hs_mem⟩ with a₀_def
  have key : ∀ {Y Y' : Scheme.{0}} (e : Y ≅ Y'),
      Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit Y'.ringCatSheaf) 1) →
        Subsingleton (Scheme.Modules.Cohomology
          (SheafOfModules.unit Y.ringCatSheaf) 1) := by
    intro Y Y' e hY'
    have htop' : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
    have h1 : Subsingleton (Scheme.Modules.cohomologyOn
        (SheafOfModules.unit Y'.ringCatSheaf) 1 e.hom.opensRange) := by
      rw [htop']
      let i := Scheme.Modules.cohomologyOnTopIso
        (SheafOfModules.unit Y'.ringCatSheaf) 1
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
      (SheafOfModules.unit Y'.ringCatSheaf) 1
    have h2 : Subsingleton (Scheme.Modules.Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (Scheme.Modules.cohomologyFunctor Y 1).mapIso
      (Scheme.Modules.restrictUnitIso e.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  have e1 : pullback π s ≅ (P (idx a₀)).total :=
    (IsPullback.isoPullback (hsq (idx a₀))).symm
  have e2 : (P (idx a₀)).total ≅ pullback (P (idx a₀)).toBase (𝟙 (Spec (.of K))) :=
    (IsPullback.id_horiz (P (idx a₀)).toBase).isoPullback
  exact key (e1 ≪≫ e2) (hgenus (idx a₀) K (𝟙 (Spec (.of K))))

end HodgeAtoms.HilbertGraph
