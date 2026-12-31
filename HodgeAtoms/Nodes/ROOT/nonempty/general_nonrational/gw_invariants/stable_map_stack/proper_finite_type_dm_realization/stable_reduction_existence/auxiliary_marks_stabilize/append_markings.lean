module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.sections_over_local_base

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Replacing the markings of a prestable map by equal ones does not change it. -/
private theorem prestableMap_eq_of_marking_eq {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (m : Fin n → (S ⟶ F.curve.total)) (h1 h2 h3)
    (hm : ∀ i, m i = F.curve.marking i) :
    (⟨⟨F.curve.total, F.curve.toBase, m, h1, h2, h3⟩, F.map, F.w⟩ :
      PrestableMap q n) = F := by
  obtain rfl : m = F.curve.marking := funext hm
  rfl

/-- **Adding markings over a local base.** Let `F` be a prestable map over `S`, `g` a morphism from
the spectrum of a local ring `A` to `S` and `μ₁, …, μᵣ` lifts of `g` to the source curve. If at a
geometric point over the closed point of `A` they have pairwise different smooth values that are
also different from the markings, they can be added to the markings of the base change of `F`
along `g`. -/
theorem exists_append_markings {V S : Scheme.{u}} {q : V ⟶ S} {n r : ℕ} (F : PrestableMap q n)
    {A : Type u} [CommRing A] [IsLocalRing A] (g : Spec (.of A) ⟶ S) {Ω : Type u} [Field Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A))
    (hs : s (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint A)
    (μ : Fin r → (Spec (.of A) ⟶ F.curve.total)) (hμ : ∀ i, μ i ≫ F.curve.toBase = g)
    (hsm : ∀ i, μ i (IsLocalRing.closedPoint A) ∈ F.curve.toBase.smoothLocus)
    (p : Fin r → (Spec (.of Ω) ⟶ pullback F.curve.toBase (s ≫ g)))
    (hp1 : ∀ i, p i ≫ pullback.fst F.curve.toBase (s ≫ g) = s ≫ μ i)
    (hp2 : ∀ i, p i ≫ pullback.snd F.curve.toBase (s ≫ g) = 𝟙 _)
    (hinj : Function.Injective fun i => p i (IsLocalRing.closedPoint Ω))
    (hold : ∀ i j, p i (IsLocalRing.closedPoint Ω) ≠
      (F.curve.pullback (s ≫ g)).marking j (IsLocalRing.closedPoint Ω)) :
    ∃ (W : PrestableMap (pullback.snd q g) (n + r))
      (h : (W.curve.pullback s).total ≅ pullback F.curve.toBase (s ≫ g)),
      W.reindex (Fin.castAddEmb r) = F.pullback g ∧
        ∀ i, (W.curve.pullback s).marking (Fin.natAdd n i) ≫ h.hom = p i := by
  let f := F.curve.toBase
  let b : Fin n → (Spec (.of A) ⟶ pullback f g) := (F.curve.pullback g).marking
  let a : Fin r → (Spec (.of A) ⟶ pullback f g) := fun i =>
    pullback.lift (μ i) (𝟙 _) ((hμ i).trans (Category.id_comp g).symm)
  let m : Fin (n + r) → (Spec (.of A) ⟶ pullback f g) := Fin.addCases b a
  have hml : ∀ j, m (Fin.castAdd r j) = b j := fun j => Fin.addCases_left j
  have hmr : ∀ i, m (Fin.natAdd n i) = a i := fun i => Fin.addCases_right i
  have hb1 : ∀ j, b j ≫ pullback.fst f g = g ≫ F.curve.marking j :=
    fun j => F.curve.pullback_marking_fst g j
  have hb2 : ∀ j, b j ≫ pullback.snd f g = 𝟙 _ := fun j => F.curve.pullback_marking_snd g j
  have ha1 : ∀ i, a i ≫ pullback.fst f g = μ i := fun i => pullback.lift_fst _ _ _
  have ha2 : ∀ i, a i ≫ pullback.snd f g = 𝟙 _ := fun i => pullback.lift_snd _ _ _
  have hm2 : ∀ i, m i ≫ pullback.snd f g = 𝟙 _ :=
    Fin.addCases (fun j => by rw [hml, hb2]) (fun i => by rw [hmr, ha2])
  -- the values of all the sections at the geometric point
  let P : Fin (n + r) → (Spec (.of Ω) ⟶ pullback f (s ≫ g)) :=
    Fin.addCases (F.curve.pullback (s ≫ g)).marking p
  have hPl : ∀ j, P (Fin.castAdd r j) = (F.curve.pullback (s ≫ g)).marking j :=
    fun j => Fin.addCases_left j
  have hPr : ∀ i, P (Fin.natAdd n i) = p i := fun i => Fin.addCases_right i
  have hP1 : ∀ i, P i ≫ pullback.fst f (s ≫ g) = (s ≫ m i) ≫ pullback.fst f g := by
    refine Fin.addCases (fun j => ?_) (fun i => ?_)
    · rw [hPl, hml, Category.assoc, hb1]
      exact (F.curve.pullback_marking_fst (s ≫ g) j).trans (Category.assoc _ _ _)
    · rw [hPr, hmr, Category.assoc, ha1]
      exact hp1 i
  have hP2 : ∀ i, P i ≫ pullback.snd f (s ≫ g) = 𝟙 _ := by
    refine Fin.addCases (fun j => ?_) (fun i => ?_)
    · rw [hPl]
      exact F.curve.pullback_marking_snd (s ≫ g) j
    · rw [hPr]
      exact hp2 i
  have hPinj : ∀ i j, P i (IsLocalRing.closedPoint Ω) = P j (IsLocalRing.closedPoint Ω) →
      i = j := by
    have hpt : ∀ {g₁ g₂ : Spec (.of Ω) ⟶ pullback f (s ≫ g)}, g₁ = g₂ →
        g₁ (IsLocalRing.closedPoint Ω) = g₂ (IsLocalRing.closedPoint Ω) := by
      rintro _ _ rfl
      rfl
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) <;> intro h
    · replace h := (hpt (hPl i)).symm.trans (h.trans (hpt (hPl j)))
      by_contra hij
      exact (F.curve.pullback (s ≫ g)).marking_apply_ne (fun h' => hij (congrArg _ h')) _ h
    · replace h := (hpt (hPl i)).symm.trans (h.trans (hpt (hPr j)))
      exact absurd h.symm (hold j i)
    · replace h := (hpt (hPr i)).symm.trans (h.trans (hpt (hPl j)))
      exact absurd h (hold i j)
    · replace h := (hpt (hPr i)).symm.trans (h.trans (hpt (hPr j)))
      exact congrArg _ (hinj h)
  have hsep : IsSeparated (pullback.snd f g) := inferInstance
  have hdisj : Pairwise fun i j => Disjoint (Set.range (m i)) (Set.range (m j)) := by
    intro i j hij
    refine disjoint_range_of_apply_closedPoint_ne (m i) (m j) (hm2 i) (hm2 j) fun h => hij ?_
    have h1 := comp_eq_comp_of_section_apply_eq (m i) (m j) (hm2 i) (hm2 j) s
      ((congrArg (m i) hs).trans (h.trans (congrArg (m j) hs).symm))
    have h2 : P i = P j := pullback.hom_ext (by rw [hP1, hP1, h1]) (by rw [hP2, hP2])
    exact hPinj i j (by rw [h2])
  have hsmooth : ∀ i, Set.range (m i) ⊆ (pullback.snd f g).smoothLocus := by
    refine Fin.addCases (fun j => ?_) (fun i => ?_)
    · rw [hml]
      exact (F.curve.pullback g).range_marking_subset_smoothLocus j
    · rw [hmr]
      refine range_subset_of_apply_closedPoint_mem _ _ ?_
      refine Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd f g ?_
      have h1 : pullback.fst f g (a i (IsLocalRing.closedPoint A)) =
          μ i (IsLocalRing.closedPoint A) :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(ha1 i) (IsLocalRing.closedPoint A))
      exact Set.mem_of_eq_of_mem (s := (f.smoothLocus : Set F.curve.total)) h1 (hsm i)
  have hpre : PrestableFamily (pullback.snd f g) := (F.curve.pullback g).prestableFamily
  let C : PointedPrestableFamily (Spec (.of A)) (n + r) :=
    ⟨pullback f g, pullback.snd f g, m, hm2, hdisj, hsmooth⟩
  let W : PrestableMap (pullback.snd q g) (n + r) := ⟨C, (F.pullback g).map, (F.pullback g).w⟩
  refine ⟨W, pullbackLeftPullbackSndIso f g s, ?_, fun i => ?_⟩
  · exact prestableMap_eq_of_marking_eq (F.pullback g) (fun j => m (Fin.castAddEmb r j)) _ _ _ hml
  · refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((C.pullback s).marking (Fin.natAdd n i) ≫ ·)
        (pullbackLeftPullbackSndIso_hom_fst f g s)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ pullback.fst f g) (C.pullback_marking_fst s (Fin.natAdd n i))).trans ?_
      refine (hP1 (Fin.natAdd n i)).symm.trans ?_
      rw [hPr]
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg ((C.pullback s).marking (Fin.natAdd n i) ≫ ·)
        (pullbackLeftPullbackSndIso_hom_snd f g s)).trans ?_
      exact (C.pullback_marking_snd s (Fin.natAdd n i)).trans (hp2 i).symm

end HodgeAtoms.Stack
