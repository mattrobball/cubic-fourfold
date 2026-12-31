module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

/-- Sections commute with base change: over a cartesian square of families, compatible sections
form a cartesian square. -/
theorem isPullback_section {X X' S S' : Scheme.{u}} {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S}
    {b : S' ⟶ S} (sq : IsPullback a p' p b) {x : S ⟶ X} {x' : S' ⟶ X'} (hx : x ≫ p = 𝟙 S)
    (hx' : x' ≫ p' = 𝟙 S') (h : x' ≫ a = b ≫ x) : IsPullback x' b a x := by
  refine (IsPullback.of_bot (h₁₁ := b) (v₁₁ := x') (v₁₂ := x) (h₂₁ := a) ?_ h.symm sq).flip
  rw [hx, hx']
  exact IsPullback.of_vert_isIso ⟨by simp⟩

/-- Pulling back a section of the target along a morphism of families, tested on objects. -/
theorem isPullback_section_iff {C T Y S : Scheme.{u}} {π : C ⟶ T} {q : T ⟶ S} {p : Y ⟶ S}
    {g : C ⟶ Y} (hg : g ≫ p = π ≫ q) {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) {z : S ⟶ Y}
    (hz : z ≫ p = 𝟙 S) :
    IsPullback x q g z ↔
      ∀ (Z : Scheme.{u}) (a : Z ⟶ C), a ≫ g = a ≫ π ≫ q ≫ z ↔ a = a ≫ π ≫ x := by
  constructor
  · intro h Z a
    constructor
    · intro ha
      have e : h.lift a (a ≫ π ≫ q) (by simpa using ha) = a ≫ π := by
        rw [← Category.comp_id (h.lift a (a ≫ π ≫ q) _), ← hx, ← Category.assoc, h.lift_fst]
      calc a = h.lift a (a ≫ π ≫ q) (by simpa using ha) ≫ x := (h.lift_fst _ _ _).symm
        _ = a ≫ π ≫ x := by rw [e, Category.assoc]
    · intro ha
      calc a ≫ g = (a ≫ π ≫ x) ≫ g := by rw [← ha]
        _ = a ≫ π ≫ q ≫ z := by simp only [Category.assoc, h.w]
  · intro h
    have w : x ≫ g = q ≫ z := by
      have := (h T x).2 (by rw [← Category.assoc, hx, Category.id_comp])
      rwa [← Category.assoc x π, hx, Category.id_comp] at this
    have key {Z : Scheme.{u}} (a : Z ⟶ C) (b : Z ⟶ S) (hab : a ≫ g = b ≫ z) :
        b = a ≫ π ≫ q ∧ a = a ≫ π ≫ x := by
      have hb : b = a ≫ π ≫ q := by
        rw [← hg, ← Category.assoc, hab, Category.assoc, hz, Category.comp_id]
      exact ⟨hb, (h Z a).1 (by rw [hab, hb]; simp only [Category.assoc])⟩
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ π) (fun s => ?_) (fun s => ?_)
      (fun s m hm _ => ?_)⟩⟩
    · rw [Category.assoc]; exact (key s.fst s.snd s.condition).2.symm
    · rw [Category.assoc]; exact (key s.fst s.snd s.condition).1.symm
    · rw [← hm, Category.assoc, hx, Category.comp_id]

/-- The projective line over a base over `Spec A`, on a chart of the base. -/
theorem isPullback_chart_projectiveLine {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {T : Scheme.{u}} (q : T ⟶ Spec (.of A)) (f : Spec (.of R) ⟶ T)
    (hf : f ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A R))) :
    ∃ e : projectiveLine R ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q,
      e ≫ pullback.fst _ _ = baseChangeProjection A R ∧
      IsPullback e (projectiveLine R ↘ Spec (.of R))
        (pullback.snd (projectiveLine A ↘ Spec (.of A)) q) f := by
  have sq := isPullback_baseChangeProjection A R
  rw [← hf] at sq
  refine ⟨pullback.lift (baseChangeProjection A R) ((projectiveLine R ↘ Spec (.of R)) ≫ f)
    (by rw [sq.w, Category.assoc]), pullback.lift_fst _ _ _, ?_⟩
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ q)
  rw [pullback.lift_fst]
  exact sq

theorem polynomialPoint_id_over {R : Type u} [CommRing R] (i : Fin 2) (r : R) :
    polynomialPoint R (RingHom.id R) i r ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _ := by
  rw [polynomialPoint_over]; exact Spec.map_id _

theorem polynomialPoint_id_baseChange (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
    (i : Fin 2) (r : A) :
    polynomialPoint R (RingHom.id R) i (algebraMap A R r) ≫ baseChangeProjection A R =
      Spec.map (CommRingCat.ofHom (algebraMap A R)) ≫ polynomialPoint A (RingHom.id A) i r := by
  rw [polynomialPoint_comp_baseChangeProjection, SpecMap_polynomialPoint]
  rfl

/-- The marked points of `ℙ¹_R` are the pullbacks of compatible sections of `ℙ¹_T`. -/
theorem polynomialPoint_id_comp_chart {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {T : Scheme.{u}} {q : T ⟶ Spec (.of A)} {f : Spec (.of R) ⟶ T}
    (hf : f ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {e : projectiveLine R ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q}
    (he : e ≫ pullback.fst _ _ = baseChangeProjection A R)
    (sq : IsPullback e (projectiveLine R ↘ Spec (.of R))
      (pullback.snd (projectiveLine A ↘ Spec (.of A)) q) f)
    (i : Fin 2) (r : A) {s : T ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q}
    (hs : s ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) i r)
    (hs' : s ≫ pullback.snd _ _ = 𝟙 T) :
    polynomialPoint R (RingHom.id R) i (algebraMap A R r) ≫ e = f ≫ s := by
  apply pullback.hom_ext
  · rw [Category.assoc, he, polynomialPoint_id_baseChange, Category.assoc, hs,
      ← Category.assoc f, hf]
  · rw [Category.assoc, sq.w, ← Category.assoc, polynomialPoint_id_over, Category.assoc, hs',
      Category.id_comp, Category.comp_id]

/-- **Rigidity over any base.** A morphism `ℙ¹_T ⟶ ℙ¹_A` over the base, under which `0` and `∞`
pull back to `0` and `∞` and which takes `1` to `1`, is the projection. -/
theorem eq_fst_of_isPullback {A : Type u} [CommRing A] {T : Scheme.{u}} (q : T ⟶ Spec (.of A))
    {s0 s1 si : T ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q}
    (hs0 : s0 ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 0)
    (hs0' : s0 ≫ pullback.snd _ _ = 𝟙 T)
    (hs1 : s1 ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hs1' : s1 ≫ pullback.snd _ _ = 𝟙 T)
    (hsi : si ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 1 0)
    (hsi' : si ≫ pullback.snd _ _ = 𝟙 T)
    (h : pullback (projectiveLine A ↘ Spec (.of A)) q ⟶ projectiveLine A)
    (hover : h ≫ (projectiveLine A ↘ Spec (.of A)) = pullback.snd _ _ ≫ q)
    (h0 : IsPullback s0 q h (polynomialPoint A (RingHom.id A) 0 0))
    (hi : IsPullback si q h (polynomialPoint A (RingHom.id A) 1 0))
    (h1 : s1 ≫ h = q ≫ polynomialPoint A (RingHom.id A) 0 1) : h = pullback.fst _ _ := by
  let c := T.affineOpenCover
  refine Scheme.Cover.hom_ext (c.openCover.pullback₁
    (pullback.snd (projectiveLine A ↘ Spec (.of A)) q)) _ _ fun j => ?_
  let R : CommRingCat.{u} := c.X j
  let f : Spec (.of R) ⟶ T := c.f j
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (f ≫ q)
  let _ : Algebra A R := ψ.hom.toAlgebra
  have hf : f ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A R)) := hψ.symm
  obtain ⟨e, he, sq⟩ := isPullback_chart_projectiveLine q f hf
  have hc (i : Fin 2) (r : A) {s : T ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q}
      (hs : s ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) i r)
      (hs' : s ≫ pullback.snd _ _ = 𝟙 T) :=
    polynomialPoint_id_comp_chart hf he sq i r hs hs'
  have hc0 := hc 0 0 hs0 hs0'
  have hci := hc 1 0 hsi hsi'
  have hc1 := hc 0 1 hs1 hs1'
  rw [map_zero] at hc0 hci
  rw [map_one] at hc1
  have key : e ≫ h = baseChangeProjection A R := by
    refine eq_baseChangeProjection_of_isPullback (e ≫ h) ?_ ?_ ?_ ?_
    · rw [Category.assoc, hover, ← Category.assoc, sq.w, Category.assoc, hf]
    · rw [← hf]
      exact (isPullback_section sq hs0' (polynomialPoint_id_over 0 0) hc0).paste_vert h0
    · rw [← hf, ← polynomialPoint_zero, ← polynomialPoint_zero]
      exact (isPullback_section sq hsi' (polynomialPoint_id_over 1 0) hci).paste_vert hi
    · rw [← Category.assoc, hc1, Category.assoc, h1, ← Category.assoc, hf]
  have hfst : pullback.fst (pullback.snd (projectiveLine A ↘ Spec (.of A)) q) f =
      sq.isoPullback.inv ≫ e := sq.isoPullback_inv_fst.symm
  change pullback.fst (pullback.snd (projectiveLine A ↘ Spec (.of A)) q) f ≫ h =
    pullback.fst (pullback.snd (projectiveLine A ↘ Spec (.of A)) q) f ≫ pullback.fst _ _
  rw [hfst, Category.assoc, Category.assoc, key, he]
end HodgeAtoms
