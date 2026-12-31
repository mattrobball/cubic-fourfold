module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleGroupoidQuotientGlue
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids Stacks.Morphisms
open _root_.Stacks.AlgebraicGeometry.GroupoidScheme.InvariantCoverGlue

namespace HodgeAtoms.Stack

universe u

/-- Terminal-base glue bridge for the invariant affine quotient (Tag 0DUS, atlas step):
for a groupoid scheme `G'` with finite locally free source and target and an invariant
affine open cover `Q` of its object scheme, the invariant spectra of the restricted
pieces glue (over the terminal scheme) to a scheme `N`; the glued morphism `q` restricts
on each piece to the invariant quotient map followed by the chart inclusion, each piece
square is a pullback, and `q` is surjective and universally closed. This is the
`InvariantCoverGlue` gluing of StacksFrontier with the extra affine-groupoid base map
removed, by gluing over the terminal scheme instead. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover_atlas_invariant_glue"]
theorem exists_terminalGluedInvariantQuotient {S : Scheme.{u}} (G' : GroupoidScheme S)
    [IsFiniteLocallyFree G'.source.left] [IsFiniteLocallyFree G'.target.left]
    {I : Type u} (Q : I → G'.objects.left.Opens) (hQ : ∀ i, IsInvariantOpen G' (Q i))
    (hQa : ∀ i, IsAffineOpen (Q i)) (hcov : ∀ w, ∃ i, w ∈ Q i) :
    ∃ (N : Scheme.{u}) (q : G'.objects.left ⟶ N)
      (ι : ∀ i, pieceSpec G' Q hQ i ⟶ N),
      (∀ i, IsOpenImmersion (ι i)) ∧
      (∀ i, pieceIncl G' Q hQ i ≫ q = pieceQuot G' Q hQ i ≫ ι i) ∧
      (∀ i, IsPullback (pieceIncl G' Q hQ i) (pieceQuot G' Q hQ i) q (ι i)) ∧
      Surjective q ∧ UniversallyClosed q := by
  classical
  -- The gluing datum of the invariant spectra over the terminal scheme.
  let D : Stacks.AlgebraicGeometry.Scheme.GlueDataOverBase (Limits.terminal Scheme.{u}) :=
    { J := I
      obj := pieceSpec G' Q hQ
      proj := fun _ => terminal.from _
      overlap := overlap G' Q hQ hQa
      overlap_self := overlap_self G' Q hQ hQa
      t := tmap G' Q hQ hQa
      t_over := fun i j => Subsingleton.elim _ _
      t_self := tmap_self G' Q hQ hQa
      t' := tprime G' Q hQ hQa
      t'_fac := tprime_fac G' Q hQ hQa
      cocycle := tprime_cocycle G' Q hQ hQa }
  -- The open cover of the object scheme by the invariant pieces.
  let 𝒰q : G'.objects.left.OpenCover :=
    Scheme.Cover.mkOfCovers I (fun i => (piece G' Q hQ i).objects.left) (pieceIncl G' Q hQ)
      (fun w => (hcov w).imp fun _ hi => ⟨⟨w, hi⟩, rfl⟩)
      (fun _ => inferInstance)
  -- The pullback of two pieces maps into their overlap preimage.
  have range_pullbackFst_subset : ∀ i j : I,
      Set.range (pullback.fst (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j)) ⊆
        (overlapPreimage G' Q hQ hQa i j : Set _) := by
    intro i j
    rintro _ ⟨z, rfl⟩
    change _ ∈ Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G' Q hQ i) (overlap G' Q hQ hQa i j)
    rw [quotientPreimage_overlap G' Q hQ hQa i j]
    change (pieceIncl G' Q hQ i) (pullback.fst (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j) z) ∈ Q j
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (Scheme.Opens.range_ι (Q j)).le ⟨_, rfl⟩
  -- The maps `Q i ⟶ N_i ⟶ N` and `Q j ⟶ N_j ⟶ N` agree on `Q i ∩ Q j`.
  have glue_condition : ∀ i j : I,
      pullback.fst (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j) ≫ pieceQuot G' Q hQ i ≫
          D.ι i =
        pullback.snd (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j) ≫ pieceQuot G' Q hQ j ≫
          D.ι j := by
    intro i j
    let ℓ := IsOpenImmersion.lift (overlapPreimage G' Q hQ hQa i j).ι
      (pullback.fst (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j))
      (by rw [Scheme.Opens.range_ι]; exact range_pullbackFst_subset i j)
    have hℓ : ℓ ≫ (overlapPreimage G' Q hQ hQa i j).ι =
        pullback.fst (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j) := IsOpenImmersion.lift_fac _ _ _
    have hℓ' : ℓ ≫ overlapIncl G' Q hQ hQa i j =
        pullback.snd (pieceIncl G' Q hQ i) (pieceIncl G' Q hQ j) := by
      refine (cancel_mono (pieceIncl G' Q hQ j)).1 ?_
      rw [Category.assoc, overlapIncl_ι, ← Category.assoc, hℓ, pullback.condition]
    rw [← hℓ, ← hℓ', Category.assoc, Category.assoc, ← Category.assoc _ (pieceQuot G' Q hQ i),
      ← quotientRestrict_ι, ← Category.assoc (overlapIncl _ _ _ _ i j),
      ← quotientRestrict_transition, ← tmap_ι]
    simp only [Category.assoc]
    congr 2
    exact (D.t_ι i j).symm
  -- The glued quotient map.
  let q : G'.objects.left ⟶ D.glued :=
    𝒰q.glueMorphisms (fun i => pieceQuot G' Q hQ i ≫ D.ι i) glue_condition
  have pieceIncl_gluedQuot : ∀ i : I,
      pieceIncl G' Q hQ i ≫ q = pieceQuot G' Q hQ i ≫ D.ι i :=
    fun i => Scheme.Cover.ι_glueMorphisms 𝒰q _ _ i
  have gluedQuot_pieceIncl_apply : ∀ (i : I) (w : (piece G' Q hQ i).objects.left),
      q (pieceIncl G' Q hQ i w) = D.ι i (pieceQuot G' Q hQ i w) := by
    intro i w
    rw [← Scheme.Hom.comp_apply, pieceIncl_gluedQuot, Scheme.Hom.comp_apply]
  -- The inverse image of the `i`-th chart is `Q i`.
  have preimage_opensRange_gluedι : ∀ i : I,
      q ⁻¹ᵁ (D.ι i).opensRange = Q i := by
    intro i
    ext w
    refine ⟨fun hw => ?_, fun hw =>
      ⟨_, (gluedQuot_pieceIncl_apply i ⟨w, hw⟩).symm⟩⟩
    obtain ⟨j, hj⟩ := hcov w
    have hmem : pieceQuot G' Q hQ j ⟨w, hj⟩ ∈
        (D.ι j) ⁻¹ᵁ (D.ι i).opensRange := by
      change _ ∈ (D.ι i).opensRange
      rwa [← gluedQuot_pieceIncl_apply j ⟨w, hj⟩]
    rw [D.preimage_opensRange_ι] at hmem
    exact (mem_overlap_iff G' Q hQ hQa j i _).1 hmem
  -- Each piece square is a pullback.
  have hpb : ∀ i : I,
      IsPullback (pieceIncl G' Q hQ i) (pieceQuot G' Q hQ i) q (D.ι i) := by
    intro i
    set ι := D.ι i with hιdef
    have e : pieceIncl G' Q hQ i = (Q i).ι := rfl
    let g : (Q i).toScheme ⟶ pieceSpec G' Q hQ i := pieceQuot G' Q hQ i
    have h := Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_opens_ι_of_eq_preimage q
      ι.opensRange (Q i) (preimage_opensRange_gluedι i).symm
      (g ≫ ι.isoOpensRange.hom) (by
        rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, ← e]
        exact (pieceIncl_gluedQuot i).symm)
    rw [e]
    exact IsPullback.of_iso h (Iso.refl _) (Iso.refl _) ι.isoOpensRange.symm (Iso.refl _)
      (by simp) (by
        change (g ≫ ι.isoOpensRange.hom) ≫ ι.isoOpensRange.inv = 𝟙 _ ≫ g
        simp) (by simp) (by simp)
  -- Instances on each piece.
  have piece_inst : ∀ i : I, IsAffine (piece G' Q hQ i).objects.left ∧
      IsAffine (piece G' Q hQ i).arrows.left ∧
      IsFiniteLocallyFree (piece G' Q hQ i).source.left ∧
      IsFiniteLocallyFree (piece G' Q hQ i).target.left := fun i =>
    ⟨piece_isAffine_objects G' Q hQ hQa i, piece_isAffine_arrows G' Q hQ hQa i,
      piece_flf_source G' Q hQ i, piece_flf_target G' Q hQ i⟩
  -- `q` is surjective.
  have hqsurj : Surjective q := by
    refine ⟨fun n => ?_⟩
    obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective n
    obtain ⟨h1, h2, h3, h4⟩ := piece_inst i
    haveI := h1
    haveI := h2
    haveI := h3
    haveI := h4
    obtain ⟨x, hx⟩ := Stacks.AlgebraicGeometry.GroupoidScheme.surjective_objectsToInvariantSpectrum (piece G' Q hQ i) y
    refine ⟨pieceIncl G' Q hQ i x, ?_⟩
    rw [gluedQuot_pieceIncl_apply, hx, hy]
  -- `q` is universally closed: use Zariski locality at the target along the glue charts.
  have hqUC : UniversallyClosed q := by
    let 𝒰N : D.glued.OpenCover :=
      Scheme.Cover.mkOfCovers I (pieceSpec G' Q hQ) D.ι
        (fun n => D.ι_jointly_surjective n)
        (fun _ => inferInstance)
    refine IsZariskiLocalAtTarget.of_openCover 𝒰N (fun i => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := piece_inst i
    haveI := h1
    haveI := h2
    haveI := h3
    haveI := h4
    haveI : UniversallyClosed (pieceQuot G' Q hQ i) :=
      Stacks.AlgebraicGeometry.GroupoidScheme.universallyClosed_objectsToInvariantSpectrum (piece G' Q hQ i)
    haveI : UniversallyClosed ((hpb i).isoPullback.hom ≫ pullback.snd q (D.ι i)) := by
      rw [(hpb i).isoPullback_hom_snd]
      exact ‹UniversallyClosed (pieceQuot G' Q hQ i)›
    haveI : Surjective ((hpb i).isoPullback.hom :
        (piece G' Q hQ i).objects.left ⟶ pullback q (D.ι i)) := inferInstance
    show UniversallyClosed (pullback.snd q (D.ι i))
    exact UniversallyClosed.of_comp_surjective (hpb i).isoPullback.hom (pullback.snd q (D.ι i))
  exact ⟨D.glued, q, D.ι, fun i => inferInstance, pieceIncl_gluedQuot, hpb, hqsurj, hqUC⟩

end HodgeAtoms.Stack
