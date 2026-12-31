module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleGroupoidQuotientGlue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.AlgebraicGeometry.OpensCoverHom
import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Stacks.Groupoids Stacks.Morphisms
open _root_.Stacks.AlgebraicGeometry.GroupoidScheme.InvariantCoverGlue
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The piece maps `χ i` glue to a morphism `r : N ⟶ M` from the glued quotient: the
agreement on overlaps is checked through the restricted quotient map of the `i`-th piece
(`quotientRestrict_ext`), using the pullback chart squares to read arrows of the overlap
in either piece. -/
@[blueprint "glue_iso_piece_maps_glue"]
theorem pieceMaps_glue {B : Scheme.{u}} (G : GroupoidScheme B)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    {I : Type u} (Q : I → G.objects.left.Opens) (hQ : ∀ i, IsInvariantOpen G (Q i))
    (hQa : ∀ i, IsAffineOpen (Q i))
    (hcov : ∀ w, ∃ i, w ∈ Q i)
    (N : Scheme.{u}) (q : G.objects.left ⟶ N)
    (ι : ∀ i, pieceSpec G Q hQ i ⟶ N)
    (hιopen : ∀ i, IsOpenImmersion (ι i))
    (hιrestrict : ∀ i, pieceIncl G Q hQ i ≫ q = pieceQuot G Q hQ i ≫ ι i)
    (hpb : ∀ i, IsPullback (pieceIncl G Q hQ i) (pieceQuot G Q hQ i) q (ι i))
    (hqsurj : Surjective q)
    {P M : Scheme.{u}} (eU : G.objects.left ≅ P) (pP : P ⟶ M)
    (χ : ∀ i, pieceSpec G Q hQ i ⟶ M)
    (hχ : ∀ i, pieceQuot G Q hQ i ≫ χ i =
      pieceIncl G Q hQ i ≫ eU.hom ≫ pP) :
    ∃ r : N ⟶ M, (∀ i, ι i ≫ r = χ i) ∧ q ≫ r = eU.hom ≫ pP := by
  classical
  -- Glue the `χ i` to `r : N ⟶ M` along the open cover by the ranges of the `ι i`.
  let Ucover : I → N.Opens := fun i => letI := hιopen i; (ι i).opensRange
  have hWcover : ∀ x : N, ∃ i, x ∈ Ucover i := by
    intro x
    obtain ⟨w, rfl⟩ := (surjective_iff q).mp hqsurj x
    obtain ⟨i, hi⟩ := hcov w
    refine ⟨i, ?_⟩
    have := hιopen i
    show q w ∈ (ι i).opensRange
    refine ⟨pieceQuot G Q hQ i ⟨w, hi⟩, ?_⟩
    have h := congrArg (fun f : (piece G Q hQ i).objects.left ⟶ N => f ⟨w, hi⟩)
      (hιrestrict i)
    exact h.symm
  let gW : ∀ i, (Ucover i).toScheme ⟶ M := fun i =>
    letI := hιopen i; (ι i).isoOpensRange.inv ≫ χ i
  have hgcompat : ∀ i j, N.homOfLE (inf_le_left : Ucover i ⊓ Ucover j ≤ Ucover i) ≫ gW i =
      N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ Ucover j) ≫ gW j := by
    intro i j
    have := hιopen i
    have := hιopen j
    set Xij : (pieceSpec G Q hQ i).Opens := (ι i) ⁻¹ᵁ (ι j).opensRange with hXij
    set α : (Ucover i ⊓ Ucover j).toScheme ⟶ pieceSpec G Q hQ i :=
      IsOpenImmersion.lift (ι i) ((Ucover i ⊓ Ucover j).ι) (by
        rintro _ ⟨p, rfl⟩
        exact p.property.1) with hαdef
    set τ : (Ucover i ⊓ Ucover j).toScheme ⟶ Xij.toScheme :=
      IsOpenImmersion.lift Xij.ι α (by
        rintro _ ⟨p, rfl⟩
        refine ⟨⟨α p, ?_⟩, rfl⟩
        show ι i (α p) ∈ (ι j).opensRange
        have hαp : ι i (α p) = (Ucover i ⊓ Ucover j).ι p :=
          congrArg (fun f => f p) (IsOpenImmersion.lift_fac (ι i) ((Ucover i ⊓ Ucover j).ι) _)
        rw [hαp]
        exact p.property.2) with hτdef
    set β : Xij.toScheme ⟶ pieceSpec G Q hQ j :=
      IsOpenImmersion.lift (ι j) (Xij.ι ≫ ι i) (by
        rintro _ ⟨x, rfl⟩
        exact x.property) with hβdef
    set inclij : (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).toScheme ⟶
        (piece G Q hQ j).objects.left :=
      IsOpenImmersion.lift (pieceIncl G Q hQ j)
        ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι ≫ pieceIncl G Q hQ i) (by
          rintro _ ⟨p, rfl⟩
          have hmem : pieceIncl G Q hQ i
              ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι p) ∈
              (pieceIncl G Q hQ j).opensRange := by
            rw [← Stacks.AlgebraicGeometry.preimage_opensRange_of_isPullback (hpb j)]
            show q (pieceIncl G Q hQ i
              ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι p)) ∈ (ι j).opensRange
            have h := congrArg
              (fun f : (piece G Q hQ i).objects.left ⟶ N =>
                f ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι p)) (hιrestrict i)
            have h2 : q (pieceIncl G Q hQ i
                ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι p)) =
                ι i (pieceQuot G Q hQ i
                  ((Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι p)) := h
            rw [h2]
            exact p.property
          exact hmem) with hincldef
    have hαfac : α ≫ ι i = (Ucover i ⊓ Ucover j).ι := IsOpenImmersion.lift_fac _ _ _
    have hτfac : τ ≫ Xij.ι = α := IsOpenImmersion.lift_fac _ _ _
    have hβfac : β ≫ ι j = Xij.ι ≫ ι i := IsOpenImmersion.lift_fac _ _ _
    have hinclfac : inclij ≫ pieceIncl G Q hQ j =
        (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι ≫
          pieceIncl G Q hQ i := IsOpenImmersion.lift_fac _ _ _
    have hαeq : α = N.homOfLE (inf_le_left : Ucover i ⊓ Ucover j ≤ Ucover i) ≫
        (ι i).isoOpensRange.inv := by
      refine (cancel_mono (ι i)).1 ?_
      rw [hαfac, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
      show (Ucover i ⊓ Ucover j).ι =
        N.homOfLE (inf_le_left : Ucover i ⊓ Ucover j ≤ (ι i).opensRange) ≫
          ((ι i).opensRange).ι
      rw [Scheme.homOfLE_ι]
    have hτβ : τ ≫ β = N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ Ucover j) ≫
        (ι j).isoOpensRange.inv := by
      refine (cancel_mono (ι j)).1 ?_
      calc (τ ≫ β) ≫ ι j = (Ucover i ⊓ Ucover j).ι := by
            rw [Category.assoc, hβfac, ← Category.assoc, hτfac, hαfac]
        _ = (N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ Ucover j) ≫
              (ι j).isoOpensRange.inv) ≫ ι j := by
            rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
            show (Ucover i ⊓ Ucover j).ι =
              N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ (ι j).opensRange) ≫
                ((ι j).opensRange).ι
            rw [Scheme.homOfLE_ι]
    have hβq : Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ β =
        inclij ≫ pieceQuot G Q hQ j := by
      refine (cancel_mono (ι j)).1 ?_
      calc (Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ β) ≫ ι j
          = (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι ≫
              pieceIncl G Q hQ i ≫ q := by
            rw [Category.assoc, hβfac, ← Category.assoc,
              quotientRestrict_ι G Q hQ i Xij, Category.assoc, ← hιrestrict i]
        _ = (inclij ≫ pieceQuot G Q hQ j) ≫ ι j := by
            simp only [Category.assoc]
            rw [← hιrestrict j, ← Category.assoc inclij (pieceIncl G Q hQ j) q,
              hinclfac,
              Category.assoc
                (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι
                (pieceIncl G Q hQ i) q]
    have hquot : Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ (Xij.ι ≫ χ i) =
        Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ (β ≫ χ j) := by
      calc Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ (Xij.ι ≫ χ i)
          = (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι ≫
              pieceIncl G Q hQ i ≫ eU.hom ≫ pP := by
            rw [← Category.assoc, quotientRestrict_ι G Q hQ i Xij, Category.assoc, hχ i]
        _ = Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij ≫ (β ≫ χ j) := by
            rw [← Category.assoc
                (Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict (piece G Q hQ i) Xij)
                β (χ j), hβq,
              Category.assoc inclij (pieceQuot G Q hQ j) (χ j), hχ j,
              ← Category.assoc inclij (pieceIncl G Q hQ j) (eU.hom ≫ pP), hinclfac,
              Category.assoc
                (Stacks.AlgebraicGeometry.GroupoidScheme.quotientPreimage (piece G Q hQ i) Xij).ι
                (pieceIncl G Q hQ i) (eU.hom ≫ pP)]
    have h1eq2 : Xij.ι ≫ χ i = β ≫ χ j := by
      have := piece_isAffine_objects G Q hQ hQa i
      have := piece_isAffine_arrows G Q hQ hQa i
      have := piece_flf_source G Q hQ i
      have := piece_flf_target G Q hQ i
      exact Stacks.AlgebraicGeometry.GroupoidScheme.quotientRestrict_ext
        (piece G Q hQ i) _ _ hquot
    calc N.homOfLE (inf_le_left : Ucover i ⊓ Ucover j ≤ Ucover i) ≫ gW i
        = τ ≫ (Xij.ι ≫ χ i) := by
          show N.homOfLE (inf_le_left : Ucover i ⊓ Ucover j ≤ Ucover i) ≫
              ((ι i).isoOpensRange.inv ≫ χ i) = τ ≫ (Xij.ι ≫ χ i)
          rw [← Category.assoc, ← Category.assoc, ← hαeq, hτfac]
      _ = τ ≫ (β ≫ χ j) := by rw [h1eq2]
      _ = N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ Ucover j) ≫ gW j := by
          show τ ≫ (β ≫ χ j) =
            N.homOfLE (inf_le_right : Ucover i ⊓ Ucover j ≤ Ucover j) ≫
              ((ι j).isoOpensRange.inv ≫ χ j)
          rw [← Category.assoc, ← Category.assoc, hτβ]
  obtain ⟨r, hr, -⟩ :=
    Stacks.AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover Ucover hWcover gW hgcompat
  have hιr : ∀ i, ι i ≫ r = χ i := by
    intro i
    have := hιopen i
    calc ι i ≫ r = (ι i).isoOpensRange.hom ≫ ((Ucover i).ι ≫ r) := by
          show ι i ≫ r =
            (ι i).isoOpensRange.hom ≫ (((ι i).opensRange).ι ≫ r)
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = (ι i).isoOpensRange.hom ≫ gW i := by rw [hr i]
      _ = χ i := by simp [gW]
  have hqr : q ≫ r = eU.hom ≫ pP := by
    let cover : G.objects.left.OpenCover :=
      Scheme.Cover.mkOfCovers I (fun i => (piece G Q hQ i).objects.left)
        (pieceIncl G Q hQ)
        (fun w => (hcov w).imp fun _ hi => ⟨⟨w, hi⟩, rfl⟩)
        (fun _ => inferInstance)
    refine Scheme.Cover.hom_ext cover _ _ fun i => ?_
    change pieceIncl G Q hQ i ≫ (q ≫ r) = pieceIncl G Q hQ i ≫ (eU.hom ≫ pP)
    rw [← Category.assoc, hιrestrict i, Category.assoc, hιr i, hχ i]
  exact ⟨r, hιr, hqr⟩

end HodgeAtoms.Stack
