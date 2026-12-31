module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition of morphisms representable with a composition-closed property of scheme
morphisms: the composite of two maps representable by algebraic spaces whose projections
satisfy `P` again does. -/
theorem isRepresentableWith_holdsViaSome_comp {P : MorphismProperty Scheme.{u}}
    (hPcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G) (g : G.StrongTrans H)
    (hf : IsRepresentableWith (HoldsViaSome P) f)
    (hg : IsRepresentableWith (HoldsViaSome P) g) :
    IsRepresentableWith (HoldsViaSome P) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R, πg, hpg⟩ := hg.2.2 T t
  obtain ⟨Q, φ, hQtoBase, hφpb⟩ := spaceRep_vcomp_of_representable f g t hf R
  obtain ⟨W, k, q, hpbk, πW, hpW⟩ := hφpb πg.U πg.a
  have hatlas : ∀ {P' : MorphismProperty Scheme.{u}},
      (∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), P' f → P' g → P' (f ≫ g)) →
      (∀ {X Y Z : Scheme.{u}} (i : X ⟶ Y) (g : Y ⟶ Z), IsIso i → P' g → P' (i ≫ g)) →
      MorphismProperty.presheaf P' πg.a → MorphismProperty.presheaf P' πW.a →
      MorphismProperty.presheaf P' (πW.a ≫ k) := by
    intro P' hPc hPiso h1 h2
    have hsw : ∀ {S : Scheme.{u}} (s : yoneda.obj S ⟶ Q.space)
        {S1 : Scheme.{u}} (lhs1 : yoneda.obj S1 ⟶ yoneda.obj πg.U) (p1 : S1 ⟶ S),
        IsPullback lhs1 (yoneda.map p1) πg.a (s ≫ φ) → ∃ sW : yoneda.obj S1 ⟶ W,
          sW ≫ q = lhs1 ∧ IsPullback sW (yoneda.map p1) k s := by
      intro S s S1 lhs1 p1 hpb1
      have hcompat : lhs1 ≫ πg.a = (yoneda.map p1 ≫ s) ≫ φ := by
        rw [Category.assoc]; exact hpb1.w
      let sW : yoneda.obj S1 ⟶ W :=
        IsPullback.lift hpbk.flip lhs1 (yoneda.map p1 ≫ s) hcompat
      have hsWfst : sW ≫ k = yoneda.map p1 ≫ s := IsPullback.lift_snd hpbk.flip _ _ _
      have hsWsnd : sW ≫ q = lhs1 := IsPullback.lift_fst hpbk.flip _ _ _
      exact ⟨sW, hsWsnd, IsPullback.of_right' hpb1 hpbk.flip⟩
    have hpaste : ∀ {S : Scheme.{u}} (s : yoneda.obj S ⟶ Q.space)
        {S1 : Scheme.{u}} (lhs1 : yoneda.obj S1 ⟶ yoneda.obj πg.U) (p1 : S1 ⟶ S)
        (hpb1 : IsPullback lhs1 (yoneda.map p1) πg.a (s ≫ φ))
        {S2 : Scheme.{u}} (lhs2 : yoneda.obj S2 ⟶ yoneda.obj πW.U) (p2 : S2 ⟶ S1)
        (sW : yoneda.obj S1 ⟶ W) (hsW1 : sW ≫ q = lhs1)
        (hpb2 : IsPullback lhs2 (yoneda.map p2) πW.a sW)
        (hsW : IsPullback sW (yoneda.map p1) k s),
        IsPullback lhs2 (yoneda.map (p2 ≫ p1)) (πW.a ≫ k) s := by
      intro S s S1 lhs1 p1 hpb1 S2 lhs2 p2 sW hsW1 hpb2 hsW
      have h := hpb2.paste_vert hsW
      rwa [← yoneda.map_comp] at h
    refine ⟨fun {S} s => ?_, fun {S T} s fstT pT hT => ?_⟩
    · obtain ⟨S1, p1, lhs1, hpb1⟩ := h1.1 (s ≫ φ)
      obtain ⟨sW, hsW1, hsW⟩ := hsw s lhs1 p1 hpb1
      obtain ⟨S2, p2, lhs2, hpb2⟩ := h2.1 sW
      exact ⟨S2, p2 ≫ p1, lhs2, hpaste s lhs1 p1 hpb1 lhs2 p2 sW hsW1 hpb2 hsW⟩
    · obtain ⟨S1, p1, lhs1, hpb1⟩ := h1.1 (s ≫ φ)
      have hp1 : P' p1 := h1.2 (s ≫ φ) lhs1 p1 hpb1
      obtain ⟨sW, hsW1, hsW⟩ := hsw s lhs1 p1 hpb1
      obtain ⟨S2, p2, lhs2, hpb2⟩ := h2.1 sW
      have hp2 : P' p2 := h2.2 sW lhs2 p2 hpb2
      have hpb' := hpaste s lhs1 p1 hpb1 lhs2 p2 sW hsW1 hpb2 hsW
      let m : yoneda.obj T ⟶ yoneda.obj S2 :=
        hpb'.lift fstT (yoneda.map pT) hT.w
      let m' : yoneda.obj S2 ⟶ yoneda.obj T :=
        hT.lift lhs2 (yoneda.map (p2 ≫ p1)) hpb'.w
      have hmfst : m ≫ lhs2 = fstT := IsPullback.lift_fst hpb' _ _ _
      have hmsnd : m ≫ yoneda.map (p2 ≫ p1) = yoneda.map pT := IsPullback.lift_snd hpb' _ _ _
      have hm'fst : m' ≫ fstT = lhs2 := IsPullback.lift_fst hT _ _ _
      have hm'snd : m' ≫ yoneda.map pT = yoneda.map (p2 ≫ p1) := IsPullback.lift_snd hT _ _ _
      have hmiso : IsIso m := by
        have h1m : m ≫ m' = 𝟙 _ := by
          apply IsPullback.hom_ext hT
          · simp only [Category.assoc, hm'fst, hmfst, Category.id_comp]
          · simp only [Category.assoc, hm'snd, hmsnd, Category.id_comp]
        have h2m : m' ≫ m = 𝟙 _ := by
          apply IsPullback.hom_ext hpb'
          · simp only [Category.assoc, hmfst, hm'fst, Category.id_comp]
          · simp only [Category.assoc, hmsnd, hm'snd, Category.id_comp]
        exact ⟨⟨m', h1m, h2m⟩⟩
      have hmp : m ≫ yoneda.map (p2 ≫ p1) = yoneda.map pT :=
        hmsnd
      obtain ⟨mS, hmS⟩ : ∃ mS : T ⟶ S2, yoneda.map mS = m :=
        ⟨yoneda.preimage m, yoneda.map_preimage m⟩
      have hpm : IsIso mS := by
        haveI : IsIso (yoneda.map mS) := by rw [hmS]; exact hmiso
        exact isIso_of_reflects_iso mS (F := yoneda)
      have hpT : pT = mS ≫ (p2 ≫ p1) := by
        apply yoneda.map_injective
        rw [yoneda.map_comp, hmS]
        exact hmp.symm
      rw [hpT]
      exact hPiso mS (p2 ≫ p1) hpm (hPc p2 p1 hp2 hp1)
  refine ⟨Q, ⟨πW.U, πW.a ≫ k, ⟨hatlas (fun _ _ hf hg => by haveI := hf; haveI := hg; infer_instance) (fun _ _ _ hf => by haveI := hf; infer_instance) πg.isEtaleAtlas.etale πW.isEtaleAtlas.etale,
    hatlas (fun _ _ hf hg => by haveI := hf; haveI := hg; infer_instance) (fun _ _ _ hf => by haveI := hf; infer_instance) πg.isEtaleAtlas.surjective πW.isEtaleAtlas.surjective⟩⟩, ?_⟩
  have hpre : (πW.a ≫ k) ≫ Q.toBase =
      yoneda.map (yoneda.preimage (πW.a ≫ q) ≫ yoneda.preimage (πg.a ≫ R.toBase)) := by
    calc (πW.a ≫ k) ≫ Q.toBase = πW.a ≫ (k ≫ φ) ≫ R.toBase := by
          rw [hQtoBase]; simp only [Category.assoc]
      _ = πW.a ≫ (q ≫ πg.a) ≫ R.toBase := by rw [hpbk.w]
      _ = (πW.a ≫ q) ≫ (πg.a ≫ R.toBase) := by simp only [Category.assoc]
      _ = yoneda.map (yoneda.preimage (πW.a ≫ q) ≫ yoneda.preimage (πg.a ≫ R.toBase)) := by
          rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
  rw [hpre, yoneda.preimage_map]
  exact hPcomp _ _ hpW hpg

/-- The composite of two maps representable by algebraic spaces with étale projections has
étale projections. -/
theorem IsRepresentableWith.etale_comp {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    (g : G.StrongTrans H) (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g) :
    IsRepresentableWith (HoldsViaSome @Etale) (f.vcomp g) :=
  isRepresentableWith_holdsViaSome_comp (fun _ _ hf hg => by
    haveI := hf
    haveI := hg
    infer_instance) f g hf hg

/-- The composite of two maps representable by algebraic spaces with surjective projections
has surjective projections. -/
theorem IsRepresentableWith.surjective_comp {F G H : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    (g : G.StrongTrans H) (hf : IsRepresentableWith (HoldsViaSome @Surjective) f)
    (hg : IsRepresentableWith (HoldsViaSome @Surjective) g) :
    IsRepresentableWith (HoldsViaSome @Surjective) (f.vcomp g) :=
  isRepresentableWith_holdsViaSome_comp (fun _ _ hf hg => by
    haveI := hf
    haveI := hg
    infer_instance) f g hf hg

end HodgeAtoms.Stack
