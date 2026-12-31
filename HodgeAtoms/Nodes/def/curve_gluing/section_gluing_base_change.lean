module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings.api
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Clutching commutes with arbitrary base change: for `g : T ⟶ S`, the clutching of the pulled-back
families is the pullback of the clutching, compatibly with the structure morphisms and markings. -/
@[blueprint "section_gluing_base_change"]
theorem sectionGluing_baseChange {S T : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (g : T ⟶ S) :
    ∃ e : (sectionGluingFamily (P.pullback g) (Q.pullback g)).total ≅
        pullback (sectionGluingFamily P Q).toBase g,
      e.hom ≫ pullback.snd _ _ = (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase ∧
      ∀ k, (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking k ≫ e.hom =
        pullback.lift (g ≫ (sectionGluingFamily P Q).marking k) (𝟙 T) (by simp) := by
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  have := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
    ((Q.pullback g).marking (Fin.last n))
  let a : P.total ⟶ (sectionGluingFamily P Q).total := pushout.inl _ _
  let b : Q.total ⟶ (sectionGluingFamily P Q).total := pushout.inr _ _
  let a' : (P.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inl _ _
  let b' : (Q.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inr _ _
  let π := (sectionGluingFamily P Q).toBase
  let π' := (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase
  have hac : IsClosedImmersion a := Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  have hbc : IsClosedImmersion b := Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion _ _
  have h : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) a b :=
    IsPushout.of_hasPushout _ _
  have h' : IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n))
      a' b' := IsPushout.of_hasPushout _ _
  have ha : a ≫ π = P.toBase := pushout.inl_desc _ _ _
  have hb : b ≫ π = Q.toBase := pushout.inr_desc _ _ _
  have ha' : a' ≫ π' = pullback.snd P.toBase g := pushout.inl_desc _ _ _
  have hb' : b' ≫ π' = pullback.snd Q.toBase g := pushout.inr_desc _ _ _
  let aT : (P.pullback g).total ⟶ pullback π g :=
    pullback.lift (pullback.fst P.toBase g ≫ a) (pullback.snd P.toBase g)
      ((Category.assoc _ _ _).trans ((congrArg (fun q => pullback.fst P.toBase g ≫ q) ha).trans
        pullback.condition))
  let bT : (Q.pullback g).total ⟶ pullback π g :=
    pullback.lift (pullback.fst Q.toBase g ≫ b) (pullback.snd Q.toBase g)
      ((Category.assoc _ _ _).trans ((congrArg (fun q => pullback.fst Q.toBase g ≫ q) hb).trans
        pullback.condition))
  have hT : IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n))
      aT bT := by
    refine isPushout_sections_baseChange h π g ?_ (xf := pullback.fst P.toBase g)
      (xs := pullback.snd P.toBase g) ?_ (yf := pullback.fst Q.toBase g)
      (ys := pullback.snd Q.toBase g) ?_ (IsPullback.of_hasPullback π g)
      (P.pullback_marking_fst g _) (P.pullback_marking_snd g _)
      (Q.pullback_marking_fst g _) (Q.pullback_marking_snd g _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    · rw [ha]; exact P.marking_comp_toBase _
    · rw [ha]; exact IsPullback.of_hasPullback _ _
    · rw [hb]; exact IsPullback.of_hasPullback _ _
  let e := h'.isoIsPushout _ _ hT
  have ea : a' ≫ e.hom = aT := IsPushout.inl_isoIsPushout_hom _ _ h' hT
  have eb : b' ≫ e.hom = bT := IsPushout.inr_isoIsPushout_hom _ _ h' hT
  refine ⟨e, ?_, ?_⟩
  · refine h'.hom_ext ?_ ?_
    · rw [← Category.assoc, ea]
      exact (pullback.lift_snd _ _ _).trans ha'.symm
    · rw [← Category.assoc, eb]
      exact (pullback.lift_snd _ _ _).trans hb'.symm
  · refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · have h1 : (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking (Fin.castAdd n k) =
          (P.pullback g).marking k.castSucc ≫ a' := sectionGluingMarkings_castAdd _ _ k
      have h2 : (sectionGluingFamily P Q).marking (Fin.castAdd n k) = P.marking k.castSucc ≫ a :=
        sectionGluingMarkings_castAdd _ _ k
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, h1, h2, Category.assoc]
        exact section_comp_glue ea (pullback.lift_fst _ _ _) (P.pullback_marking_fst g _)
      · rw [pullback.lift_snd, h1, Category.assoc]
        exact section_comp_glue_base ea (pullback.lift_snd _ _ _) (P.pullback_marking_snd g _)
    · have h1 : (sectionGluingFamily (P.pullback g) (Q.pullback g)).marking (Fin.natAdd m k) =
          (Q.pullback g).marking k.castSucc ≫ b' := sectionGluingMarkings_natAdd _ _ k
      have h2 : (sectionGluingFamily P Q).marking (Fin.natAdd m k) = Q.marking k.castSucc ≫ b :=
        sectionGluingMarkings_natAdd _ _ k
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, h1, h2, Category.assoc]
        exact section_comp_glue eb (pullback.lift_fst _ _ _) (Q.pullback_marking_fst g _)
      · rw [pullback.lift_snd, h1, Category.assoc]
        exact section_comp_glue_base eb (pullback.lift_snd _ _ _) (Q.pullback_marking_snd g _)

end HodgeAtoms
