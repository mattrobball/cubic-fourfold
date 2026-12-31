module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_node_singular
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.singular_locus_factor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.AffineOpenNeighborhood
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctorSplit

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Base change for clutching, with the canonical piece inclusions: the comparison isomorphism
carries `pushout.inl` to the base-changed inclusion. -/
theorem sectionGluing_baseChange_canon {S T : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (g : T ⟶ S) :
    ∃ e : (sectionGluingFamily (P.pullback g) (Q.pullback g)).total ≅
        pullback (sectionGluingFamily P Q).toBase g,
      e.hom ≫ pullback.snd _ _ = (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase ∧
      (haveI := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
        ((Q.pullback g).marking (Fin.last n))
       pushout.inl ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n)) ≫
        e.hom ≫ pullback.fst _ _ =
        pullback.fst P.toBase g ≫
          (haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
           pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)))) ∧
      (haveI := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
        ((Q.pullback g).marking (Fin.last n))
       pushout.inl ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n)) ≫
        e.hom ≫ pullback.snd _ _ = pullback.snd P.toBase g) := by
  haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  haveI := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
    ((Q.pullback g).marking (Fin.last n))
  let a : P.total ⟶ (sectionGluingFamily P Q).total := pushout.inl _ _
  let b : Q.total ⟶ (sectionGluingFamily P Q).total := pushout.inr _ _
  let a' : (P.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inl _ _
  let b' : (Q.pullback g).total ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    pushout.inr _ _
  let π := (sectionGluingFamily P Q).toBase
  let π' := (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase
  have h : IsPushout (P.marking (Fin.last m)) (Q.marking (Fin.last n)) a b :=
    IsPushout.of_hasPushout _ _
  have h' : IsPushout ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n))
      a' b' := IsPushout.of_hasPushout _ _
  haveI : IsClosedImmersion a := Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  haveI : IsClosedImmersion b := Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion _ _
  haveI : IsClosedImmersion a' := Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  haveI : IsClosedImmersion b' := Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion _ _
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
  refine ⟨e, ?_, ?_, ?_⟩
  · refine h'.hom_ext ?_ ?_
    · show a' ≫ e.hom ≫ pullback.snd _ _ = a' ≫ π'
      rw [← Category.assoc, ea]
      exact (pullback.lift_snd _ _ _).trans ha'.symm
    · show b' ≫ e.hom ≫ pullback.snd _ _ = b' ≫ π'
      rw [← Category.assoc, eb]
      exact (pullback.lift_snd _ _ _).trans hb'.symm
  · show a' ≫ e.hom ≫ pullback.fst _ _ = pullback.fst P.toBase g ≫ a
    rw [← Category.assoc, ea]; exact pullback.lift_fst _ _ _
  · show a' ≫ e.hom ≫ pullback.snd _ _ = pullback.snd P.toBase g
    rw [← Category.assoc, ea]; exact pullback.lift_snd _ _ _

/-- The node point of a clutching of two pointed prestable families is not a smooth point of the
glued family: smooth-locus membership is local on the base, and over an affine base it is
`sectionGluing_node_singular`. -/
theorem sectionGluing_node_notMem_smoothLocus {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) (s : S) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) (P.marking (Fin.last m) s) ∉
      (sectionGluingFamily P Q).toBase.smoothLocus := by
  haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  intro hx
  obtain ⟨U, hsU, -⟩ := Stacks.AlgebraicGeometry.exists_affineOpen_mem_le s ⊤ trivial
  let hU : IsAffineOpen U.val := U.property
  let g : Spec Γ(S, U.val) ⟶ S := hU.isoSpec.inv ≫ U.val.ι
  let ptU : U.val.toScheme := ⟨s, hsU⟩
  let pt0 : Spec Γ(S, U.val) := hU.isoSpec.hom ptU
  have hgpt : g pt0 = s := by
    have h1 : hU.isoSpec.inv pt0 = ptU := by
      show hU.isoSpec.inv (hU.isoSpec.hom ptU) = ptU
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    show U.val.ι (hU.isoSpec.inv pt0) = s
    rw [h1, Scheme.Opens.ι_apply]
  haveI := hasPushout_of_isClosedImmersion ((P.pullback g).marking (Fin.last m))
    ((Q.pullback g).marking (Fin.last n))
  obtain ⟨e, hebase, hafst0, hasnd0⟩ := sectionGluing_baseChange_canon P Q g
  have hafst : pushout.inl ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n)) ≫
        e.hom ≫ pullback.fst (sectionGluingFamily P Q).toBase g =
      pullback.fst P.toBase g ≫ pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) :=
    hafst0
  have hasnd : pushout.inl ((P.pullback g).marking (Fin.last m)) ((Q.pullback g).marking (Fin.last n)) ≫
        e.hom ≫ pullback.snd (sectionGluingFamily P Q).toBase g = pullback.snd P.toBase g :=
    hasnd0
  let π := (sectionGluingFamily P Q).toBase
  let π' := (sectionGluingFamily (P.pullback g) (Q.pullback g)).toBase
  let σ : S ⟶ (sectionGluingFamily P Q).total :=
    P.marking (Fin.last m) ≫ pushout.inl _ _
  let σ' : Spec Γ(S, U.val) ⟶ (sectionGluingFamily (P.pullback g) (Q.pullback g)).total :=
    (P.pullback g).marking (Fin.last m) ≫ pushout.inl _ _
  have hσ : σ ≫ π = 𝟙 S :=
    (Category.assoc _ _ _).trans ((congrArg (P.marking (Fin.last m) ≫ ·)
      (show pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) ≫ π =
        P.toBase from pushout.inl_desc _ _ _)).trans (P.marking_comp_toBase _))
  have hσe : σ' ≫ e.hom = pullback.lift (g ≫ σ) (𝟙 _) (by
      show (g ≫ σ) ≫ π = 𝟙 _ ≫ g
      rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      show ((P.pullback g).marking (Fin.last m) ≫ pushout.inl _ _) ≫ e.hom ≫
          pullback.fst (sectionGluingFamily P Q).toBase g = g ≫ (P.marking (Fin.last m) ≫ pushout.inl _ _)
      simp only [Category.assoc, hafst]
      exact (Category.assoc _ _ _).symm.trans ((congrArg
        (· ≫ pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)))
        (P.pullback_marking_fst g (Fin.last m))).trans (Category.assoc _ _ _))
    · rw [pullback.lift_snd]
      show ((P.pullback g).marking (Fin.last m) ≫ pushout.inl _ _) ≫ e.hom ≫
          pullback.snd (sectionGluingFamily P Q).toBase g = 𝟙 _
      simp only [Category.assoc, hasnd, PointedPrestableFamily.pullback_marking_snd]
  haveI hpres : PrestableFamily π' := sectionGluing_prestable (P.pullback g) (Q.pullback g)
  haveI hsyn : SyntomicOfRelativeDimension 1
      ((sectionGluingFamily (P.pullback g) (Q.pullback g)).total ↘ Spec Γ(S, U.val)) :=
    PrestableFamily.syntomic π'
  haveI hflat : Flat π' := inferInstance
  haveI hlfp : LocallyOfFinitePresentation π' := inferInstance
  haveI hpure : PureRelativeDimension 1 π' := inferInstance
  letI : (sectionGluingFamily (P.pullback g) (Q.pullback g)).total.Over (Spec Γ(S, U.val)) :=
    ⟨π'⟩
  obtain ⟨y, hy⟩ := sectionGluing_node_singular (P.pullback g) (Q.pullback g)
  have hnot : σ' pt0 ∉ π'.smoothLocus :=
    notMem_smoothLocus_of_factor_singularLocus _ σ' y hy pt0
  apply hnot
  have hπ : LocallyOfFinitePresentation π := inferInstance
  have hfst : pullback.fst π g (e.hom (σ' pt0)) =
      pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)) (P.marking (Fin.last m) s) := by
    have h1 : (σ' ≫ e.hom) ≫ pullback.fst π g = g ≫ σ := by
      rw [hσe, pullback.lift_fst]
    have h2 : ((σ' ≫ e.hom) ≫ pullback.fst π g) pt0 = (g ≫ σ) pt0 := by rw [h1]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hgpt] at h2
    exact h2
  have hmem : e.hom (σ' pt0) ∈ (pullback.snd π g).smoothLocus := by
    refine AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd π g ?_
    show pullback.fst π g (e.hom (σ' pt0)) ∈ π.smoothLocus
    rw [hfst]
    exact hx
  have hpre := Scheme.Hom.preimage_smoothLocus_eq e.hom (pullback.snd π g)
  have hpre2 : (e.hom ≫ pullback.snd π g).smoothLocus = π'.smoothLocus :=
    Hironaka.Resolution.smoothLocus_congr hebase
  rw [← hpre2, ← hpre]
  exact hmem

end HodgeAtoms
