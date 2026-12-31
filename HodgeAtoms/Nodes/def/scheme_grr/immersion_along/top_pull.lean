module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationTop

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ProjectiveCompletion
open Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

/-- **The Koszul top cap pullback identity of Stacks 0FEF on a test scheme, in every
degree and for every rank `r`, including `r = 0`**: for `α` in degree `d` on
`X' ×_X E`, the flat pullback along the complement open base change of the proper
pushforward of the signed top Chern cap of the pulled Koszul module of `𝒞` is the
restriction of `α` to the complement open. This is
`Stacks.Chow.bundlePullback_perfectChernClass_pushforward_zeroSection_heq` with the
perfect Chern class id-rule replaced by the signed Koszul chernCap; the two signs
`(-1)^r` cancel, so no factorial factor and no `r ≠ 0` hypothesis remain. -/
theorem topKoszulPull (C : ChowSituation.{u}) {X X' : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (𝒞 : X.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} 𝒞 r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} 𝒞] (sX' : X' ⟶ C.S)
    [LocallyOfFiniteType sX'] (g : X' ⟶ X) [LocallyOfFiniteType g] (hg : g ≫ sX = sX')
    (d : ℤ)
    (α : chowGroup C (pullback.snd g (projectiveCompletionProj 𝒞) ≫
      projectiveCompletionProj 𝒞 ≫ sX) d) :
    haveI := flat_projectiveCompletionProj 𝒞 r
    haveI := locallyOfFiniteType_projectiveCompletionProj 𝒞 r
    haveI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule 𝒞) r
      (pullback.snd g (projectiveCompletionProj 𝒞))
    bundlePullback C sX'
        ((complementOpenBaseChange g 𝒞).ι ≫ pullback.snd g (projectiveCompletionProj 𝒞) ≫
          projectiveCompletionProj 𝒞 ≫ sX)
        ((complementOpenBaseChange g 𝒞).ι ≫ pullback.fst g (projectiveCompletionProj 𝒞))
        (by rw [Category.assoc, pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞]) r
        (relativeDimension_complementOpenBaseChange g 𝒞 r) (d - r)
        (properChowPushforward C
          (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX) sX'
          (pullback.fst g (projectiveCompletionProj 𝒞))
          (pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞) (d - r)
          (properPushforwardDescends C _ _ _ _ _)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r
            (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
            ((Scheme.Modules.pullback (pullback.snd g (projectiveCompletionProj 𝒞))).obj
              (koszulModule 𝒞)) d (Fin.last r) α)) ≍
      chowGroupOpensRestrictOfIsOpenImmersion C
        (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
        (complementOpenBaseChange g 𝒞) d α := by
  have := flat_projectiveCompletionProj 𝒞 r
  have := locallyOfFiniteType_projectiveCompletionProj 𝒞 r
  have hd : d = d - r + r := by ring
  set α' := chowGroupCast C _ hd α
  have hα : α ≍ α' := (chowGroupCast_heq C _ hd α).symm
  have H := flatPullback_pushforward_chernCap_koszulModule_baseChange C sX sX' g hg 𝒞 r
    (d - r) α'
  have key :
      bundlePullback C sX'
          ((complementOpenBaseChange g 𝒞).ι ≫ pullback.snd g (projectiveCompletionProj 𝒞) ≫
            projectiveCompletionProj 𝒞 ≫ sX)
          ((complementOpenBaseChange g 𝒞).ι ≫ pullback.fst g (projectiveCompletionProj 𝒞))
          (by rw [Category.assoc, pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞]) r
          (relativeDimension_complementOpenBaseChange g 𝒞 r) (d - r)
          (properChowPushforward C
            (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX) sX'
            (pullback.fst g (projectiveCompletionProj 𝒞))
            (pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞) (d - r)
            (properPushforwardDescends C _ _ _ _ _)
            (GenuineChern.chernCap C r
              (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
              ((Scheme.Modules.pullback (pullback.snd g (projectiveCompletionProj 𝒞))).obj
                (koszulModule 𝒞)) d (Fin.last r) α)) ≍
        bundlePullback C sX'
          ((complementOpenBaseChange g 𝒞).ι ≫ pullback.snd g (projectiveCompletionProj 𝒞) ≫
            projectiveCompletionProj 𝒞 ≫ sX)
          ((complementOpenBaseChange g 𝒞).ι ≫ pullback.fst g (projectiveCompletionProj 𝒞))
          (by rw [Category.assoc, pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞]) r
          (relativeDimension_complementOpenBaseChange g 𝒞 r) (d - r + r - r)
          (properChowPushforward C
            (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX) sX'
            (pullback.fst g (projectiveCompletionProj 𝒞))
            (pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞) (d - r + r - r)
            (properPushforwardFactorsThroughRationalEquivalence_of_isProper C _ sX' _
              (pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞) _)
            (GenuineChern.chernCap C r
              (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
              ((Scheme.Modules.pullback (pullback.snd g (projectiveCompletionProj 𝒞))).obj
                (koszulModule 𝒞)) (d - r + r) (Fin.last r) α')) := by
    refine heq_map_index (by ring : d - r = d - r + r - r) ?_ fun n x ↦ bundlePullback C sX'
      ((complementOpenBaseChange g 𝒞).ι ≫ pullback.snd g (projectiveCompletionProj 𝒞) ≫
        projectiveCompletionProj 𝒞 ≫ sX)
      ((complementOpenBaseChange g 𝒞).ι ≫ pullback.fst g (projectiveCompletionProj 𝒞))
      (by rw [Category.assoc, pullback_fst_comp_eq_pullback_snd_comp C sX sX' g hg 𝒞]) r
      (relativeDimension_complementOpenBaseChange g 𝒞 r) n x
    refine properChowPushforward_heq_congr C _ _ _ _ (by ring) _ _ _ _ ?_
    exact heq_map_index hd hα fun n x ↦ GenuineChern.chernCap C r
      (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
      ((Scheme.Modules.pullback (pullback.snd g (projectiveCompletionProj 𝒞))).obj
        (koszulModule 𝒞)) n (Fin.last r) x
  have hscalar : ((-1 : ℤ) ^ r) • (((-1 : ℤ) ^ r) •
        chowGroupOpensRestrictOfIsOpenImmersion C
          (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
          (complementOpenBaseChange g 𝒞) (d - r + r) α') =
      chowGroupOpensRestrictOfIsOpenImmersion C
        (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
        (complementOpenBaseChange g 𝒞) (d - r + r) α' := by
    rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨r, rfl⟩, one_zsmul]
  rw [map_zsmul, map_zsmul]
  refine HEq.trans (heq_map_index (by ring) key (fun _ x ↦ ((-1 : ℤ) ^ r) • x)) ?_
  refine HEq.trans (heq_map_index (by ring)
    (chowGroupCast_heq C _ (show ((d - r + r - r) + r) = d - r + r from by ring) _).symm
    (fun _ x ↦ ((-1 : ℤ) ^ r) • x)) ?_
  refine HEq.trans (heq_of_eq (congrArg (fun x : chowGroup C
      ((complementOpenBaseChange g 𝒞).ι ≫ pullback.snd g (projectiveCompletionProj 𝒞) ≫
        projectiveCompletionProj 𝒞 ≫ sX) (d - r + r) ↦ ((-1 : ℤ) ^ r) • x) H)) ?_
  refine HEq.trans (heq_of_eq hscalar) ?_
  exact heq_map_index hd.symm hα.symm fun n x ↦
    chowGroupOpensRestrictOfIsOpenImmersion C
      (pullback.snd g (projectiveCompletionProj 𝒞) ≫ projectiveCompletionProj 𝒞 ≫ sX)
      (complementOpenBaseChange g 𝒞) n x

end HodgeAtoms.SchemeGRR
