module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.iso_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Endpoint identity for the projective segment: with `p = p₀.trans ψ`, the rational map of
`p.symm.trans φ` is the rational map of `τ`, from the corresponding identity for `f ≫ τ`. -/
private theorem factorChain_projective_segment_endpoint_rational
    {Xb T A B : Scheme} [IsIntegral Xb] [IsIntegral A] [IsIntegral B]
    (φ : Xb.PartialIso T) (p₀ : Xb.PartialIso A) (ψ : A.PartialIso B)
    (f : A ⟶ B) (τ : B ⟶ T)
    (hψrat : ψ.toRationalMap = f.toRationalMap)
    (h₀ : (p₀.symm.trans φ).toRationalMap = (f ≫ τ).toRationalMap) :
    ((p₀.trans ψ).symm.trans φ).toRationalMap = τ.toRationalMap := by
  haveI : IsDominant f := by
    have hdomψ : ψ.toRationalMap.IsDominant := inferInstance
    have h1 : f.toRationalMap.IsDominant := hψrat ▸ hdomψ
    have h2 := (Scheme.PartialMap.isDominant_toRationalMap_iff f.toPartialMap).mp h1
    rw [Scheme.Hom.toPartialMap_hom] at h2
    exact @IsDominant.of_comp _ _ _ A.topIso.hom f h2
  have hφ : φ.toRationalMap =
      (p₀.trans ψ).toRationalMap.comp τ.toRationalMap := by
    have htrans : (p₀.symm.trans φ).toRationalMap =
        p₀.symm.toRationalMap.comp φ.toRationalMap :=
      partialIso_trans_toRationalMap p₀.symm φ p₀.symm.toRationalMap rfl
    have hcomp : (p₀.trans ψ).toRationalMap =
        p₀.toRationalMap.comp ψ.toRationalMap :=
      partialIso_trans_toRationalMap p₀ ψ p₀.toRationalMap rfl
    have hft : (f ≫ τ).toRationalMap = f.toRationalMap.comp τ.toRationalMap :=
      Scheme.Hom.toRationalMap_comp f τ
    calc φ.toRationalMap
        = (Scheme.RationalMap.id Xb).comp φ.toRationalMap :=
          (Scheme.RationalMap.id_comp _).symm
      _ = (p₀.toRationalMap.comp p₀.symm.toRationalMap).comp φ.toRationalMap := by
          simp only [p₀.toRationalMap_comp_symm]
      _ = p₀.toRationalMap.comp (p₀.symm.toRationalMap.comp φ.toRationalMap) :=
          Scheme.RationalMap.comp_assoc _ _ _
      _ = p₀.toRationalMap.comp (f ≫ τ).toRationalMap := by simp only [← htrans, h₀]
      _ = p₀.toRationalMap.comp (f.toRationalMap.comp τ.toRationalMap) := by simp only [hft]
      _ = p₀.toRationalMap.comp (ψ.toRationalMap.comp τ.toRationalMap) := by
          simp only [hψrat]
      _ = (p₀.toRationalMap.comp ψ.toRationalMap).comp τ.toRationalMap :=
          (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = (p₀.trans ψ).toRationalMap.comp τ.toRationalMap := by simp only [hcomp]
  have htrans2 : ((p₀.trans ψ).symm.trans φ).toRationalMap =
      (p₀.trans ψ).symm.toRationalMap.comp φ.toRationalMap :=
    partialIso_trans_toRationalMap (p₀.trans ψ).symm φ (p₀.trans ψ).symm.toRationalMap rfl
  simp only [htrans2, hφ]
  calc (p₀.trans ψ).symm.toRationalMap.comp
        ((p₀.trans ψ).toRationalMap.comp τ.toRationalMap)
      = ((p₀.trans ψ).symm.toRationalMap.comp (p₀.trans ψ).toRationalMap).comp
          τ.toRationalMap := (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (Scheme.RationalMap.id B).comp τ.toRationalMap := by
        simp only [(p₀.trans ψ).toRationalMap_symm_comp]
    _ = τ.toRationalMap := Scheme.RationalMap.id_comp _

/-- Moving the map from the base along a partial isomorphism `q`: if `p⁻¹φ = h` and `q` followed
by `h'` is `h`, then `(p q)⁻¹φ = h'`, as rational maps. -/
private theorem factorChain_projective_segment_transfer {Xb T Y Y' : Scheme}
    [IsIntegral Xb] [IsIntegral T] [IsIntegral Y] [IsIntegral Y']
    (φ : Xb.PartialIso T) (p : Xb.PartialIso Y) (q : Y.PartialIso Y')
    (h : Y.RationalMap T) (h' : Y'.RationalMap T)
    (hq : q.toRationalMap.comp h' = h)
    (hp : (p.symm.trans φ).toRationalMap = h) :
    ((p.trans q).symm.trans φ).toRationalMap = h' := by
  have hφ : φ.toRationalMap = p.toRationalMap.comp h := by
    have htrans : (p.symm.trans φ).toRationalMap =
        p.symm.toRationalMap.comp φ.toRationalMap :=
      partialIso_trans_toRationalMap p.symm φ p.symm.toRationalMap rfl
    calc φ.toRationalMap = (Scheme.RationalMap.id Xb).comp φ.toRationalMap :=
          (Scheme.RationalMap.id_comp _).symm
      _ = (p.toRationalMap.comp p.symm.toRationalMap).comp φ.toRationalMap := by
          simp only [p.toRationalMap_comp_symm]
      _ = p.toRationalMap.comp (p.symm.toRationalMap.comp φ.toRationalMap) :=
          Scheme.RationalMap.comp_assoc _ _ _
      _ = p.toRationalMap.comp h := by simp only [← htrans, hp]
  have hpq : (p.trans q).toRationalMap = p.toRationalMap.comp q.toRationalMap :=
    partialIso_trans_toRationalMap p q p.toRationalMap rfl
  have htrans2 : ((p.trans q).symm.trans φ).toRationalMap =
      (p.trans q).symm.toRationalMap.comp φ.toRationalMap :=
    partialIso_trans_toRationalMap (p.trans q).symm φ (p.trans q).symm.toRationalMap rfl
  rw [htrans2, hφ, ← hq]
  calc (p.trans q).symm.toRationalMap.comp (p.toRationalMap.comp (q.toRationalMap.comp h'))
      = (p.trans q).symm.toRationalMap.comp
          ((p.toRationalMap.comp q.toRationalMap).comp h') := by
        rw [Scheme.RationalMap.comp_assoc]
    _ = (p.trans q).symm.toRationalMap.comp ((p.trans q).toRationalMap.comp h') := by
        simp only [hpq]
    _ = ((p.trans q).symm.toRationalMap.comp (p.trans q).toRationalMap).comp h' :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (Scheme.RationalMap.id Y').comp h' := by
        simp only [(p.trans q).toRationalMap_symm_comp]
    _ = h' := Scheme.RationalMap.id_comp _

/-- Weak factorization of a projective birational morphism `f : A ⟶ B` of complete nonsingular
varieties that is an isomorphism from `UA = f⁻¹(UB)` onto `UB`, as a factor chain from `A` to `B`
whose stages are all projective over a target `T` receiving `B` by a projective morphism `τ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment"]
theorem factorChain_projective_segment
    {Xb T : Over 𝐒} [IsIntegral Xb.left]
    [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left)
    {A B : Over 𝐒}
    (hAint : IsIntegral A.left) (hApr : IsProper A.hom) (hAsm : Smooth A.hom)
    (hBint : IsIntegral B.left) (hBpr : IsProper B.hom) (hBsm : Smooth B.hom)
    (f : A.left ⟶ B.left) (hfover : f ≫ B.hom = A.hom) (hfproj : IsGrothendieckProjective f)
    (ψ : A.left.PartialIso B.left) (hψ : ψ.IsOver A.hom B.hom)
    (hψrat : ψ.toRationalMap = f.toRationalMap)
    (UA : A.left.Opens) (UB : B.left.Opens) (hpre : f ⁻¹ᵁ UB = UA)
    (hiso : IsIso (f.resLE UB UA hpre.ge))
    (τ : B.left ⟶ T.left) (hτ : IsGrothendieckProjective τ) (hτover : τ ≫ T.hom = B.hom)
    (p₀ : Xb.left.PartialIso A.left)
    (h₀ : (p₀.symm.trans φ).toRationalMap = (f ≫ τ).toRationalMap) :
    ∃ p : Xb.left.PartialIso B.left,
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨A, hAint, hApr, hAsm, UA, p₀⟩ ⟨B, hBint, hBpr, hBsm, UB, p⟩ ∧
      (p.symm.trans φ).toRationalMap = τ.toRationalMap := by
  -- Torified sequence over `B` (cobordism factorization + torification), then: an isomorphism
  -- step `A ⟶ Y₀`, one chain per torified piece, and an isomorphism step `Y_m ⟶ B`.
  haveI := hAint
  haveI := hApr
  haveI := hAsm
  haveI := hBint
  haveI := hBpr
  haveI := hBsm
  obtain ⟨m, Y, hY, g, hgover, hgproj, hgiso, ⟨e₀, he₀⟩, hlast, hpiece⟩ :=
    projectiveSegment_torifiedSequence f hfover hfproj ψ hψ hψrat UA UB hpre hiso
  haveI : IsNoetherian T.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType T.hom
  let P : FactorStage 𝐒 Xb → Prop := fun s =>
    StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap
  let st : ∀ j, Xb.left.PartialIso (Y j).left → FactorStage 𝐒 Xb := fun j p =>
    ⟨Y j, (hY j).1, (hY j).2.1, (hY j).2.2.1, g j ⁻¹ᵁ UB, p⟩
  have hP : ∀ j (p : Xb.left.PartialIso (Y j).left),
      (p.symm.trans φ).toRationalMap = (g j ≫ τ).toRationalMap → P (st j p) := by
    intro j p hp
    have hproj : IsGrothendieckProjective (g j ≫ τ) := by
      haveI := hτ
      haveI := hgproj j
      exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 (g j) τ
    refine StageProjectiveTo.of_morphism (g j ≫ τ) hproj ?_ hp
    show (g j ≫ τ) ≫ T.hom = (Y j).hom
    rw [Category.assoc, hτover, hgover]
  -- The isomorphism step `A ⟶ Y₀`.
  haveI := (hY 0).1
  haveI := (hY 0).2.1
  haveI := (hY 0).2.2.1
  let q₀ : Xb.left.PartialIso (Y 0).left := p₀.trans (Scheme.PartialIso.ofIso e₀.symm)
  have hfg : e₀.symm.hom ≫ (g 0 ≫ τ) = f ≫ τ := by
    rw [Iso.symm_hom, ← he₀]
    simp
  have hq₀ : (q₀.symm.trans φ).toRationalMap = (g 0 ≫ τ).toRationalMap := by
    refine factorChain_projective_segment_transfer φ p₀ (Scheme.PartialIso.ofIso e₀.symm)
      (f ≫ τ).toRationalMap (g 0 ≫ τ).toRationalMap ?_ h₀
    simp only [partialIso_ofIso_toRationalMap]
    rw [← Scheme.Hom.toRationalMap_comp, hfg]
  have he₀over : e₀.symm.hom ≫ (Y 0).hom = A.hom := by
    rw [← hgover 0, ← he₀]
    simp [hfover]
  have he₀mark : e₀.symm.hom ⁻¹ᵁ (g 0 ⁻¹ᵁ UB) = UA := by
    rw [← Scheme.Hom.comp_preimage, ← he₀, Iso.symm_hom, Iso.inv_hom_id_assoc, hpre]
  have hstep₀ := isFactorStep_ofIso (⟨A, hAint, hApr, hAsm, UA, p₀⟩ : FactorStage 𝐒 Xb)
    (Y 0) e₀.symm he₀over (g 0 ⁻¹ᵁ UB) he₀mark
  -- One torified piece at a time.
  have hiter : ∀ k (hk : k < m + 1), ∃ p : Xb.left.PartialIso (Y ⟨k, hk⟩).left,
      (p.symm.trans φ).toRationalMap = (g ⟨k, hk⟩ ≫ τ).toRationalMap ∧
      FactorChain P (st 0 q₀) (st ⟨k, hk⟩ p) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      rw [h0]
      exact ⟨q₀, hq₀, FactorChain.refl (hP 0 q₀ hq₀)⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp, hc⟩ := ih (by omega)
      obtain ⟨p', hp', hc'⟩ := projectiveSegment_torifiedPieceChain φ τ hτ hτover UB
        (hY (⟨k, by omega⟩ : Fin m).castSucc) (hY (⟨k, by omega⟩ : Fin m).succ)
        (g (⟨k, by omega⟩ : Fin m).castSucc) (g (⟨k, by omega⟩ : Fin m).succ)
        (hgover _) (hgover _) (hgproj _) (hgproj _) (hgiso _) (hgiso _)
        (hpiece ⟨k, by omega⟩) p hp
      exact ⟨p', hp', FactorChain.trans hc hc'⟩
  obtain ⟨pm, hpm, hcm⟩ := hiter m (Nat.lt_succ_self m)
  -- The isomorphism step `Y_m ⟶ B`.
  haveI := hlast
  haveI := (hY (Fin.last m)).1
  haveI := (hY ⟨m, Nat.lt_succ_self m⟩).1
  let qB : (Y (Fin.last m)).left.PartialIso B.left :=
    Scheme.PartialIso.ofIso (asIso (g (Fin.last m)))
  have hqB : qB.toRationalMap.comp τ.toRationalMap = (g (Fin.last m) ≫ τ).toRationalMap := by
    simp only [qB, partialIso_ofIso_toRationalMap, asIso_hom]
    rw [← Scheme.Hom.toRationalMap_comp]
  have hend : ((pm.trans qB).symm.trans φ).toRationalMap = τ.toRationalMap :=
    factorChain_projective_segment_transfer φ pm qB _ _ hqB hpm
  refine ⟨pm.trans qB, ?_, hend⟩
  have hstepB : IsFactorStep (st (Fin.last m) pm)
      (⟨B, hBint, hBpr, hBsm, UB, pm.trans qB⟩ : FactorStage 𝐒 Xb) qB :=
    isFactorStep_ofIso (st (Fin.last m) pm) B (asIso (g (Fin.last m))) (hgover _) UB rfl
  have hPB : P ⟨B, hBint, hBpr, hBsm, UB, pm.trans qB⟩ :=
    StageProjectiveTo.of_morphism τ hτ hτover hend
  have hPA : P ⟨A, hAint, hApr, hAsm, UA, p₀⟩ := by
    have hproj : IsGrothendieckProjective (f ≫ τ) := by
      haveI := hτ
      haveI := hfproj
      exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 f τ
    refine StageProjectiveTo.of_morphism (f ≫ τ) hproj ?_ h₀
    show (f ≫ τ) ≫ T.hom = A.hom
    rw [Category.assoc, hτover, hfover]
  exact FactorChain.tail (FactorChain.trans ((FactorChain.refl hPA).tail hstep₀ (hP 0 q₀ hq₀)) hcm)
    hstepB hPB

end HodgeAtoms
