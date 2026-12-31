module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

universe u

/-- Splitting `q⁻¹ φ` through a partial isomorphism `p` from the same source: as rational maps,
`q⁻¹ φ` is `q⁻¹ p` followed by `p⁻¹ φ`. -/
theorem partialIso_symm_trans_split {X Y Z T : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] (q : X.PartialIso Y) (p : X.PartialIso Z) (φ : X.PartialIso T) :
    (q.symm.trans φ).toRationalMap =
      (q.symm.trans p).toRationalMap.comp (p.symm.trans φ).toRationalMap := by
  have h1 : (q.symm.trans φ).toRationalMap = q.symm.toRationalMap.comp φ.toRationalMap :=
    partialIso_trans_toRationalMap q.symm φ _ rfl
  have h2 : (q.symm.trans p).toRationalMap = q.symm.toRationalMap.comp p.toRationalMap :=
    partialIso_trans_toRationalMap q.symm p _ rfl
  have h3 : (p.symm.trans φ).toRationalMap = p.symm.toRationalMap.comp φ.toRationalMap :=
    partialIso_trans_toRationalMap p.symm φ _ rfl
  calc (q.symm.trans φ).toRationalMap = q.symm.toRationalMap.comp φ.toRationalMap := h1
    _ = q.symm.toRationalMap.comp
          ((p.toRationalMap.comp p.symm.toRationalMap).comp φ.toRationalMap) := by
        simp only [p.toRationalMap_comp_symm, Scheme.RationalMap.id_comp]
    _ = q.symm.toRationalMap.comp
          (p.toRationalMap.comp (p.symm.toRationalMap.comp φ.toRationalMap)) := by
        rw [Scheme.RationalMap.comp_assoc]
    _ = (q.symm.toRationalMap.comp p.toRationalMap).comp
          (p.symm.toRationalMap.comp φ.toRationalMap) :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (q.symm.trans p).toRationalMap.comp (p.symm.trans φ).toRationalMap := by
        simp only [h2, h3]

/-- Transport a factor chain whose stages are projective over `B` (via `p`) to one whose stages
are projective over `T` (via `φ`), by postcomposing each stage morphism with the projective
morphism `τ : B ⟶ T`. -/
theorem factorChain_transport_projective
    {Xb T B : Over 𝐒} [IsIntegral Xb.left] [IsIntegral B.left] [IsIntegral T.left]
    [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left) (p : Xb.left.PartialIso B.left)
    (τ : B.left ⟶ T.left) (hτ : IsGrothendieckProjective τ) (hτover : τ ≫ T.hom = B.hom)
    (hend : (p.symm.trans φ).toRationalMap = τ.toRationalMap)
    {a b : FactorStage 𝐒 Xb}
    (h : FactorChain (fun s : FactorStage 𝐒 Xb =>
        StageProjectiveTo s.obj B (s.fromBase.symm.trans p).toRationalMap) a b) :
    FactorChain (fun s : FactorStage 𝐒 Xb =>
        StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap) a b := by
  have pointwise (s : FactorStage 𝐒 Xb)
      (hs : StageProjectiveTo s.obj B (s.fromBase.symm.trans p).toRationalMap) :
      StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap := by
    obtain ⟨g, hgproj, hgover, hgrat⟩ := hs.exists_morphism
    haveI := s.integral
    haveI : IsDominant g := by
      have h1 : g.toRationalMap.IsDominant := by
        rw [← hgrat]
        infer_instance
      have h2 := (Scheme.PartialMap.isDominant_toRationalMap_iff g.toPartialMap).mp h1
      rw [Scheme.Hom.toPartialMap_hom] at h2
      exact @IsDominant.of_comp _ _ _ s.obj.left.topIso.hom g h2
    have hcompτ : (g ≫ τ).toRationalMap = g.toRationalMap.comp τ.toRationalMap :=
      Scheme.Hom.toRationalMap_comp g τ
    have hrat : (s.fromBase.symm.trans φ).toRationalMap = (g ≫ τ).toRationalMap := by
      calc (s.fromBase.symm.trans φ).toRationalMap
          = (s.fromBase.symm.trans p).toRationalMap.comp (p.symm.trans φ).toRationalMap :=
            partialIso_symm_trans_split s.fromBase p φ
        _ = (s.fromBase.symm.trans p).toRationalMap.comp τ.toRationalMap := by rw [hend]
        _ = g.toRationalMap.comp τ.toRationalMap := by simp only [hgrat]
        _ = (g ≫ τ).toRationalMap := hcompτ.symm
    have hproj : IsGrothendieckProjective (g ≫ τ) := by
      haveI := hτ
      haveI := hgproj
      haveI : IsNoetherian T.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType T.hom
      exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 g τ
    refine StageProjectiveTo.of_morphism (g ≫ τ) hproj ?_ hrat
    calc (g ≫ τ) ≫ T.hom = g ≫ (τ ≫ T.hom) := CategoryTheory.Category.assoc _ _ _
      _ = g ≫ B.hom := by rw [hτover]
      _ = s.obj.hom := hgover
  exact h.inductionOn (motive := fun t : FactorStage 𝐒 Xb =>
      FactorChain (fun s : FactorStage 𝐒 Xb =>
        StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap) a t)
    (fun ha => FactorChain.refl (pointwise a ha))
    (fun ha hb f hf ih => ih.tail hf (pointwise _ hb))

/-- Rebase a factor chain based at `X`, all of whose stages are projective over `X` via their
own maps from the base, to a factor chain based at `Xb` along a partial isomorphism
`pX : Xb ⇢ X`: same stages, with new maps from the base `q` such that `q⁻¹ pX` is the old
`(map from the base)⁻¹`, and all stages projective over `X` via `q⁻¹ pX`. -/
theorem factorChain_rebase_projective {X Xb : Over 𝐒} [IsIntegral X.left] [IsIntegral Xb.left]
    (pX : Xb.left.PartialIso X.left) {s t : FactorStage 𝐒 X}
    (h : FactorChain (fun u : FactorStage 𝐒 X =>
        StageProjectiveTo u.obj X u.fromBase.symm.toRationalMap) s t)
    (qs : Xb.left.PartialIso s.obj.left)
    (hqs : (qs.symm.trans pX).toRationalMap = s.fromBase.symm.toRationalMap) :
    ∃ qt : Xb.left.PartialIso t.obj.left,
      (qt.symm.trans pX).toRationalMap = t.fromBase.symm.toRationalMap ∧
      FactorChain (fun u : FactorStage 𝐒 Xb =>
          StageProjectiveTo u.obj X (u.fromBase.symm.trans pX).toRationalMap)
        ⟨s.obj, s.integral, s.proper, s.smooth, s.marked, qs⟩
        ⟨t.obj, t.integral, t.proper, t.smooth, t.marked, qt⟩ := by
  have comp_congr_left {U V W : Scheme.{0}} [PreirreducibleSpace U] [Nonempty V]
      {r r' : U.RationalMap V} [r.IsDominant] [r'.IsDominant] (hrr : r = r')
      (k : V.RationalMap W) : r.comp k = r'.comp k := by
    subst r'
    rfl
  have symm_trans_rational {U V W : Scheme.{0}} [IsIntegral U] [IsIntegral V] [IsIntegral W]
      (x : U.PartialIso V) (y : V.PartialIso W) :
      (x.trans y).symm.toRationalMap =
        y.symm.toRationalMap.comp x.symm.toRationalMap := by
    have hForward : (x.trans y).toRationalMap = x.toRationalMap.comp y.toRationalMap :=
      partialIso_trans_toRationalMap x y x.toRationalMap rfl
    apply Eq.symm
    apply (x.trans y).eq_symm_toRationalMap_of_comp_eq_id
    rw [comp_congr_left hForward, Scheme.RationalMap.comp_assoc,
      ← Scheme.RationalMap.comp_assoc y.toRationalMap y.symm.toRationalMap,
      comp_congr_left y.toRationalMap_comp_symm, Scheme.RationalMap.id_comp,
      x.toRationalMap_comp_symm]
  refine h.inductionOn (motive := fun u : FactorStage 𝐒 X =>
      ∃ qu : Xb.left.PartialIso u.obj.left,
        (qu.symm.trans pX).toRationalMap = u.fromBase.symm.toRationalMap ∧
        FactorChain (fun u : FactorStage 𝐒 Xb =>
            StageProjectiveTo u.obj X (u.fromBase.symm.trans pX).toRationalMap)
          ⟨s.obj, s.integral, s.proper, s.smooth, s.marked, qs⟩
          ⟨u.obj, u.integral, u.proper, u.smooth, u.marked, qu⟩) ?_ ?_
  · intro hs
    refine ⟨qs, hqs, FactorChain.refl ?_⟩
    change StageProjectiveTo s.obj X (qs.symm.trans pX).toRationalMap
    rw [hqs]
    exact hs
  · intro a b _ hb f hf ih
    obtain ⟨qa, hqa, hca⟩ := ih
    have := a.integral
    have := b.integral
    obtain ⟨h1, h2, h3, h4, hpre, h6⟩ := (IsFactorStep.iff_conditions a b f).mp hf
    have hstep : IsFactorStep
        (⟨a.obj, a.integral, a.proper, a.smooth, a.marked, qa⟩ : FactorStage 𝐒 Xb)
        ⟨b.obj, b.integral, b.proper, b.smooth, b.marked, qa.trans f⟩ f :=
      (IsFactorStep.iff_conditions _ _ _).mpr ⟨h1, h2, h3, h4, rfl, h6⟩
    have hqb : ((qa.trans f).symm.trans pX).toRationalMap = b.fromBase.symm.toRationalMap := by
      rw [hpre]
      calc ((qa.trans f).symm.trans pX).toRationalMap
          = (qa.trans f).symm.toRationalMap.comp pX.toRationalMap :=
            partialIso_trans_toRationalMap _ pX _ rfl
        _ = (f.symm.toRationalMap.comp qa.symm.toRationalMap).comp pX.toRationalMap :=
            comp_congr_left (symm_trans_rational qa f) _
        _ = f.symm.toRationalMap.comp (qa.symm.toRationalMap.comp pX.toRationalMap) :=
            Scheme.RationalMap.comp_assoc _ _ _
        _ = f.symm.toRationalMap.comp (qa.symm.trans pX).toRationalMap := by
            rw [partialIso_trans_toRationalMap qa.symm pX _ rfl]
        _ = f.symm.toRationalMap.comp a.fromBase.symm.toRationalMap := by rw [hqa]
        _ = (a.fromBase.trans f).symm.toRationalMap := (symm_trans_rational a.fromBase f).symm
    refine ⟨qa.trans f, hqb, hca.tail hstep ?_⟩
    change StageProjectiveTo b.obj X ((qa.trans f).symm.trans pX).toRationalMap
    rw [hqb]
    exact hb

end HodgeAtoms
