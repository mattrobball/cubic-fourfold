module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_down
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

universe u

/-- The inverse of a composite of partial isomorphisms, as a rational map, is the composite of
the inverses in the opposite order. -/
theorem partialIso_trans_symm_toRationalMap {U V W : Scheme.{u}} [IsIntegral U] [IsIntegral V]
    [IsIntegral W] (x : U.PartialIso V) (y : V.PartialIso W) :
    (x.trans y).symm.toRationalMap = y.symm.toRationalMap.comp x.symm.toRationalMap := by
  have comp_congr_left {A B C : Scheme.{u}} [PreirreducibleSpace A] [Nonempty B]
      {r r' : A.RationalMap B} [r.IsDominant] [r'.IsDominant] (hrr : r = r')
      (k : B.RationalMap C) : r.comp k = r'.comp k := by
    subst r'
    rfl
  have hForward : (x.trans y).toRationalMap = x.toRationalMap.comp y.toRationalMap :=
    partialIso_trans_toRationalMap x y x.toRationalMap rfl
  apply Eq.symm
  apply (x.trans y).eq_symm_toRationalMap_of_comp_eq_id
  rw [comp_congr_left hForward, Scheme.RationalMap.comp_assoc,
    ← Scheme.RationalMap.comp_assoc y.toRationalMap y.symm.toRationalMap,
    comp_congr_left y.toRationalMap_comp_symm, Scheme.RationalMap.id_comp,
    x.toRationalMap_comp_symm]

/-- Two morphisms over `S` from a reduced scheme to a scheme separated over `S` with the same
rational map are equal. -/
theorem hom_eq_of_toRationalMap_eq {X Y S : Scheme.{u}} [IsReduced X] (sX : X ⟶ S)
    (sY : Y ⟶ S) [IsSeparated sY] {f g : X ⟶ Y} (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (h : f.toRationalMap = g.toRationalMap) : f = g := by
  have hequiv : f.toPartialMap.equiv g.toPartialMap :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp h
  haveI := f.isOver_toPartialMap hf
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated sX sY hg).mp hequiv
  rw [Scheme.Hom.toPartialMap_hom] at h2
  exact (cancel_epi X.topIso.hom).mp h2

/-- A chain of smooth blowups `r : Z ⟶ Y` away from the marked open `M` of a stage `Y` (based at
`Xb`, map from the base `P`, and `P⁻¹φ` the rational map of a projective morphism `G : Y ⟶ T`
over `ℂ`) gives a factor chain up to the stage `Z` marked by `r⁻¹ M`, all of whose stages are
projective over `T` via `(map from the base)⁻¹ φ`; the new map from the base `P'` has
`P'⁻¹ P = r` and `P'⁻¹ φ = G ∘ r`. -/
theorem factorChain_blowupChain_up
    {Xb T : Over 𝐒} [IsIntegral Xb.left] [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left)
    {Y Z : Over 𝐒}
    (hY : IsIntegral Y.left ∧ IsProper Y.hom ∧ Smooth Y.hom ∧
      Scheme.IsSeparated Y.left ∧ FiniteType Y.hom)
    (hZ : IsIntegral Z.left ∧ IsProper Z.hom ∧ Smooth Z.hom ∧
      Scheme.IsSeparated Z.left ∧ FiniteType Z.hom)
    (G : Y.left ⟶ T.left) (hG : IsGrothendieckProjective G) (hGover : G ≫ T.hom = Y.hom)
    (M : Y.left.Opens) (r : Z.left ⟶ Y.left) (hr : Z.hom = r ≫ Y.hom)
    (c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      Y.left Z.left Y.hom Z.hom hY.1 hY.2.2.2.1 hY.2.2.2.2 hY.2.2.1
      hZ.1 hZ.2.2.2.1 hZ.2.2.2.2 hZ.2.2.1 r hr M)
    (P : Xb.left.PartialIso Y.left)
    (hP : (P.symm.trans φ).toRationalMap = G.toRationalMap) :
    ∃ P' : Xb.left.PartialIso Z.left,
      (P'.symm.trans P).toRationalMap = r.toRationalMap ∧
      (P'.symm.trans φ).toRationalMap = (r ≫ G).toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Y, hY.1, hY.2.1, hY.2.2.1, M, P⟩
        ⟨Z, hZ.1, hZ.2.1, hZ.2.2.1, r ⁻¹ᵁ M, P'⟩ := by
  haveI := hY.1
  haveI := hY.2.1
  haveI := hY.2.2.1
  haveI := hZ.1
  obtain ⟨p, hchain, hp⟩ := factorChain_blowup_up (X₁ := Y) M Z.hom hZ.1
    hZ.2.2.2.1 hZ.2.2.2.2 hZ.2.2.1 hZ.2.1 hY.2.2.2.1 hY.2.2.2.2 r hr c
  -- The initial map from the base of the upward chain is the identity.
  have hInitialOver :
      (Scheme.PartialIso.ofIso (Iso.refl Y.left)).IsOver (𝟙 Y.left) (𝟙 Y.left) := by
    change (Y.left.topIso ≪≫ Iso.refl _ ≪≫ Y.left.topIso.symm).hom ≫
      (⊤ : Y.left.Opens).ι ≫ 𝟙 Y.left = (⊤ : Y.left.Opens).ι ≫ 𝟙 Y.left
    simp
  have hInitialPartial : (Scheme.PartialIso.ofIso (Iso.refl Y.left)).symm.toPartialMap.IsOver
      (𝟙 Y.left) (𝟙 Y.left) :=
    ⟨hInitialOver.symm⟩
  have hInitialRestrict := Scheme.PartialMap.isOver_iff_eq_restrict.mp hInitialPartial
  rw [Scheme.PartialMap.compHom_id] at hInitialRestrict
  have hInitialId : (Scheme.PartialIso.ofIso (Iso.refl Y.left)).symm.toRationalMap =
      Scheme.RationalMap.id Y.left := by
    change (Scheme.PartialIso.ofIso (Iso.refl Y.left)).symm.toPartialMap.toRationalMap =
      (𝟙 Y.left : Y.left ⟶ Y.left).toPartialMap.toRationalMap
    rw [hInitialRestrict, Scheme.PartialMap.restrict_toRationalMap]
  have hqs : (P.symm.trans P).toRationalMap =
      (Scheme.PartialIso.ofIso (Iso.refl Y.left)).symm.toRationalMap := by
    rw [hInitialId, partialIso_trans_toRationalMap P.symm P _ rfl, P.toRationalMap_symm_comp]
  obtain ⟨qt, hqt, hrebased⟩ : ∃ qt : Xb.left.PartialIso Z.left,
      (qt.symm.trans P).toRationalMap = p.symm.toRationalMap ∧
      FactorChain (fun u : FactorStage 𝐒 Xb =>
          StageProjectiveTo u.obj Y (u.fromBase.symm.trans P).toRationalMap)
        ⟨Y, hY.1, hY.2.1, hY.2.2.1, M, P⟩
        ⟨Z, hZ.1, hZ.2.1, hZ.2.2.1, r ⁻¹ᵁ M, qt⟩ :=
    factorChain_rebase_projective P hchain P hqs
  have hqt' : (qt.symm.trans P).toRationalMap = r.toRationalMap := hqt.trans hp
  have hchainT := factorChain_transport_projective φ P G hG hGover hP hrebased
  haveI : IsDominant r := by
    have h1 : r.toRationalMap.IsDominant := by
      rw [← hp]
      infer_instance
    have h2 := (Scheme.PartialMap.isDominant_toRationalMap_iff r.toPartialMap).mp h1
    rw [Scheme.Hom.toPartialMap_hom] at h2
    exact @IsDominant.of_comp _ _ _ Z.left.topIso.hom r h2
  refine ⟨qt, hqt', ?_, hchainT⟩
  calc (qt.symm.trans φ).toRationalMap
      = (qt.symm.trans P).toRationalMap.comp (P.symm.trans φ).toRationalMap :=
        partialIso_symm_trans_split qt P φ
    _ = r.toRationalMap.comp G.toRationalMap := by simp only [hqt', hP]
    _ = (r ≫ G).toRationalMap := (Scheme.Hom.toRationalMap_comp r G).symm

/-- A chain of smooth blowups `r : Z ⟶ Y` away from the marked open `M` of `Y` gives a factor
chain based at `Xb` from the stage `Z` (marked by `r⁻¹ M`, map from the base `P` with `P⁻¹ φ`
the rational map of `G ∘ r` for a projective morphism `G : Y ⟶ T` over `ℂ`) down to the stage
`Y` marked by `M`, all of whose stages are projective over `T` via `(map from the base)⁻¹ φ`;
the new map from the base `P'` has `P⁻¹ P' = r` and `P'⁻¹ φ = G`. -/
theorem factorChain_blowupChain_down
    {Xb T : Over 𝐒} [IsIntegral Xb.left] [IsIntegral T.left] [IsProper T.hom] [Smooth T.hom]
    (φ : Xb.left.PartialIso T.left)
    {Y Z : Over 𝐒}
    (hY : IsIntegral Y.left ∧ IsProper Y.hom ∧ Smooth Y.hom ∧
      Scheme.IsSeparated Y.left ∧ FiniteType Y.hom)
    (hZ : IsIntegral Z.left ∧ IsProper Z.hom ∧ Smooth Z.hom ∧
      Scheme.IsSeparated Z.left ∧ FiniteType Z.hom)
    (G : Y.left ⟶ T.left) (hG : IsGrothendieckProjective G) (hGover : G ≫ T.hom = Y.hom)
    (M : Y.left.Opens) (r : Z.left ⟶ Y.left) (hr : Z.hom = r ≫ Y.hom)
    (c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      Y.left Z.left Y.hom Z.hom hY.1 hY.2.2.2.1 hY.2.2.2.2 hY.2.2.1
      hZ.1 hZ.2.2.2.1 hZ.2.2.2.2 hZ.2.2.1 r hr M)
    (P : Xb.left.PartialIso Z.left)
    (hP : (P.symm.trans φ).toRationalMap = (r ≫ G).toRationalMap) :
    ∃ P' : Xb.left.PartialIso Y.left,
      (P.symm.trans P').toRationalMap = r.toRationalMap ∧
      (P'.symm.trans φ).toRationalMap = G.toRationalMap ∧
      FactorChain (fun s : FactorStage 𝐒 Xb =>
          StageProjectiveTo s.obj T (s.fromBase.symm.trans φ).toRationalMap)
        ⟨Z, hZ.1, hZ.2.1, hZ.2.2.1, r ⁻¹ᵁ M, P⟩
        ⟨Y, hY.1, hY.2.1, hY.2.2.1, M, P'⟩ := by
  haveI := hY.1
  haveI := hY.2.1
  haveI := hY.2.2.1
  haveI := hZ.1
  -- A partial isomorphism `p : Y ⇢ Z` inverse to `r`, from the upward chain.
  obtain ⟨p, -, hp⟩ := factorChain_blowup_up (X₁ := Y) M Z.hom hZ.1
    hZ.2.2.2.1 hZ.2.2.2.2 hZ.2.2.1 hZ.2.1 hY.2.2.2.1 hY.2.2.2.2 r hr c
  haveI : IsDominant r := by
    have h1 : r.toRationalMap.IsDominant := by
      rw [← hp]
      infer_instance
    have h2 := (Scheme.PartialMap.isDominant_toRationalMap_iff r.toPartialMap).mp h1
    rw [Scheme.Hom.toPartialMap_hom] at h2
    exact @IsDominant.of_comp _ _ _ Z.left.topIso.hom r h2
  -- A partial isomorphism `φ' : Xb ⇢ Y` with `P⁻¹ φ' = r`.
  obtain ⟨φ', h₀⟩ : ∃ φ' : Xb.left.PartialIso Y.left,
      (P.symm.trans φ').toRationalMap = r.toRationalMap := by
    refine ⟨P.trans p.symm, ?_⟩
    rw [← hp]
    calc (P.symm.trans (P.trans p.symm)).toRationalMap
        = P.symm.toRationalMap.comp (P.trans p.symm).toRationalMap :=
          partialIso_trans_toRationalMap _ _ _ rfl
      _ = P.symm.toRationalMap.comp (P.toRationalMap.comp p.symm.toRationalMap) := by
          rw [partialIso_trans_toRationalMap P p.symm _ rfl]
      _ = (P.symm.toRationalMap.comp P.toRationalMap).comp p.symm.toRationalMap :=
          (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = (Scheme.RationalMap.id Z.left).comp p.symm.toRationalMap := by
          simp only [P.toRationalMap_symm_comp]
      _ = p.symm.toRationalMap := Scheme.RationalMap.id_comp _
  obtain ⟨P', hchain, hP'⟩ := factorChain_blowup_down (X₂ := Y) φ' M Z.hom hZ.1
    hZ.2.2.2.1 hZ.2.2.2.2 hZ.2.2.1 hZ.2.1 hY.2.2.2.1 hY.2.2.2.2 r hr c P h₀
  have hPG : (P.symm.trans φ).toRationalMap = r.toRationalMap.comp G.toRationalMap := by
    rw [hP]
    exact Scheme.Hom.toRationalMap_comp r G
  have hinv : (φ'.symm.trans P).toRationalMap.comp r.toRationalMap =
      Scheme.RationalMap.id Y.left := by
    calc (φ'.symm.trans P).toRationalMap.comp r.toRationalMap
        = (φ'.symm.trans P).toRationalMap.comp (P.symm.trans φ').toRationalMap := by
          rw [h₀]
      _ = (φ'.symm.trans φ').toRationalMap := (partialIso_symm_trans_split φ' P φ').symm
      _ = Scheme.RationalMap.id Y.left := by
          rw [partialIso_trans_toRationalMap φ'.symm φ' _ rfl, φ'.toRationalMap_symm_comp]
  have hend : (φ'.symm.trans φ).toRationalMap = G.toRationalMap := by
    calc (φ'.symm.trans φ).toRationalMap
        = (φ'.symm.trans P).toRationalMap.comp (P.symm.trans φ).toRationalMap :=
          partialIso_symm_trans_split φ' P φ
      _ = (φ'.symm.trans P).toRationalMap.comp
            (r.toRationalMap.comp G.toRationalMap) := by rw [hPG]
      _ = ((φ'.symm.trans P).toRationalMap.comp r.toRationalMap).comp
            G.toRationalMap := (Scheme.RationalMap.comp_assoc _ _ _).symm
      _ = (Scheme.RationalMap.id Y.left).comp G.toRationalMap := by simp only [hinv]
      _ = G.toRationalMap := Scheme.RationalMap.id_comp _
  have hchainT := factorChain_transport_projective φ φ' G hG hGover hend hchain
  have hid : (P'.symm.trans φ').toRationalMap = Scheme.RationalMap.id Y.left := by
    rw [partialIso_trans_toRationalMap P'.symm φ' _ rfl, ← hP', P'.toRationalMap_symm_comp]
  have hPP' : (P.symm.trans P').toRationalMap = r.toRationalMap := by
    rw [partialIso_trans_toRationalMap P.symm P' _ rfl, hP',
      ← partialIso_trans_toRationalMap P.symm φ' _ rfl, h₀]
  refine ⟨P', hPP', ?_, hchainT⟩
  calc (P'.symm.trans φ).toRationalMap
      = (P'.symm.trans φ').toRationalMap.comp (φ'.symm.trans φ).toRationalMap :=
        partialIso_symm_trans_split P' φ' φ
    _ = (Scheme.RationalMap.id Y.left).comp (φ'.symm.trans φ).toRationalMap := by
        simp only [hid]
    _ = (φ'.symm.trans φ).toRationalMap := Scheme.RationalMap.id_comp _
    _ = G.toRationalMap := hend

end HodgeAtoms
