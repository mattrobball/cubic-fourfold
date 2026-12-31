module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.quotient_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.from_quotients

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Cobordism factorization followed by torification, read over `B`: a projective birational
morphism `f : A ⟶ B` of complete nonsingular varieties, an isomorphism over `UB`, gives complete
nonsingular `Y₀ ≅ A, Y₁, …, Y_m` with projective morphisms `g_j : Y_j ⟶ B` that are isomorphisms
over `UB` (`g₀` is `f` up to the isomorphism, `g_m` is an isomorphism), and for each piece `i`
smooth blowup chains `Z₁ ⟶ Y_i`, `Z₂ ⟶ Y_{i+1}` away from the preimages of `UB` and a toroidal
birational map `Z₁ ⇢ Z₂` over `B` whose toroidal opens contain the preimages of `UB`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence"]
theorem projectiveSegment_torifiedSequence
    {A B : Over 𝐒}
    [IsIntegral A.left] [IsProper A.hom] [Smooth A.hom]
    [IsIntegral B.left] [IsProper B.hom] [Smooth B.hom]
    (f : A.left ⟶ B.left) (hfover : f ≫ B.hom = A.hom) (hfproj : IsGrothendieckProjective f)
    (ψ : A.left.PartialIso B.left) (hψ : ψ.IsOver A.hom B.hom)
    (hψrat : ψ.toRationalMap = f.toRationalMap)
    (UA : A.left.Opens) (UB : B.left.Opens) (hpre : f ⁻¹ᵁ UB = UA)
    (hiso : IsIso (f.resLE UB UA hpre.ge)) :
    ∃ (m : ℕ) (Y : Fin (m + 1) → Over 𝐒)
      (hY : ∀ j, IsIntegral (Y j).left ∧ IsProper (Y j).hom ∧ Smooth (Y j).hom ∧
        Scheme.IsSeparated (Y j).left ∧ FiniteType (Y j).hom)
      (g : ∀ j, (Y j).left ⟶ B.left),
      (∀ j, g j ≫ B.hom = (Y j).hom) ∧
      (∀ j, IsGrothendieckProjective (g j)) ∧
      (∀ j, IsIso (g j ∣_ UB)) ∧
      (∃ e₀ : (Y 0).left ≅ A.left, e₀.hom ≫ f = g 0) ∧
      IsIso (g (Fin.last m)) ∧
      ∀ i : Fin m,
        ∃ (Z₁ Z₂ : Over 𝐒)
          (hZ₁ : IsIntegral Z₁.left ∧ IsProper Z₁.hom ∧ Smooth Z₁.hom ∧
        Scheme.IsSeparated Z₁.left ∧ FiniteType Z₁.hom)
          (hZ₂ : IsIntegral Z₂.left ∧ IsProper Z₂.hom ∧ Smooth Z₂.hom ∧
        Scheme.IsSeparated Z₂.left ∧ FiniteType Z₂.hom)
          (r₁ : Z₁.left ⟶ (Y i.castSucc).left) (r₂ : Z₂.left ⟶ (Y i.succ).left)
          (hr₁ : Z₁.hom = r₁ ≫ (Y i.castSucc).hom) (hr₂ : Z₂.hom = r₂ ≫ (Y i.succ).hom),
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y i.castSucc).left Z₁.left (Y i.castSucc).hom Z₁.hom (hY i.castSucc).1 (hY i.castSucc).2.2.2.1 (hY i.castSucc).2.2.2.2 (hY i.castSucc).2.2.1
            hZ₁.1 hZ₁.2.2.2.1 hZ₁.2.2.2.2 hZ₁.2.2.1 r₁ hr₁ (g i.castSucc ⁻¹ᵁ UB)) ∧
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y i.succ).left Z₂.left (Y i.succ).hom Z₂.hom (hY i.succ).1 (hY i.succ).2.2.2.1 (hY i.succ).2.2.2.2 (hY i.succ).2.2.1
            hZ₂.1 hZ₂.2.2.2.1 hZ₂.2.2.2.2 hZ₂.2.2.1 r₂ hr₂ (g i.succ ⁻¹ᵁ UB)) ∧
          ∃ (UZ₁ : Z₁.left.Opens) (UZ₂ : Z₂.left.Opens) (ψ' : Z₁.left.RationalMap Z₂.left)
            (hdom : ψ'.IsDominant),
            (letI := hZ₁.1; letI := hZ₁.2.1; letI := hZ₂.1; letI := hZ₂.2.1; IsToroidalBirationalMap UZ₁ UZ₂ ψ') ∧
            (r₁ ≫ g i.castSucc) ⁻¹ᵁ UB ≤ UZ₁ ∧ (r₂ ≫ g i.succ) ⁻¹ᵁ UB ≤ UZ₂ ∧
            (letI := hZ₁.1; letI := hZ₂.1; haveI := hdom; ψ'.comp (r₂ ≫ g i.succ).toRationalMap = (r₁ ≫ g i.castSucc).toRationalMap) := by
  classical
  haveI := hfproj
  obtain ⟨φ, hφ, hφrat, hUAle⟩ : ∃ φ : A.left.PartialIso B.left, φ.IsOver A.hom B.hom ∧
      φ.toRationalMap = f.toRationalMap ∧ UA ≤ φ.toPartialMap.domain := by
    by_cases hUB : (UB : Set B.left).Nonempty
    · have hUAne : (UA : Set A.left).Nonempty := by
        obtain ⟨b, hb⟩ := hUB
        haveI := hiso
        exact ⟨_, ((inv (f.resLE UB UA hpre.ge)) ⟨b, hb⟩).property⟩
      haveI := hiso
      refine ⟨{ source := UA, dense_source := UA.isOpen.dense hUAne, target := UB,
                dense_target := UB.isOpen.dense hUB, iso := asIso (f.resLE UB UA hpre.ge) },
        ?_, ?_, le_rfl⟩
      · change f.resLE UB UA hpre.ge ≫ UB.ι ≫ B.hom = UA.ι ≫ A.hom
        rw [Scheme.Hom.resLE_comp_ι_assoc, hfover]
      · refine Scheme.PartialMap.toRationalMap_eq_iff.mpr
          ⟨UA, UA.isOpen.dense hUAne, le_rfl, le_top, ?_⟩
        change A.left.homOfLE _ ≫ f.resLE UB UA hpre.ge ≫ UB.ι =
          A.left.homOfLE _ ≫ A.left.topIso.hom ≫ f
        rw [Scheme.Hom.resLE_comp_ι, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc,
          Scheme.homOfLE_ι_assoc]
    · refine ⟨ψ, hψ, hψrat, ?_⟩
      intro x hx
      rw [← hpre] at hx
      exact absurd ⟨f x, hx⟩ hUB
  refine (cobordismFactorization A.hom B.hom φ hφ f hfover hφrat.symm UA hUAle).elim
    fun V h => ?_
  refine h.elim fun v h => ?_
  refine h.elim fun hInt h => ?_
  refine h.elim fun hSep h => ?_
  refine h.elim fun hFT h => ?_
  refine h.elim fun hQC h => ?_
  refine h.elim fun hSm h => ?_
  refine h.elim fun normal h => ?_
  refine h.elim fun hMod h => ?_
  refine h.elim fun C h => ?_
  refine h.elim fun data h => ?_
  refine h.2.elim fun χ h => ?_
  refine h.elim fun m h => ?_
  refine h.elim fun hm h => ?_
  refine h.elim fun a h => ?_
  refine h.elim fun c h => ?_
  refine h.elim fun Seq h => ?_
  have hSeqCob := h.1
  refine h.2.elim fun UB' h => ?_
  have hUB' := h.1
  have hproper := h.2.1
  have hproj := h.2.2.1
  have hinit := h.2.2.2.1
  have hfin := h.2.2.2.2
  letI : IsIntegral V := hInt
  letI : IsSeparated v := hSep
  letI : LocallyOfFiniteType v := hFT
  letI : QuasiCompact v := hQC
  letI : Smooth v := hSm
  letI : ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk v) := hMod
  -- the first quotient is `A`
  obtain ⟨-, -, hUVimg⟩ :=
    markedOpenCondition_data v normal A.hom B.hom φ hφ C UA UB' hUB'
  have h0 := cobordismQuotientSequence_first_term v normal A.hom B.hom φ hφ C data χ m a c Seq
  haveI : Scheme.IsSeparated B.left := Scheme.IsSeparated.of_isSeparated B.hom
  haveI : IsIntegral C.Qminus := C.geometricMinus.1
  haveI : Scheme.IsSeparated (Over.mk B.hom).left := ‹Scheme.IsSeparated B.left›
  have hg0 : C.kappa1.hom ≫ data.nativeCompactification.endpoint₁.left ≫
      data.nativeCompactification.pi₂.left = C.kappa1.hom ≫ f := by
    rw [hφrat, Scheme.RationalMap.comp_toRationalMap] at hinit
    have h1 := Scheme.PartialMap.toRationalMap_eq_iff.mp
      (show Scheme.PartialMap.toRationalMap (Scheme.Hom.toPartialMap
          (C.kappa1.hom ≫ data.nativeCompactification.endpoint₁.left ≫
            data.nativeCompactification.pi₂.left)) =
        Scheme.PartialMap.toRationalMap (Scheme.Hom.toPartialMap (C.kappa1.hom ≫ f)) from hinit)
    obtain ⟨O, hO, _, _, e⟩ := h1
    have : IsDominant O.ι := Opens.isDominant_ι hO
    refine ext_of_isDominant O.ι ?_
    have e' : C.Qminus.homOfLE (le_top : O ≤ ⊤) ≫ C.Qminus.topIso.hom ≫
          (C.kappa1.hom ≫ data.nativeCompactification.endpoint₁.left ≫
            data.nativeCompactification.pi₂.left) =
        C.Qminus.homOfLE (le_top : O ≤ ⊤) ≫ C.Qminus.topIso.hom ≫ (C.kappa1.hom ≫ f) := e
    rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc] at e'
    exact e'
  have hfirst : ∃ e : (Seq.1 0).2.1.left ≅ A.left, e.hom ≫ f = (Seq.1 0).2.1.hom ∧
      (Seq.1 0).2.2.left '' {x : (Seq.1 0).1.toScheme |
          x.val ∈ (C.sourceOpen ⊓ C.targetOpen).ι ''ᵁ UB'} = e.hom ⁻¹' (UA : Set A.left) := by
    rw [h0]
    exact ⟨C.kappa1, hg0.symm, hUVimg⟩
  have hlast : IsIso (Seq.1 (Fin.last m)).2.1.hom := by
    rw [hfin]
    change IsIso C.kappa2.hom
    infer_instance
  -- the geometric quotients and the steps, read from the sequence
  have hgeo := cobordismQuotientSequence_geometric v normal A.hom B.hom φ hφ C data χ m a c Seq
  have hmaps := cobordismQuotientSequence_step_lift v normal A.hom B.hom φ hφ C data χ m a c Seq
  exact torifiedSequence_of_quotientData f hfover φ hφ UA UB hpre hiso V v normal C data χ m hm
    (fun k => (Seq.1 k).1) (fun k => (Seq.1 k).2.1) (fun k => (Seq.1 k).2.2.left)
    (fun j => Seq.2.1 j) hSeqCob hgeo hmaps UB' hUB' hproper hproj hfirst hlast

end HodgeAtoms
