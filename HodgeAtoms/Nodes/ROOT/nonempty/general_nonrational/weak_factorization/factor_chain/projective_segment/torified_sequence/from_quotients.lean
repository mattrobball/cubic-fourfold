module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.sequence_pieces_cobordant.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.assembly

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The torified sequence from the data of a quotient sequence of a cobordism of
`f : A ⟶ B`, given over free variables: the quotients `W k` over `B` with their geometric
quotient maps `q k`, the steps `ψs j`, the cobordant pieces, the marked open, and the
identification of the first quotient with `A`. -/
theorem torifiedSequence_of_quotientData
    {A B : Over 𝐒}
    [IsIntegral A.left] [IsProper A.hom] [Smooth A.hom]
    [IsIntegral B.left] [IsProper B.hom] [Smooth B.hom]
    (f : A.left ⟶ B.left) (hfover : f ≫ B.hom = A.hom)
    (φ : A.left.PartialIso B.left) (hφ : φ.IsOver A.hom B.hom)
    (UA : A.left.Opens) (UB : B.left.Opens) (hpre : f ⁻¹ᵁ UB = UA)
    (hiso : IsIso (f.resLE UB UA hpre.ge))
    (V : Scheme) (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v] [Smooth v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk v)]
    (C : BirationalCobordism v normal A.hom B.hom φ hφ)
    (data : CompactifiedCobordismNodeData v normal A.hom B.hom φ hφ C)
    (χ : collapsibilityRanking v normal A.hom B.hom φ hφ C)
    (m : ℕ) (hm : 1 ≤ m)
    (Uo : Fin (m + 1) → V.Opens) (W : Fin (m + 1) → Over B.left)
    (q : ∀ k, (Uo k).toScheme ⟶ (W k).left)
    (ψs : ∀ j : Fin m, (W j.castSucc).left.PartialIso (W j.succ).left)
    (hSeqCob : sequencePiecesCobordant v normal A.hom B.hom φ hφ C data χ m Uo W q ψs)
    (hgeo : ∀ k, ∃ stable, ∃ h : q k ≫ (W k).hom ≫ B.hom = (Uo k).ι ≫ v,
      (quotients v normal).2.2.1 (Uo k) stable ((W k).hom ≫ B.hom) (Over.homMk (q k) h))
    (hmaps : ∀ j : Fin m, ∃ l : (Uo j.castSucc ⊓ Uo j.succ).toScheme ⟶ (ψs j).source.toScheme,
      l ≫ (ψs j).source.ι =
        V.homOfLE (show Uo j.castSucc ⊓ Uo j.succ ≤ Uo j.castSucc from inf_le_left) ≫
          q j.castSucc ∧
      l ≫ (ψs j).iso.hom ≫ (ψs j).target.ι =
        V.homOfLE (show Uo j.castSucc ⊓ Uo j.succ ≤ Uo j.succ from inf_le_right) ≫ q j.succ)
    (UB' : (C.sourceOpen ⊓ C.targetOpen).toScheme.Opens)
    (hUB' : markedOpenCondition v normal A.hom B.hom φ hφ C UA UB')
    (hproper : ∀ i : Fin (m + 1), IsProper ((W i).hom ≫ B.hom))
    (hproj : ∀ i : Fin (m + 1), IsGrothendieckProjective (W i).hom)
    (hfirst : ∃ e : (W 0).left ≅ A.left, e.hom ≫ f = (W 0).hom ∧
      q 0 '' {x : (Uo 0).toScheme | x.val ∈ (C.sourceOpen ⊓ C.targetOpen).ι ''ᵁ UB'} =
        e.hom ⁻¹' (UA : Set A.left))
    (hlast : IsIso (W (Fin.last m)).hom) :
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
  obtain ⟨e, he, himg0⟩ := hfirst
  choose qstab qh qgeo using hgeo
  haveI hWint : ∀ k, IsIntegral (W k).left := fun k =>
    ((quotients_geometric_iff v normal (Uo k) (qstab k) _ _).mp (qgeo k)).1
  haveI hWproper : ∀ k, IsProper ((W k).hom ≫ B.hom) := hproper
  have hsm0 : Smooth ((W 0).hom ≫ B.hom) := by
    rw [← he, Category.assoc, hfover]
    infer_instance
  have hsmm : Smooth ((W (Fin.last m)).hom ≫ B.hom) := by
    haveI := hlast
    infer_instance
  -- the pieces
  obtain ⟨P, hPint, hPqc, hPn, hPs, hpc⟩ :=
    sequencePiecesCobordant_piece_data v normal A.hom B.hom φ hφ C data χ m Uo W q ψs hSeqCob
  haveI := hPint
  haveI := hPqc
  choose hOver Cb hQE hRA hAm hAp hem hep hle hfOver using hpc
  -- the marked open
  obtain ⟨hUVs, hUVf, -⟩ :=
    markedOpenCondition_data v normal A.hom B.hom φ hφ C UA UB' hUB'
  obtain ⟨UV, hUVdef⟩ : ∃ UV : V.Opens, UV = (C.sourceOpen ⊓ C.targetOpen).ι ''ᵁ UB' :=
    ⟨_, rfl⟩
  rw [← hUVdef] at hUVs hUVf himg0
  have hUVle : UV ≤ C.sourceOpen ⊓ C.targetOpen :=
    hUVdef ▸ (C.sourceOpen ⊓ C.targetOpen).ι_image_le UB'
  have hUVA : ∀ j : Fin m, UV ≤ Uo j.castSucc ⊓ Uo j.succ := fun j => hUVle.trans (hle j)
  obtain ⟨U, hU⟩ : ∃ U : ∀ k, (W k).left.Opens, ∀ k,
      (U k : Set (W k).left) = q k '' {x : (Uo k).toScheme | x.val ∈ UV} :=
    ⟨fun k => ⟨_, geometricQuotient_stable_image_isOpen v normal (Uo k) (qstab k) _
      (Over.homMk (q k) (qh k)) (qgeo k) UV hUVs⟩, fun _ => rfl⟩
  have hbase : ∃ s : UB.toScheme ⟶ (W 0).left, s ≫ (W 0).hom = UB.ι ∧
      Set.range s = (U 0 : Set (W 0).left) := by
    rw [hU, himg0, ← he]
    haveI := hiso
    obtain ⟨r, hr⟩ : ∃ r : UA.toScheme ≅ UB.toScheme, r.hom = f.resLE UB UA hpre.ge :=
      ⟨asIso (f.resLE UB UA hpre.ge), rfl⟩
    refine ⟨r.inv ≫ UA.ι ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← Scheme.Hom.resLE_comp_ι f hpre.ge, ← hr, Iso.inv_hom_id_assoc]
    · have hk : ∀ z, e.hom (e.inv z) = z := fun z =>
        congrArg (fun k : A.left ⟶ A.left => k.base z) e.inv_hom_id
      have hk' : ∀ z, e.inv (e.hom z) = z := fun z =>
        congrArg (fun k : (W 0).left ⟶ (W 0).left => k.base z) e.hom_inv_id
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        change e.hom (e.inv (UA.ι (r.inv t))) ∈ (UA : Set A.left)
        rw [hk]
        exact (r.inv t).property
      · intro hx
        obtain ⟨z, hz⟩ : ∃ z : UA.toScheme, UA.ι z = e.hom x := ⟨⟨_, hx⟩, rfl⟩
        refine ⟨r.hom z, ?_⟩
        change e.inv (UA.ι (r.inv (r.hom z))) = x
        have hrz : r.inv (r.hom z) = z :=
          congrArg (fun k : UA.toScheme ⟶ UA.toScheme => k.base z) r.hom_inv_id
        rw [hrz, hz, hk']
  -- sections of all quotients over `UB`
  choose l hl1 hl2 using hmaps
  have himg : ∀ (O O' : V.Opens) (h : O ≤ O') (_ : UV ≤ O) (Z : Scheme)
      (q : O'.toScheme ⟶ Z),
      (V.homOfLE h ≫ q) '' {z : O.toScheme | z.val ∈ UV} =
        q '' {x : O'.toScheme | x.val ∈ UV} := by
    intro O O' h hUVO Z q
    have hval : ∀ z : O.toScheme, (V.homOfLE h z).val = z.val := fun z => V.homOfLE_apply h z
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨V.homOfLE h z, ?_, rfl⟩
      change (V.homOfLE h z).val ∈ UV
      rw [hval]
      exact hz
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x.val, hUVO hx⟩, hx, ?_⟩
      change q (V.homOfLE h ⟨x.val, hUVO hx⟩) = q x
      exact congrArg q (Subtype.ext (hval _))
  have hsec : ∀ k, ∃ s : UB.toScheme ⟶ (W k).left, s ≫ (W k).hom = UB.ι ∧
      Set.range s = (U k : Set (W k).left) := by
    refine exists_sections_of_partialIso_chain (fun k => (W k).left)
      (fun k => (W k).hom) ψs hfOver
      (fun j => (Uo j.castSucc ⊓ Uo j.succ).toScheme) l _ _ hl1 hl2
      (fun j => {z | z.val ∈ UV}) (fun k => (U k : Set (W k).left)) ?_ ?_ UB ?_
    · intro j
      rw [hU]
      exact himg _ _ _ (hUVA j) _ _
    · intro j
      rw [hU]
      exact himg _ _ _ (hUVA j) _ _
    · exact hbase
  exact torifiedSequence_of_torificationData hm v P hPn hPs
    (fun k => (W k).hom ≫ B.hom) hsm0 hsmm ψs hOver Cb hQE hRA Uo q hAm hAp hem hep UV hUVs
    hUVA hUVf U hU A B f UB (fun k => (W k).hom) (fun _ => rfl) hproj hfOver hsec
    ⟨e, he⟩ hlast

end HodgeAtoms
