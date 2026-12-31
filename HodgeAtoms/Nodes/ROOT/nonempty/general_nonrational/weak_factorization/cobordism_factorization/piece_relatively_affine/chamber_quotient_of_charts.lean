module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_preimage
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chamber_quotient_on_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_quotient_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_standard_cover

/-!
# Gluing a chamber quotient from its standard charts
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The chamber semistable locus is the union of the nonvanishing loci of the sections of positive
degree, indexed by one type. -/
private theorem chamberSemistableLocus_eq_iSup_charts {X Y : Scheme.{0}} (p : X ⟶ Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1)) :
    chamberSemistableLocus p L A sectionMap =
      ⨆ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
        (TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (sectionMap i.1 i.2.1 i.2.2.2) := by
  rw [chamberSemistableLocus_eq_iSup]
  refine le_antisymm (iSup_le fun W => iSup_le fun d => iSup_le fun hd => iSup_le fun s => ?_)
    (iSup_le fun i => ?_)
  · exact le_iSup (fun i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
      A.obj.gradedSectionsGrading W.1 d) =>
      (TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (sectionMap i.1 i.2.1 i.2.2.2))
      ⟨W, d, hd, s⟩
  · exact le_iSup_of_le i.1 (le_iSup_of_le i.2.1 (le_iSup_of_le i.2.2.1
      (le_iSup_of_le i.2.2.2 le_rfl)))

/-- Packaging a glued quotient: the morphism, the property of its underlying morphism, and the
action are collected in one subtype. -/
private theorem nonempty_quotient_of_exists {S X Y Z : Scheme.{0}} (x : X ⟶ S)
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)] (p : X ⟶ Y) (y : Y ⟶ S) (z : Z ⟶ Y)
    (V : X.Opens) (C : (V.toScheme ⟶ Z) → Prop) (q : Over.mk (V.ι ≫ x) ⟶ Over.mk (z ≫ y))
    (hqz : q.left ≫ z = V.ι ≫ p) (hC : C q.left)
    (act : ModObj (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x)))
    (hact : act.smul ≫ (Over.homMk V.ι rfl : Over.mk (V.ι ≫ x) ⟶ Over.mk x) =
      ((splitTorusOver S (Fin 1)).X ◁ (Over.homMk V.ι rfl : Over.mk (V.ι ≫ x) ⟶ Over.mk x)) ≫
        ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x))
    (hq : act.smul ≫ q = snd (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x)) ≫ q)
    (hgood : affineGoodQuotient (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x))
      (Over.mk (z ≫ y)) act q hq) :
    Nonempty (let G := (splitTorusOver S (Fin 1)).X
    let P := Over.mk (V.ι ≫ x)
    let Q := Over.mk (z ≫ y)
    let i : P ⟶ Over.mk x := Over.homMk V.ι (by rfl)
    { q : P ⟶ Q //
      q.left ≫ z = V.ι ≫ p ∧ C q.left ∧
      ∃ act : ModObj G P,
        act.smul ≫ i = (G ◁ i) ≫ ModObj.smul (M := G) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ q = snd G P ≫ q,
          affineGoodQuotient G P Q act q hq }) :=
  ⟨⟨q, hqz, hC, act, hact, hq, hgood⟩⟩


section

variable {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
  [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)] (p : X ⟶ Y) (hp : p ≫ y = x)
  (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (A : QuasiCoherentGradedAlgebra Y)
  (f : (W : Y.affineOpens) → (d : ℕ) →
    A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1))

include hp in
/-- Let `f` assign to every homogeneous section of a graded algebra `A` on `Y` a section of the
corresponding power of a line bundle on `X`. Suppose the nonvanishing loci of these sections are
affine and invariant, and that injective ring maps from the chart rings of the relative Proj of `A`
onto their invariant functions agree on overlaps and satisfy the chart equations. Then these maps
glue to a quotient of the chamber semistable locus by the rank-one split torus. -/
theorem nonempty_chamberQuotient_of_charts
    (φ : ∀ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
      HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow L.obj d).nonvanishingLocus (f W d s)))
    (hVinv : (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
        chamberSemistableLocus p L A f ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ
        chamberSemistableLocus p L A f)
    (hUinv : ∀ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
        ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)) ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ
        ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)))
    (hUaff : ∀ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      IsAffineOpen ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)))
    (hφ : ∀ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      Function.Injective (φ i.1 i.2.1 i.2.2.1 i.2.2.2))
    (hrange : ∀ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d)
      (g : Γ(X, ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)))),
      g ∈ Set.range (φ i.1 i.2.1 i.2.2.1 i.2.2.2) ↔
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left.appLE
          ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2))
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ ((TauCeti.tensorPow L.obj
            i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)))
          (hUinv i) g =
        (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left.appLE ((TauCeti.tensorPow L.obj
          i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2))
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ ((TauCeti.tensorPow L.obj
            i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2))) le_rfl g)
    (hz : ∀ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      (((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (φ i.1 i.2.1 i.2.2.1 i.2.2.2)) ≫ (Proj.awayι
          (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩)) ≫
        A.obj.relativeProjToBase = ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1
          i.2.2.2)).ι ≫ p)
    (hagree : ∀ i k : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d),
      X.homOfLE (inf_le_left : ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1
        i.2.2.2)) ⊓ ((TauCeti.tensorPow L.obj k.2.1).nonvanishingLocus (f k.1 k.2.1 k.2.2.2)) ≤
          ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2))) ≫
          ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (φ i.1 i.2.1 i.2.2.1 i.2.2.2)) ≫ (Proj.awayι
              (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩) =
        X.homOfLE (inf_le_right :
            ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)) ⊓
              ((TauCeti.tensorPow L.obj k.2.1).nonvanishingLocus (f k.1 k.2.1 k.2.2.2)) ≤
                ((TauCeti.tensorPow L.obj k.2.1).nonvanishingLocus (f k.1 k.2.1 k.2.2.2))) ≫
          ((TauCeti.tensorPow L.obj k.2.1).nonvanishingLocus (f k.1 k.2.1 k.2.2.2)).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (φ k.1 k.2.1 k.2.2.1 k.2.2.2)) ≫ (Proj.awayι
              (A.obj.gradedSectionsGrading k.1.1) k.2.2.2.1 k.2.2.2.2 k.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨k.1.1, k.1.2⟩))
    (hpre : ∀ i k : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      (((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (φ i.1 i.2.1 i.2.2.1 i.2.2.2)) ≫ (Proj.awayι
          (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩)) ⁻¹ᵁ (Proj.awayι (A.obj.gradedSectionsGrading
            k.1.1) k.2.2.2.1 k.2.2.2.2 k.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨k.1.1, k.1.2⟩).opensRange =
      ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)).ι ⁻¹ᵁ
        ((TauCeti.tensorPow L.obj k.2.1).nonvanishingLocus (f k.1 k.2.1 k.2.2.2)))
    (heq : ∀ (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
      (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
      (TauCeti.tensorPow L.obj (n • d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow L.obj d).nonvanishingLocus_le
            (f W d s))).op (f W (n • d) t) =
        (((Scheme.ΓSpecIso _).inv ≫
            (((TauCeti.tensorPow L.obj d).nonvanishingLocus
              (f W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ W d hd s))).appTop ≫
            (IsOpenImmersion.ΓIsoTop
              ((TauCeti.tensorPow L.obj d).nonvanishingLocus (f W d s)).ι).hom ≫
          X.presheaf.map
            (eqToHom (Scheme.Opens.opensRange_ι
              ((TauCeti.tensorPow L.obj d).nonvanishingLocus (f W d s))).symm).op)
          (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
            t.2)) •
          (TauCeti.tensorPow L.obj (n • d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow L.obj d).nonvanishingLocus_le
              (f W d s))).op
            (f W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) :
    Nonempty (let G := (splitTorusOver S (Fin 1)).X
    let U := chamberSemistableLocus p L A f
    let P := Over.mk (U.ι ≫ x)
    let Q := Over.mk (A.obj.relativeProjToBase ≫ y)
    let i : P ⟶ Over.mk x := Over.homMk U.ι (by rfl)
    { q : P ⟶ Q //
      q.left ≫ A.obj.relativeProjToBase = U.ι ≫ p ∧
      IsChamberQuotientOnCharts p L A f q.left ∧
      ∃ act : ModObj G P,
        act.smul ≫ i = (G ◁ i) ≫ ModObj.smul (M := G) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ q = snd G P ≫ q,
          affineGoodQuotient G P Q act q hq }) := by
  have hV := chamberSemistableLocus_eq_iSup_charts p L A f
  have hj : ∀ i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d),
      IsOpenImmersion (Proj.awayι (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩) := fun i =>
    isOpenImmersion_awayι_comp_relativeProjCover_f A i.1 i.2.2.1 i.2.2.2
  have hcov := exists_mem_standardChart A
  obtain ⟨q, hqz, hpb, act, hact, hq, hgood⟩ :=
    exists_chartQuotient x p y hp A.obj.relativeProjToBase
      (fun i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d) =>
        ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2)))
          (chamberSemistableLocus p L A f) hV
      hVinv hUinv hUaff
      (fun i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d) =>
        CommRingCat.of
        (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1))
      (fun i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d) =>
        (Proj.awayι (A.obj.gradedSectionsGrading i.1.1) i.2.2.2.1 i.2.2.2.2 i.2.2.1 ≫
          A.obj.relativeProjCover.f ⟨i.1.1, i.1.2⟩)) hcov (fun i => (φ i.1 i.2.1 i.2.2.1 i.2.2.2))
            hφ hrange hz hagree hpre
  have hle : ∀ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
      (TauCeti.tensorPow L.obj d).nonvanishingLocus (f W d s) ≤ chamberSemistableLocus p L A f :=
    fun W d hd s => (le_iSup (fun i : (Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
      A.obj.gradedSectionsGrading W.1 d) =>
        ((TauCeti.tensorPow L.obj i.2.1).nonvanishingLocus (f i.1 i.2.1 i.2.2.2))) ⟨W, d, hd,
          s⟩).trans hV.ge
  have hC : IsChamberQuotientOnCharts p L A f q.left :=
    isChamberQuotientOnCharts_of_ringHom p L A f q.left φ hle
      (fun W d hd s => hpb ⟨W, d, hd, s⟩ (hle W d hd s)) heq
  exact nonempty_quotient_of_exists x p y A.obj.relativeProjToBase
    (chamberSemistableLocus p L A f) (fun g => IsChamberQuotientOnCharts p L A f g)
    q hqz hC act hact hq hgood

end

end HodgeAtoms
