module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Over any field `K`, universal linear combinations of fixed sections generate on an open locus of the
coefficient space, with the corresponding generating tuples on its complex fibers. -/
@[blueprint "binary_form_coefficient_sections"]
theorem binaryFormCoefficientSections (K : Type) [Field K] (n d : ℕ) :
    let S := Spec (.of K)
    let X := ℙ(Fin 2; S)
    let p := ProjectiveSpace.toBase (Fin 2) S
    let R := MvPolynomial (Fin (n + 1) × Fin (d + 1)) K
    let a : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap K R))
    let scalars := (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop
    ∀ (L : InvertibleSheaf X) (b : Fin (d + 1) → Γ(L.obj, ⊤)),
      ∃ (U : (Spec (.of R)).Opens) (M : InvertibleSheaf (ℙ(Fin 2; U.toScheme)))
        (s : Fin (n + 1) → Γ(M.obj, ⊤)),
        (⨆ i, M.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ c : Fin (n + 1) × Fin (d + 1) → K,
          let v := fun i : Fin (n + 1) ↦ ∑ j, scalars (c (i, j)) • b j
          (⨆ i, L.obj.nonvanishingLocus (v i)) = ⊤ →
          ∃ t : S ⟶ U.toScheme, t ≫ U.ι = Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) ∧
            t ≫ U.ι ≫ a = 𝟙 S ∧
            let k : X ⟶ ℙ(Fin 2; U.toScheme) :=
              pullback.map (terminal.from S) (terminal.from _)
                (terminal.from U.toScheme) (terminal.from _) t (𝟙 _) (𝟙 _)
                (terminal.hom_ext _ _) (terminal.hom_ext _ _)
            ∃ e : (Scheme.Modules.pullback k).obj M.obj ≅ L.obj,
              ∀ i, e.hom.app ⊤ (k.pullbackSections M.obj ⊤ (s i)) = v i := by
  classical
  extract_lets S X p R a scalars
  intro L b
  let Q : Scheme := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let A : Scheme := Spec (.of R)
  let πA : ℙ(Fin 2; A) ⟶ A := ProjectiveSpace.toBase (Fin 2) A
  let scalarsA : R → Γ(ℙ(Fin 2; A), ⊤) := fun r ↦ πA.appTop ((Scheme.ΓSpecIso (.of R)).inv r)
  let h : ℙ(Fin 2; A) ⟶ X :=
    pullback.map (terminal.from A) (terminal.from Q) (terminal.from S) (terminal.from Q)
      a (𝟙 Q) (𝟙 (⊤_ Scheme)) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hNinv : SheafOfModules.isInvertible (ℙ(Fin 2; A))
      ((Scheme.Modules.pullback h).obj L.obj) :=
    SheafOfModules.isInvertible_pullback h L.obj
  let u : Fin (n + 1) → Γ((Scheme.Modules.pullback h).obj L.obj, ⊤) := fun i ↦
    ∑ j, scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j)
  let W : (ℙ(Fin 2; A)).Opens :=
    ⨆ i, ((Scheme.Modules.pullback h).obj L.obj).nonvanishingLocus (u i)
  have hπD_closed : IsClosed (πA.base '' (W : Set (ℙ(Fin 2; A)))ᶜ) :=
    πA.isClosedMap _ W.isOpen.isClosed_compl
  let U : A.Opens := ⟨(πA.base '' (W : Set (ℙ(Fin 2; A)))ᶜ)ᶜ, hπD_closed.isOpen_compl⟩
  let j : ℙ(Fin 2; U.toScheme) ⟶ ℙ(Fin 2; A) :=
    pullback.map (terminal.from U.toScheme) (terminal.from Q) (terminal.from A)
      (terminal.from Q) U.ι (𝟙 Q) (𝟙 (⊤_ Scheme)) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hMinv : SheafOfModules.isInvertible (ℙ(Fin 2; U.toScheme))
      ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)) :=
    SheafOfModules.isInvertible_pullback j ((Scheme.Modules.pullback h).obj L.obj)
  let M : InvertibleSheaf (ℙ(Fin 2; U.toScheme)) :=
    (InvertibleSheaf.pullback j).obj ⟨(Scheme.Modules.pullback h).obj L.obj, hNinv⟩
  let s : Fin (n + 1) → Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj), ⊤) :=
    fun i ↦ j.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)
  have hsqj : j ≫ πA = ProjectiveSpace.toBase (Fin 2) U.toScheme ≫ U.ι := by
    change pullback.map (terminal.from U.toScheme) (terminal.from Q) (terminal.from A)
        (terminal.from Q) U.ι (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ ≫
      pullback.fst (terminal.from A) (terminal.from Q) =
      pullback.fst (terminal.from U.toScheme) (terminal.from Q) ≫ U.ι
    rw [pullback.map, pullback.lift_fst]
  have h_range_j : Set.range j ⊆ πA.base ⁻¹' (U : Set A) := by
    rintro _ ⟨z, rfl⟩
    change πA (j z) ∈ (U : Set A)
    rw [show πA (j z) = (j ≫ πA) z from rfl, hsqj]
    exact (ProjectiveSpace.toBase (Fin 2) U.toScheme z).2
  have h_range_j_W : Set.range j ⊆ (W : Set (ℙ(Fin 2; A))) := by
    intro y hy
    have hy' : πA.base y ∈ (U : Set A) := h_range_j hy
    change πA.base y ∈ (πA.base '' (W : Set (ℙ(Fin 2; A)))ᶜ)ᶜ at hy'
    rw [Set.mem_compl_iff, Set.mem_image] at hy'
    push_neg at hy'
    by_contra hWy
    exact hy' y (by simpa using hWy) rfl
  have hW : j ⁻¹ᵁ W = ⊤ := by
    apply top_unique
    intro y _
    exact h_range_j_W ⟨y, rfl⟩
  refine ⟨U, M, s, ?_, ?_⟩
  · have h1 : ∀ i, ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)).nonvanishingLocus
        (j.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)) =
        j ⁻¹ᵁ ((Scheme.Modules.pullback h).obj L.obj).nonvanishingLocus (u i) :=
      fun i ↦ Scheme.Hom.nonvanishingLocus_pullbackSections j (s := u i)
    change (⨆ i, ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)).nonvanishingLocus
      (j.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i))) = ⊤
    simp only [h1]
    exact (TopologicalSpace.Opens.map_iSup (f := j.base)
      (U := fun i => ((Scheme.Modules.pullback h).obj L.obj).nonvanishingLocus (u i))).symm.trans hW
  · intro c
    intro v hcover
    let g : S ⟶ A := Spec.map (CommRingCat.ofHom (MvPolynomial.eval c))
    have hga : g ≫ a = 𝟙 S := by
      change Spec.map (CommRingCat.ofHom (MvPolynomial.eval c)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R)) = 𝟙 S
      rw [← Spec.map_comp]
      have h2 : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom (MvPolynomial.eval c) =
          𝟙 (CommRingCat.of K) := by
        ext x
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
          CommRingCat.hom_id, RingHom.id_apply]
        rw [MvPolynomial.algebraMap_eq]
        exact MvPolynomial.eval_C x
      rw [h2, Spec.map_id]
    let l : X ⟶ ℙ(Fin 2; A) :=
      pullback.map (terminal.from S) (terminal.from Q) (terminal.from A) (terminal.from Q)
        g (𝟙 Q) (𝟙 (⊤_ Scheme)) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have hsq : l ≫ πA = p ≫ g := by
      change pullback.map (terminal.from S) (terminal.from Q) (terminal.from A)
          (terminal.from Q) g (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ ≫
        pullback.fst (terminal.from A) (terminal.from Q) =
        pullback.fst (terminal.from S) (terminal.from Q) ≫ g
      rw [pullback.map, pullback.lift_fst]
    have hls : l ≫ pullback.snd (terminal.from A) (terminal.from Q) =
        pullback.snd (terminal.from S) (terminal.from Q) := by
      change pullback.map (terminal.from S) (terminal.from Q) (terminal.from A)
          (terminal.from Q) g (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ ≫
        pullback.snd (terminal.from A) (terminal.from Q) =
        pullback.snd (terminal.from S) (terminal.from Q)
      rw [pullback.map, pullback.lift_snd, Category.comp_id]
    have h_lh : l ≫ h = 𝟙 X := by
      change pullback.map (terminal.from S) (terminal.from Q) (terminal.from A)
          (terminal.from Q) g (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ ≫
        pullback.map (terminal.from A) (terminal.from Q) (terminal.from S)
          (terminal.from Q) a (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ = 𝟙 X
      rw [pullback.map_comp]
      simp only [hga, Category.id_comp]
      exact pullback.map_id
    have h_scalars : ∀ r : R, l.appTop (scalarsA r) = scalars (MvPolynomial.eval c r) := by
      intro r
      have h1 : l.appTop (scalarsA r) = (l ≫ πA).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
        rw [Scheme.Hom.comp_appTop]
        rfl
      rw [h1, hsq]
      have h2 : (p ≫ g).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
          p.appTop (g.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) := by
        rw [Scheme.Hom.comp_appTop]
        rfl
      rw [h2]
      have h3 : g.appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
          (Scheme.ΓSpecIso (.of K)).inv (MvPolynomial.eval c r) := by
        dsimp only [g]
        rw [Spec.map_appTop]
        simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom]
        rw [Iso.inv_hom_id_apply]
        rfl
      rw [h3]
      rfl
    -- The comparison `l^* h^* L ≅ L`.
    have sq_lh : CommSq l (𝟙 X) h (𝟙 X) := ⟨by rw [h_lh]; simp⟩
    let e_l : (Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback h).obj L.obj) ≅ L.obj :=
      (Scheme.Modules.pullbackCompIsoOfCommSq sq_lh).app L.obj ≪≫
        (Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback (𝟙 X)).obj L.obj) ≪≫
        (Scheme.Modules.pullbackId X).app L.obj
    have h_base : ∀ y : Γ(L.obj, ⊤),
        e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
          (h.pullbackSections L.obj ⊤ y)) = y := by
      intro y
      have step1 := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq_lh L.obj y
      have step2 := Scheme.Hom.pullbackSections_id ((Scheme.Modules.pullback (𝟙 X)).obj L.obj) ⊤
        (Scheme.Hom.pullbackSections (𝟙 X) L.obj ⊤ y)
      have step3 := Scheme.Hom.pullbackSections_id L.obj ⊤ y
      show ((Scheme.Modules.pullbackId X).hom.app L.obj).app ⊤
          (((Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj L.obj)).app ⊤
            (((Scheme.Modules.pullbackCompIsoOfCommSq sq_lh).hom.app L.obj).app ⊤
              (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
                (h.pullbackSections L.obj ⊤ y)))) = y
      rw [step1, step2, step3]
    -- Distribution of the pullback of sections over a finite sum.
    have hsum_pull : ∀ (F : Fin (d + 1) → Γ((Scheme.Modules.pullback h).obj L.obj, ⊤)),
        (Scheme.Hom.pullbackSections l ((Scheme.Modules.pullback h).obj L.obj) ⊤) (∑ j, F j) =
          ∑ j, (Scheme.Hom.pullbackSections l ((Scheme.Modules.pullback h).obj L.obj) ⊤) (F j) := by
      intro F
      have hsum := map_sum (Scheme.Hom.pullbackSections l ((Scheme.Modules.pullback h).obj L.obj) ⊤) F Finset.univ
      simpa using hsum
    have hsum_hom : ∀ (F : Fin (d + 1) →
          Γ((Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback h).obj L.obj), ⊤)),
        e_l.hom.app ⊤ (∑ j, F j) = ∑ j, e_l.hom.app ⊤ (F j) := by
      intro F
      have hsum := map_sum (ConcreteCategory.hom (Scheme.Modules.Hom.app e_l.hom ⊤)) F Finset.univ
      simpa using hsum
    have he_l : ∀ i, e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)) =
        v i := by
      intro i
      have hterm : ∀ j : Fin (d + 1),
          e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
            (scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j)))
          = scalars (c (i, j)) • b j := by
        intro j
        have hcoeff : l.appTop ((ℙ(Fin 2; A)).presheaf.map (h ⁻¹ᵁ ⊤).leTop.op
              (scalarsA (MvPolynomial.X (i, j))))
            = X.presheaf.map (⊤ : X.Opens).leTop.op (scalars (c (i, j))) := by
          have h1 := h_scalars (MvPolynomial.X (i, j))
          rw [MvPolynomial.eval_X] at h1
          rw [← h1]
          exact CategoryTheory.NatTrans.naturality_apply l.c
            ((h ⁻¹ᵁ ⊤).leTop).op (scalarsA (MvPolynomial.X (i, j)))
        have hidX : X.presheaf.map (⊤ : X.Opens).leTop.op (scalars (c (i, j)))
            = scalars (c (i, j)) := by
          rw [show ((⊤ : X.Opens).leTop).op = 𝟙 _ from Subsingleton.elim _ _]
          simp
        calc e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
              (scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j)))
            = e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
                (((ℙ(Fin 2; A)).presheaf.map (h ⁻¹ᵁ ⊤).leTop.op
                  (scalarsA (MvPolynomial.X (i, j)))) •
                  h.pullbackSections L.obj ⊤ (b j))) := by
              rw [Scheme.Modules.sectionsGlobal_smul]
          _ = e_l.hom.app ⊤ (((l.app ⊤).hom ((ℙ(Fin 2; A)).presheaf.map (h ⁻¹ᵁ ⊤).leTop.op
                  (scalarsA (MvPolynomial.X (i, j))))) •
                l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
                  (h.pullbackSections L.obj ⊤ (b j))) :=
              congrArg _ (map_smulₛₗ _ _ _)
          _ = (l.appTop ((ℙ(Fin 2; A)).presheaf.map (h ⁻¹ᵁ ⊤).leTop.op
                  (scalarsA (MvPolynomial.X (i, j))))) •
                e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
                  (h.pullbackSections L.obj ⊤ (b j))) :=
              Scheme.Modules.Hom.app_smul _ _ _
          _ = (l.appTop ((ℙ(Fin 2; A)).presheaf.map (h ⁻¹ᵁ ⊤).leTop.op
                  (scalarsA (MvPolynomial.X (i, j))))) • b j := by
              rw [h_base]
          _ = scalars (c (i, j)) • b j := by
              rw [hcoeff, hidX]
      have hstep : l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)
          = ∑ j, l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
              (scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j)) :=
        hsum_pull _
      calc e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i))
          = e_l.hom.app ⊤ (∑ j, l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
              (scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j))) :=
            congrArg (ConcreteCategory.hom (Scheme.Modules.Hom.app e_l.hom ⊤)) hstep
        _ = ∑ j, e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤
              (scalarsA (MvPolynomial.X (i, j)) • h.pullbackSections L.obj ⊤ (b j))) :=
            hsum_hom _
        _ = ∑ j, scalars (c (i, j)) • b j :=
            Finset.sum_congr rfl (fun j _ => hterm j)
        _ = v i := rfl
    -- The range of `l` lies in the nonvanishing locus.
    have h_range_l_W : Set.range l ⊆ (W : Set (ℙ(Fin 2; A))) := by
      rintro _ ⟨z, rfl⟩
      have hz : z ∈ ⨆ i, L.obj.nonvanishingLocus (v i) := by
        rw [hcover]
        exact trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      have hmem : z ∈ L.obj.nonvanishingLocus
          (e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i))) := by
        rw [he_l i]
        exact hi
      have h_nonvan : L.obj.nonvanishingLocus
            (e_l.hom.app ⊤ (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i))) =
          ((Scheme.Modules.pullback l).obj ((Scheme.Modules.pullback h).obj L.obj)).nonvanishingLocus
            (l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)) :=
        Scheme.Modules.nonvanishingLocus_hom_app e_l _
      rw [h_nonvan] at hmem
      have h_pull := Scheme.Hom.nonvanishingLocus_pullbackSections l (s := u i)
      rw [h_pull] at hmem
      exact TopologicalSpace.Opens.mem_map.mp hmem
    -- Every point above a point of the range of `g` lies in the range of `l`.
    have h_range_l : πA.base ⁻¹' Set.range g ⊆ Set.range l := by
      let P : Scheme := pullback πA g
      let fstP : P ⟶ ℙ(Fin 2; A) := pullback.fst πA g
      let sndP : P ⟶ S := pullback.snd πA g
      have hwψ : sndP ≫ (terminal.from S)
          = (fstP ≫ pullback.snd (terminal.from A) (terminal.from Q)) ≫ (terminal.from Q) :=
        terminal.hom_ext _ _
      let ψ : P ⟶ X := pullback.lift sndP
        (fstP ≫ pullback.snd (terminal.from A) (terminal.from Q)) hwψ
      have hψfst : ψ ≫ p = sndP := pullback.lift_fst _ _ _
      have hψsnd : ψ ≫ pullback.snd (terminal.from S) (terminal.from Q)
          = fstP ≫ pullback.snd (terminal.from A) (terminal.from Q) :=
        pullback.lift_snd _ _ _
      have hψl : ψ ≫ l = fstP := by
        have h1 : (ψ ≫ l) ≫ πA = fstP ≫ πA := by
          rw [Category.assoc, hsq, ← Category.assoc, hψfst]
          exact pullback.condition.symm
        have h2 : (ψ ≫ l) ≫ pullback.snd (terminal.from A) (terminal.from Q)
            = fstP ≫ pullback.snd (terminal.from A) (terminal.from Q) := by
          calc (ψ ≫ l) ≫ pullback.snd (terminal.from A) (terminal.from Q)
              = ψ ≫ (l ≫ pullback.snd (terminal.from A) (terminal.from Q)) :=
                Category.assoc _ _ _
            _ = ψ ≫ pullback.snd (terminal.from S) (terminal.from Q) := by rw [hls]
            _ = fstP ≫ pullback.snd (terminal.from A) (terminal.from Q) := hψsnd
        exact pullback.hom_ext h1 h2
      intro y hy
      have hyP : y ∈ Set.range (pullback.fst πA g) := by
        rw [Scheme.Pullback.range_fst]
        exact hy
      obtain ⟨w, hw⟩ := hyP
      refine ⟨ψ w, ?_⟩
      rw [show l (ψ w) = (ψ ≫ l) w from rfl, hψl]
      exact hw
    have h_range_g_U : Set.range g ⊆ (U : Set A) := by
      intro x hx
      change x ∈ (πA.base '' (W : Set (ℙ(Fin 2; A)))ᶜ)ᶜ
      rw [Set.mem_compl_iff, Set.mem_image]
      push_neg
      intro y hy hxy
      obtain ⟨z, hz⟩ := hx
      have hy' : y ∈ Set.range l := h_range_l ⟨z, hz.trans hxy.symm⟩
      exact hy (h_range_l_W hy')
    have hrg : Set.range g ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      exact h_range_g_U
    let t : S ⟶ U.toScheme := IsOpenImmersion.lift U.ι g hrg
    have ht : t ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g hrg
    have ht' : t ≫ U.ι ≫ a = 𝟙 S := by
      rw [← Category.assoc, ht]
      exact hga
    let k : X ⟶ ℙ(Fin 2; U.toScheme) :=
      pullback.map (terminal.from S) (terminal.from Q) (terminal.from U.toScheme)
        (terminal.from Q) t (𝟙 Q) (𝟙 (⊤_ Scheme)) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have h_kj : k ≫ j = l := by
      change pullback.map (terminal.from S) (terminal.from Q) (terminal.from U.toScheme)
          (terminal.from Q) t (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ ≫
        pullback.map (terminal.from U.toScheme) (terminal.from Q) (terminal.from A)
          (terminal.from Q) U.ι (𝟙 Q) (𝟙 (⊤_ Scheme)) _ _ = l
      rw [pullback.map_comp]
      simp only [ht, Category.id_comp]
      rfl
    -- The comparison `k^* j^* h^* L ≅ L`.
    have sq_kj : CommSq k l j (𝟙 (ℙ(Fin 2; A))) := ⟨by rw [h_kj, Category.comp_id]⟩
    let e : (Scheme.Modules.pullback k).obj
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)) ≅ L.obj :=
      (Scheme.Modules.pullbackCompIsoOfCommSq sq_kj).app ((Scheme.Modules.pullback h).obj L.obj) ≪≫
        (Scheme.Modules.pullback l).mapIso
          ((Scheme.Modules.pullbackId ((Scheme.Modules.pullback h).obj L.obj |> fun _ => ℙ(Fin 2; A))).app
            ((Scheme.Modules.pullback h).obj L.obj)) ≪≫ e_l
    have he : ∀ i, e.hom.app ⊤ (k.pullbackSections
        ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)) ⊤ (s i)) = v i := by
      intro i
      have step1 := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections sq_kj
        ((Scheme.Modules.pullback h).obj L.obj) (u i)
      have step2 : ((Scheme.Modules.pullback l).mapIso
            ((Scheme.Modules.pullbackId ((Scheme.Modules.pullback h).obj L.obj
              |> fun _ => ℙ(Fin 2; A))).app ((Scheme.Modules.pullback h).obj L.obj))).hom.app ⊤
          (l.pullbackSections
            ((Scheme.Modules.pullback (𝟙 (ℙ(Fin 2; A)))).obj ((Scheme.Modules.pullback h).obj L.obj)) ⊤
            (Scheme.Hom.pullbackSections (𝟙 (ℙ(Fin 2; A))) ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i)))
        = l.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i) := by
        have hnat := Scheme.Hom.pullbackSections_naturality l _ ⊤
          (((Scheme.Modules.pullbackId (ℙ(Fin 2; A))).hom.app
            ((Scheme.Modules.pullback h).obj L.obj)))
          (Scheme.Hom.pullbackSections (𝟙 (ℙ(Fin 2; A))) ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i))
        rw [Scheme.Hom.pullbackSections_id] at hnat
        exact hnat
      show e_l.hom.app ⊤ (((Scheme.Modules.pullback l).mapIso
            ((Scheme.Modules.pullbackId ((Scheme.Modules.pullback h).obj L.obj
              |> fun _ => ℙ(Fin 2; A))).app ((Scheme.Modules.pullback h).obj L.obj))).hom.app ⊤
          (((Scheme.Modules.pullbackCompIsoOfCommSq sq_kj).hom.app
            ((Scheme.Modules.pullback h).obj L.obj)).app ⊤
            (k.pullbackSections
              ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback h).obj L.obj)) ⊤ (s i)))) = v i
      rw [show s i = j.pullbackSections ((Scheme.Modules.pullback h).obj L.obj) ⊤ (u i) from rfl,
        step1, step2]
      exact he_l i
    refine ⟨t, ht, ht', ?_⟩
    exact ⟨e, he⟩

end HodgeAtoms
