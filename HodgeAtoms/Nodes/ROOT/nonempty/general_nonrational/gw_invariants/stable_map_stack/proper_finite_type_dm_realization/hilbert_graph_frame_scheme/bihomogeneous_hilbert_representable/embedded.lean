module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.fibre_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.numerical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.family
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- **Embedded representability.** Over a base `V`, if `wv : Wv ⟶ V` is
Grothendieck-projective and `i : Wv ↪ ℙⁿ_V` is a closed immersion over `V` with
`(M₁ ⊗ M₂)^{⊗d} ≅ i^* O(1)`, then the bihomogeneous Hilbert functor for `wv`, `M₁`, `M₂`
and `poly` is represented by a proper scheme over `V`. -/
theorem exists_isProper_representableBy_of_embedding {V Wv : Scheme.{u}} (wv : Wv ⟶ V)
    [IsGrothendieckProjective wv] {n : ℕ} (i : Wv ⟶ projectiveSpaceOver n V)
    [IsClosedImmersion i] (hi : i ≫ (projectiveSpaceOver n V ↘ V) = wv)
    (M₁ M₂ : InvertibleSheaf Wv) (d : ℕ)
    (e : (TauCeti.tensorPow (InvertibleSheaf.tensorProduct M₁ M₂) d).obj ≅
      (Scheme.Modules.pullback i).obj
        (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V))
    (poly : MvPolynomial (Fin 2) ℚ) :
    ∃ H : Over V, IsProper H.hom ∧
      Nonempty ((bihomogeneousHilbertSubfunctor Wv wv M₁ M₂ poly).toFunctor.RepresentableBy H) := by
  haveI : IsProper wv := IsGrothendieckProjective.isProper wv
  let Q : Polynomial ℚ :=
    MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly
  obtain ⟨H₀, h₀, U, hprop₀, hflatU, hlfpU, hE, -, huniv⟩ :=
    exists_universal_ideal_le V n Q i.ker
  haveI : IsProper h₀ := hprop₀
  let B : Over V := Over.mk h₀
  let γ_B : pullback h₀ wv ⟶ projectiveSpaceOver n H₀ := graphEmbedding wv i hi h₀
  let I₀ : (pullback B.hom wv).IdealSheafData := U.comap γ_B
  have hI₀map : I₀.map γ_B = U := map_comap_graphEmbedding wv i hi h₀ U hE
  have hproperU : IsProper (U.subschemeι ≫ (projectiveSpaceOver n H₀ ↘ H₀)) := by
    have hproperUι : IsProper U.subschemeι :=
      ((IsClosedImmersion.iff_isProper_and_mono U.subschemeι).mp
        (inferInstance : IsClosedImmersion U.subschemeι)).1
    haveI : IsProper U.subschemeι := hproperUι
    haveI : IsProper (projectiveSpaceOver n H₀ ↘ H₀) :=
      isProper_projectiveSpaceOver n H₀
    infer_instance
  have hflatI₀ : Flat (I₀.subschemeι ≫ pullback.fst B.hom wv) :=
    (props_map_graphEmbedding_iff wv i hi h₀ I₀).1.mpr (by rw [hI₀map]; exact hflatU)
  have hlfpI₀ : LocallyOfFinitePresentation (I₀.subschemeι ≫ pullback.fst B.hom wv) :=
    (props_map_graphEmbedding_iff wv i hi h₀ I₀).2.1.mpr (by rw [hI₀map]; exact hlfpU)
  have hpropI₀ : IsProper (I₀.subschemeι ≫ pullback.fst B.hom wv) :=
    (props_map_graphEmbedding_iff wv i hi h₀ I₀).2.2.mpr (by rw [hI₀map]; exact hproperU)
  haveI : Flat (I₀.subschemeι ≫ pullback.fst B.hom wv) := hflatI₀
  haveI : LocallyOfFinitePresentation (I₀.subschemeι ≫ pullback.fst B.hom wv) := hlfpI₀
  haveI : IsProper (I₀.subschemeι ≫ pullback.fst B.hom wv) := hpropI₀
  have hN : ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ V),
      topologicalKrullDim (pullback wv σ : Scheme.{u}) ≤ (n : WithBot ℕ∞) :=
    fun K _ σ => topologicalKrullDim_fibre_le wv i hi K σ
  let S_clopen : Set H₀ := {x : H₀ | ∀ b c : ℕ,
    MvPolynomial.eval ![(b : ℚ), (c : ℚ)] poly =
      (fibreCoherentEulerCharacteristic (I₀.subschemeι ≫ pullback.fst B.hom wv)
        (InvertibleSheaf.tensorProduct
          (TauCeti.tensorPow ((InvertibleSheaf.pullback
            (I₀.subschemeι ≫ pullback.snd B.hom wv)).obj M₁) b)
          (TauCeti.tensorPow ((InvertibleSheaf.pullback
            (I₀.subschemeι ≫ pullback.snd B.hom wv)).obj M₂) c)).obj x : ℚ)}
  have hclopen : IsClopen S_clopen :=
    isClopen_numericalLocus Wv wv M₁ M₂ poly n hN B I₀
  let O : H₀.Opens := ⟨S_clopen, hclopen.isOpen⟩
  have hOclosed : IsClosedImmersion O.ι :=
    (AlgebraicGeometry.Scheme.Opens.isClosedImmersion_ι_iff O).mpr hclopen.isClosed
  haveI : IsClosedImmersion O.ι := hOclosed
  haveI : Mono O.ι := ((IsClosedImmersion.iff_isProper_and_mono O.ι).mp hOclosed).2
  haveI : IsProper O.ι := ((IsClosedImmersion.iff_isProper_and_mono O.ι).mp hOclosed).1
  let H : Over V := Over.mk (O.ι ≫ h₀)
  haveI hproperH : IsProper H.hom := by
    change IsProper (O.ι ≫ h₀)
    infer_instance
  let j : H ⟶ B := Over.homMk O.ι rfl
  let ξ : (bihomogeneousHilbertSubfunctor Wv wv M₁ M₂ poly).toFunctor.obj (op H) :=
    ⟨I₀.comap ((Over.pullback wv).map j).left,
      (hilbertFiberCondition_comap_iff Wv wv M₁ M₂ poly n hN B I₀ H j).mpr
        (fun x b c => x.2 b c)⟩
  let F := (bihomogeneousHilbertSubfunctor Wv wv M₁ M₂ poly).toFunctor
  let Φ : ∀ (T : Over V), (T ⟶ H) → F.obj (op T) := fun T f => F.map f.op ξ
  have hΦ_val : ∀ (T : Over V) (f : T ⟶ H),
      (Φ T f).1 = I₀.comap ((Over.pullback wv).map (f ≫ j)).left := by
    intro T f
    change (TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor wv).map f.op
        (I₀.comap ((Over.pullback wv).map j).left) = _
    rw [TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor_map_apply,
      ← Scheme.IdealSheafData.comap_comp]
    congr 1
    have hcomp : ((Over.pullback wv).map f).left ≫ ((Over.pullback wv).map j).left =
        ((Over.pullback wv).map (f ≫ j)).left := by
      rw [← Over.comp_left]
      exact (congrArg Over.Hom.left ((Over.pullback wv).map_comp f j)).symm
    exact hcomp
  have hmap_pull : ∀ {T : Over V} (a : T ⟶ B),
      (I₀.comap ((Over.pullback wv).map a).left).map (graphEmbedding wv i hi T.hom) =
        U.comap (projectiveSpaceOverMap n a.left) := by
    intro T a
    change ((U.comap (graphEmbedding wv i hi B.hom)).comap
        ((Over.pullback wv).map a).left).map (graphEmbedding wv i hi T.hom) =
      U.comap (projectiveSpaceOverMap n a.left)
    have hmlift : ((Over.pullback wv).map a).left =
        pullback.lift (pullback.fst T.hom wv ≫ a.left) (pullback.snd T.hom wv)
          (by rw [Category.assoc, Over.w a, pullback.condition]) :=
      CategoryTheory.Over.pullback_map_left wv T
    have hle : i.ker.comap (projectiveSpaceOverMap n T.hom) ≤
        U.comap (projectiveSpaceOverMap n a.left) := by
      have hcomp : (i.ker.comap (projectiveSpaceOverMap n h₀)).comap
            (projectiveSpaceOverMap n a.left) =
          i.ker.comap (projectiveSpaceOverMap n (a.left ≫ h₀)) := by
        rw [← Scheme.IdealSheafData.comap_comp, projectiveSpaceOverMap_comp]
      rw [show T.hom = a.left ≫ h₀ from (Over.w a).symm, ← hcomp]
      exact Scheme.IdealSheafData.comap_mono (projectiveSpaceOverMap n a.left) hE
    have h1 := comap_graphEmbedding_pullback_map wv i hi a U
    rw [hmlift]
    rw [h1]
    exact map_comap_graphEmbedding wv i hi T.hom
      (U.comap (projectiveSpaceOverMap n a.left)) hle
  have hbij : ∀ (T : Over V), Function.Bijective (Φ T) := by
    intro T
    constructor
    · intro f f' hff'
      set J : (pullback T.hom wv).IdealSheafData := (Φ T f).1 with hJdef
      have hJ : hilbertFiberCondition Wv wv M₁ M₂ poly T J := (Φ T f).2
      have hJf : J = I₀.comap ((Over.pullback wv).map (f ≫ j)).left := hΦ_val T f
      have hJf' : J = I₀.comap ((Over.pullback wv).map (f' ≫ j)).left := by
        have hval' : (Φ T f').1 = J := by
          change (Φ T f').1 = (Φ T f).1
          rw [hff']
        exact hval'.symm.trans (hΦ_val T f')
      let J' : (projectiveSpaceOver n T.left).IdealSheafData :=
        J.map (graphEmbedding wv i hi T.hom)
      have hJ'eq : J' = U.comap (projectiveSpaceOverMap n (f ≫ j).left) := by
        rw [show J' = J.map (graphEmbedding wv i hi T.hom) from rfl, hJf, hmap_pull (f ≫ j)]
      have hJ'eq' : J' = U.comap (projectiveSpaceOverMap n (f' ≫ j).left) := by
        rw [show J' = J.map (graphEmbedding wv i hi T.hom) from rfl, hJf', hmap_pull (f' ≫ j)]
      have hflatJ' : Flat (J'.subschemeι ≫ (projectiveSpaceOver n T.left ↘ T.left)) :=
        (props_map_graphEmbedding_iff wv i hi T.hom J).1.mp hJ.1
      have hlfpJ' : LocallyOfFinitePresentation
          (J'.subschemeι ≫ (projectiveSpaceOver n T.left ↘ T.left)) :=
        (props_map_graphEmbedding_iff wv i hi T.hom J).2.1.mp hJ.2.1
      have hleJ' : i.ker.comap (projectiveSpaceOverMap n T.hom) ≤ J' :=
        le_map_graphEmbedding wv i hi T.hom J
      haveI : Flat (J.subschemeι ≫ pullback.fst T.hom wv) := hJ.1
      haveI : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom wv) := hJ.2.1
      have hmemJ' : familyOfClosedImmersion J'.subschemeι ∈
          Stacks.AlgebraicGeometry.ProjectiveQuot.hilbertFamilies n 1 Q T.left :=
        map_graphEmbedding_mem_hilbertFamilies wv i hi T.hom J M₁ M₂ poly d e hJ
      obtain ⟨w, hw, huniqw⟩ := huniv T.left T.hom J' hflatJ' hlfpJ' hleJ' hmemJ'
      have h1 : ((f ≫ j).left) ≫ h₀ = T.hom ∧
          U.comap (projectiveSpaceOverMap n (f ≫ j).left) = J' :=
        ⟨Over.w (f ≫ j), hJ'eq.symm⟩
      have h2 : ((f' ≫ j).left) ≫ h₀ = T.hom ∧
          U.comap (projectiveSpaceOverMap n (f' ≫ j).left) = J' :=
        ⟨Over.w (f' ≫ j), hJ'eq'.symm⟩
      have hleft : (f ≫ j).left = (f' ≫ j).left :=
        (huniqw _ h1).trans (huniqw _ h2).symm
      have hleft' : f.left ≫ O.ι = f'.left ≫ O.ι := by
        have h2 : f.left ≫ j.left = f'.left ≫ j.left := by
          simpa only [Over.comp_left] using hleft
        change f.left ≫ O.ι = f'.left ≫ O.ι at h2
        exact h2
      have hleft_eq : f.left = f'.left := (cancel_mono O.ι).mp hleft'
      exact Over.OverMorphism.ext hleft_eq
    · rintro ⟨J, hJ⟩
      let J' : (projectiveSpaceOver n T.left).IdealSheafData :=
        J.map (graphEmbedding wv i hi T.hom)
      have hflatJ' : Flat (J'.subschemeι ≫ (projectiveSpaceOver n T.left ↘ T.left)) :=
        (props_map_graphEmbedding_iff wv i hi T.hom J).1.mp hJ.1
      have hlfpJ' : LocallyOfFinitePresentation
          (J'.subschemeι ≫ (projectiveSpaceOver n T.left ↘ T.left)) :=
        (props_map_graphEmbedding_iff wv i hi T.hom J).2.1.mp hJ.2.1
      have hleJ' : i.ker.comap (projectiveSpaceOverMap n T.hom) ≤ J' :=
        le_map_graphEmbedding wv i hi T.hom J
      haveI : Flat (J.subschemeι ≫ pullback.fst T.hom wv) := hJ.1
      haveI : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom wv) := hJ.2.1
      have hmemJ' : familyOfClosedImmersion J'.subschemeι ∈
          Stacks.AlgebraicGeometry.ProjectiveQuot.hilbertFamilies n 1 Q T.left :=
        map_graphEmbedding_mem_hilbertFamilies wv i hi T.hom J M₁ M₂ poly d e hJ
      obtain ⟨a₀, ha₀, -⟩ := huniv T.left T.hom J' hflatJ' hlfpJ' hleJ' hmemJ'
      let a : T ⟶ B := Over.homMk a₀ ha₀.1
      haveI : IsClosedImmersion (graphEmbedding wv i hi T.hom) :=
        isClosedImmersion_graphEmbedding wv i hi T.hom
      have hIa : I₀.comap ((Over.pullback wv).map a).left = J := by
        change (U.comap (graphEmbedding wv i hi B.hom)).comap
            ((Over.pullback wv).map a).left = J
        have hmlift : ((Over.pullback wv).map a).left =
            pullback.lift (pullback.fst T.hom wv ≫ a.left) (pullback.snd T.hom wv)
              (by rw [Category.assoc, Over.w a, pullback.condition]) :=
          CategoryTheory.Over.pullback_map_left wv T
        rw [hmlift]
        rw [comap_graphEmbedding_pullback_map wv i hi a U]
        have haleft : a.left = a₀ := rfl
        rw [haleft, ha₀.2]
        exact comap_map_of_isClosedImmersion J (graphEmbedding wv i hi T.hom)
      have hcond : hilbertFiberCondition Wv wv M₁ M₂ poly T
          (I₀.comap ((Over.pullback wv).map a).left) := by
        rwa [hIa]
      have hval :=
        (hilbertFiberCondition_comap_iff Wv wv M₁ M₂ poly n hN B I₀ T a).mp hcond
      have hrange : Set.range a₀ ⊆ Set.range O.ι := by
        rintro y ⟨t, rfl⟩
        rw [Scheme.Opens.range_ι]
        intro b c
        have h := hval t b c
        have haleft : Over.Hom.left a = a₀ := rfl
        rw [haleft] at h
        exact h
      let f₀ : T.left ⟶ O := IsOpenImmersion.lift O.ι a₀ hrange
      have hf₀ : f₀ ≫ O.ι = a₀ := IsOpenImmersion.lift_fac O.ι a₀ hrange
      let f : T ⟶ H := Over.homMk f₀ (by
        change f₀ ≫ (O.ι ≫ h₀) = T.hom
        rw [← Category.assoc, hf₀, ha₀.1])
      have hfj : f ≫ j = a := Over.OverMorphism.ext (by
        rw [Over.comp_left]
        change f₀ ≫ O.ι = a₀
        exact hf₀)
      refine ⟨f, ?_⟩
      apply Subtype.ext
      rw [hΦ_val T f, hfj]
      exact hIa
  refine ⟨H, hproperH, ⟨?_⟩⟩
  refine { homEquiv := ?_, homEquiv_comp := ?_ }
  · intro T
    exact Equiv.ofBijective (Φ T) (hbij T)
  · intro T T' f g
    change Φ T (f ≫ g) = F.map f.op (Φ T' g)
    simp only [Φ, op_comp, Functor.map_comp]
    exact types_comp_apply (F.map g.op) (F.map f.op) ξ

end HodgeAtoms.BihomogeneousHilbert
