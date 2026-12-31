module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FundamentalClassGenerator
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_standard_cross
import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
  CartesianMonoidalCategory TauCeti Module
open scoped Simplicial

namespace HodgeAtoms

/-- The standard real local class in Tau Ceti's rational relative homology is the class of the
standard simplex. -/
private theorem capLoc_realClass (n : ℕ) :
    (relativeHomologyTauCetiIso ℚ (puncturedPair ℝ (n + 1)) (n + 1)).hom
        (standardLocalClass ℚ (n + 1)) =
      ((puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℚ ℚ) (standardSingularSimplex (n + 1))
        (standardSingularSimplex_faces_avoid_origin n)).hom (1 : ℚ) := by
  let B : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let PR : TopPair.{0} := puncturedPair ℝ (n + 1)
  have hσR := standardSingularSimplex_faces_avoid_origin n
  have htR : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj PR.fst).δ i (standardSingularSimplex (n + 1)) =
        (TopCat.toSSet.map PR.map).app _ (standardFaceSimplex n i) := by
    intro i
    apply (PR.fst.toSSetObjEquiv _).injective
    ext t
    rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_toSSet_map_app]
    simp only [standardSingularSimplex, standardFaceSimplex, standardFaceMap,
      ContinuousMap.comp_apply]
    rfl
  have hrhs :
      standardLocalCycle ℚ (n + 1) ≫ (standardLocalRelativeChainComplex ℚ (n + 1)).homologyπ (n + 1) ≫
          (relativeHomologyTauCetiIso ℚ PR (n + 1)).hom =
        PR.relClass B (standardSingularSimplex (n + 1)) hσR := by
    rw [TopPair.relClass_eq PR B _ hσR (standardFaceSimplex n) htR]
    erw [SSetPair.relClass_def]
    let cocIso : (standardLocalRelativeChainComplex ℚ (n + 1)) ≅
        (TopPair.toSSetPair.obj PR).chainComplex B :=
      Limits.IsColimit.coconePointUniqueUpToIso
        (Limits.cokernelIsCokernel
          (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
        (PR.isColimitCokernelCoforkSingularChainComplex B)
    have hiso_eq : (relativeHomologyTauCetiIso ℚ PR (n + 1)).hom =
        HomologicalComplex.homologyMap cocIso.hom (n + 1) := rfl
    rw [hiso_eq, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    dsimp only [standardLocalCycle]
    rw [HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 2
    · have hcoc : relativeChainProjection ℚ PR ≫ cocIso.hom =
          (TopPair.toSSetPair.obj PR).chainComplexπ B :=
        Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
          (Limits.cokernelIsCokernel
            (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
          (PR.isColimitCokernelCoforkSingularChainComplex B)
          Limits.WalkingParallelPair.one
      have hcoc_f := congrArg (fun φ => φ.f (n + 1)) hcoc
      dsimp only [standardLocalChain, standardLocalProjection]
      rw [Category.assoc]
      exact congrArg (standardAmbientSimplexChain ℚ (n + 1) ≫ ·) hcoc_f
    · simp
  exact ConcreteCategory.congr_hom hrhs 1

/-- The standard real local class in dimension zero is the class of the point. -/
private theorem capLoc_realPoint :
    (relativeHomologyTauCetiIso ℚ (puncturedPair ℝ 0) 0).hom (standardLocalClass ℚ 0) =
      (singularHomology₀Section (ModuleCat.of ℚ ℚ) (X := TopCat.of (Fin 0 → ℝ)) 0 ≫
        (TopPair.ofSubset (X := TopCat.of (Fin 0 → ℝ)) ({0}ᶜ)).singularHomologyπ
          (ModuleCat.of ℚ ℚ) 0).hom (1 : ℚ) := by
  let B : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let PR : TopPair.{0} := puncturedPair ℝ 0
  have hpt : TopCat.toSSetObj₀Equiv.symm (show (PR.fst : TopCat) from (0 : Fin 0 → ℝ)) =
      standardSingularSimplex 0 := by
    apply (PR.fst.toSSetObjEquiv _).injective
    ext t
    exact Subsingleton.elim (α := Fin 0 → ℝ) _ _
  have hrhs :
      standardLocalCycle ℚ 0 ≫ (standardLocalRelativeChainComplex ℚ 0).homologyπ 0 ≫
          (relativeHomologyTauCetiIso ℚ PR 0).hom =
        SSet.ιHomology₀ B (standardSingularSimplex 0) ≫ PR.singularHomologyπ B 0 := by
    let cocIso : (standardLocalRelativeChainComplex ℚ 0) ≅
        (TopPair.toSSetPair.obj PR).chainComplex B :=
      Limits.IsColimit.coconePointUniqueUpToIso
        (Limits.cokernelIsCokernel
          (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
        (PR.isColimitCokernelCoforkSingularChainComplex B)
    have hiso_eq : (relativeHomologyTauCetiIso ℚ PR 0).hom =
        HomologicalComplex.homologyMap cocIso.hom 0 := rfl
    have hcoc : relativeChainProjection ℚ PR ≫ cocIso.hom =
        (TopPair.toSSetPair.obj PR).chainComplexπ B :=
      Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
        (Limits.cokernelIsCokernel
          (SSet.chainComplexMap (TopPair.toSSetPair.obj PR).hom B))
        (PR.isColimitCokernelCoforkSingularChainComplex B)
        Limits.WalkingParallelPair.one
    have hπ : PR.singularHomologyπ B 0 =
        HomologicalComplex.homologyMap ((TopPair.toSSetPair.obj PR).chainComplexπ B) 0 := rfl
    have hR : SSet.ιHomology₀ B (standardSingularSimplex 0) ≫ PR.singularHomologyπ B 0 =
        (((TopPair.toSSetPair.obj PR).right.chainComplex B).liftCycles
          ((TopCat.toSSet.obj PR.fst).ιChainComplex (standardSingularSimplex 0)) 0 (by simp)
            (by simp; rfl) ≫
          HomologicalComplex.cyclesMap ((TopPair.toSSetPair.obj PR).chainComplexπ B) 0) ≫
          ((TopPair.toSSetPair.obj PR).chainComplex B).homologyπ 0 := by
      rw [SSet.ιHomology₀_def, hπ]
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg _ (HomologicalComplex.homologyπ_naturality _ _)
    rw [hR, hiso_eq, HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    dsimp only [standardLocalCycle]
    erw [HomologicalComplex.liftCycles_comp_cyclesMap,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    congr 2
    have hcoc_f := congrArg (fun φ => φ.f 0) hcoc
    dsimp only [standardLocalChain, standardLocalProjection]
    rw [Category.assoc]
    exact congrArg (standardAmbientSimplexChain ℚ 0 ≫ ·) hcoc_f
    first | rfl | simp
  have hsec : singularHomology₀Section B (X := PR.fst) (show (PR.fst : TopCat) from (0 : Fin 0 → ℝ)) =
      SSet.ιHomology₀ B (standardSingularSimplex 0) := by
    rw [singularHomology₀Section_def, hpt]
  rw [← hsec] at hrhs
  exact ConcreteCategory.congr_hom hrhs 1

/-- The two unitors of the unit cancel. -/
private theorem capLoc_unitor :
    ((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫
        𝟙_ (ModuleCat.{0} ℚ) ◁ 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, MonoidalCategory.unitors_equal,
    Iso.inv_hom_id]

/-- Changing coefficients there and back around three maps of pairs that compose to the
identity gives the identity. -/
private theorem capLoc_pointAlg {P Q R : TopPair.{0}} {R₀ R₁ : ModuleCat.{0} ℚ} (f : P ⟶ Q)
    (g : Q ⟶ R) (k : R ⟶ P) (φ : R₀ ⟶ R₁) (ψ : R₁ ⟶ R₀) (hφψ : φ ≫ ψ = 𝟙 R₀)
    (h : f ≫ g ≫ k = 𝟙 P) (n : ℕ) :
    TopPair.singularHomologyCoefficientMap φ P n ≫ TopPair.singularHomologyMap f R₁ n ≫
      TopPair.singularHomologyMap g R₁ n ≫ TopPair.singularHomologyCoefficientMap ψ R n ≫
        TopPair.singularHomologyMap k R₀ n = 𝟙 _ := by
  rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    ← TopPair.singularHomologyCoefficientMap_comp_assoc, hφψ,
    TopPair.singularHomologyCoefficientMap_id, Category.id_comp,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, h,
    TopPair.singularHomologyMap_id]

/-- The cross product with the standard class of a point, followed by the projection, is the
identity. -/
private theorem capLoc_crossPoint (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (y : Y) (p : ℕ)
    (K : X ⊗ Y ⟶ X) (hK : lift (𝟙 X) (TopCat.ofHom (ContinuousMap.const X y)) ≫ K = 𝟙 X)
    (hmaps : Set.MapsTo K (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) A)
    (x : ((TopPair.ofSubset A).singularHomology (ModuleCat.of ℚ ℚ) p : ModuleCat.{0} ℚ)) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap K hmaps) (ModuleCat.of ℚ ℚ) p).hom
      ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ p).hom
        ((TopCat.singularHomologyCrossRelPair X Y A B (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)
            p 0 p (add_zero p)).hom
          (x ⊗ₜ ((singularHomology₀Section (ModuleCat.of ℚ ℚ) y ≫
            (TopPair.ofSubset B).singularHomologyπ (ModuleCat.of ℚ ℚ) 0).hom (1 : ℚ))))) = x := by
  let 𝔸 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hpair : TopPair.ofSubsetMap (lift (𝟙 X) (TopCat.ofHom (ContinuousMap.const X y)))
        (B := A) (B' := fst X Y ⁻¹' A) (fun _ h ↦ h) ≫
      TopPair.ofSubsetMap (𝟙 (X ⊗ Y)) (B := fst X Y ⁻¹' A)
        (B' := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (fun _ h ↦ Or.inl h) ≫
      TopPair.ofSubsetMap K hmaps = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      Category.id_comp]
    exact hK
  have hmor : (ρ_ ((TopPair.ofSubset A).singularHomology 𝔸 p)).inv ≫
      ((TopPair.ofSubset A).singularHomology 𝔸 p ◁
        (singularHomology₀Section 𝔸 y ≫ (TopPair.ofSubset B).singularHomologyπ 𝔸 0)) ≫
      TopCat.singularHomologyCrossRelPair X Y A B 𝔸 𝔸 p 0 p (add_zero p) ≫
      TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ p ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap K hmaps) 𝔸 p = 𝟙 _ := by
    have h1 : ((TopPair.ofSubset A).singularHomology 𝔸 p ◁
          (singularHomology₀Section 𝔸 y ≫ (TopPair.ofSubset B).singularHomologyπ 𝔸 0)) ≫
        TopCat.singularHomologyCrossRelPair X Y A B 𝔸 𝔸 p 0 p (add_zero p) =
        ((TopPair.ofSubset A).singularHomology 𝔸 p ◁
          (𝟙 𝔸 ≫ singularHomology₀Section 𝔸 y)) ≫
          TopCat.singularHomologyCrossRel X Y A 𝔸 𝔸 p 0 p (add_zero p) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (X ⊗ Y)) (B := fst X Y ⁻¹' A)
            (B' := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (fun _ h ↦ Or.inl h)) (𝔸 ⊗ 𝔸) p := by
      erw [TopCat.singularHomologyCrossRel_comp_singularHomologyMap X Y A B 𝔸 𝔸 p 0 p
        (add_zero p)]
      rw [TopCat.singularHomologyCrossRelPair_def, Category.id_comp]
      erw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have h2 := TopCat.singularHomology₀Section_singularHomologyCrossRel X Y A 𝔸 𝔸 p y (𝟙 𝔸)
    rw [reassoc_of% h1]
    erw [reassoc_of% h2]
    exact capLoc_pointAlg _ _ _ _ _ capLoc_unitor hpair p
  exact ConcreteCategory.congr_hom hmor x

/-- The cross product of the standard real classes, read by joining the coordinates, is the
standard real class. The second factor may be a point. -/
private theorem capLoc_realCross (a d₂ d₃ : ℕ) (h : (a + 1) + d₂ = d₃)
    (K : TopCat.of (Fin (a + 1) → ℝ) ⊗ TopCat.of (Fin d₂ → ℝ) ⟶ TopCat.of (Fin d₃ → ℝ))
    (hK : ∀ w i, (K w : Fin d₃ → ℝ) i =
      Sum.elim (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin d₂ → ℝ)) w)
        (snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin d₂ → ℝ)) w)
        (finSumFinEquiv.symm (Fin.cast h.symm i)))
    (hmaps : Set.MapsTo K
      (fst (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin d₂ → ℝ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin d₂ → ℝ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin d₃ → ℝ))) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap K hmaps) (ModuleCat.of ℚ ℚ) d₃).hom
      ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ d₃).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin (a + 1) → ℝ))
            (TopCat.of (Fin d₂ → ℝ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (a + 1) d₂ d₃ h).hom
          (((relativeHomologyTauCetiIso ℚ (puncturedPair ℝ (a + 1)) (a + 1)).hom
              (standardLocalClass ℚ (a + 1))) ⊗ₜ
            ((relativeHomologyTauCetiIso ℚ (puncturedPair ℝ d₂) d₂).hom
              (standardLocalClass ℚ d₂))))) =
      (relativeHomologyTauCetiIso ℚ (puncturedPair ℝ d₃) d₃).hom (standardLocalClass ℚ d₃) := by
  cases d₂ with
  | succ b =>
    obtain rfl : d₃ = a + b + 1 + 1 := by omega
    rw [capLoc_realClass a, capLoc_realClass b, capLoc_realClass (a + b + 1)]
    exact capLocalization_standardCross a b h K hK hmaps
  | zero =>
    obtain rfl : d₃ = a + 1 := by omega
    have hfst : ∀ (v : Fin (a + 1) → ℝ) (i : Fin (a + 1)),
        (K (lift (𝟙 (TopCat.of (Fin (a + 1) → ℝ)))
          (TopCat.ofHom (ContinuousMap.const _ (0 : Fin 0 → ℝ))) v) : Fin (a + 1) → ℝ) i = v i := by
      intro v i
      rw [hK]
      have hi : Fin.cast h.symm i = Fin.castAdd 0 i := by
        ext
        simp
      rw [hi, finSumFinEquiv_symm_apply_castAdd]
      rfl
    have hsec : lift (𝟙 (TopCat.of (Fin (a + 1) → ℝ)))
        (TopCat.ofHom (ContinuousMap.const _ (0 : Fin 0 → ℝ))) ≫ K = 𝟙 _ := by
      ext v i
      exact hfst v i
    rw [show (relativeHomologyTauCetiIso ℚ (puncturedPair ℝ 0) 0).hom (standardLocalClass ℚ 0) = _
      from capLoc_realPoint]
    exact capLoc_crossPoint (TopCat.of (Fin (a + 1) → ℝ)) (TopCat.of (Fin 0 → ℝ)) ({0}ᶜ)
      ({0}ᶜ) (0 : Fin 0 → ℝ) (a + 1) K hsec hmaps _

/-- The `i`-th real coordinate of a complex vector. -/
private theorem capLoc_coord (n : ℕ) (z : Fin n → ℂ) (i : Fin (n * 2)) :
    complexRealHomeomorph n z i = ![(z i.divNat).re, (z i.divNat).im] i.modNat := by
  change Complex.basisOneI.repr (z i.divNat) i.modNat = _
  rw [Complex.coe_basisOneI_repr]

/-- Putting the coordinate of `ℂ` first is joining the real coordinates. -/
private theorem capLoc_coord_cons (k : ℕ) (h : 1 * 2 + k * 2 = (k + 1) * 2) (z : Fin 1 → ℂ)
    (t : Fin k → ℂ) (i : Fin ((k + 1) * 2)) :
    complexRealHomeomorph (k + 1) (Fin.cons (z 0) t) i =
      Sum.elim (complexRealHomeomorph 1 z) (complexRealHomeomorph k t)
        (finSumFinEquiv.symm (Fin.cast h.symm i)) := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin (1 * 2 + k * 2), Fin.cast h j = i :=
    ⟨Fin.cast h.symm i, by ext; rfl⟩
  have hj : Fin.cast h.symm (Fin.cast h j) = j := by ext; rfl
  rw [hj]
  induction j using Fin.addCases with
  | left l =>
    have hd : (Fin.cast h (Fin.castAdd (k * 2) l)).divNat = 0 := by
      ext
      have := l.isLt
      simp [Fin.coe_divNat]
      omega
    have hm : (Fin.cast h (Fin.castAdd (k * 2) l)).modNat = l.modNat := by
      ext
      simp [Fin.coe_modNat]
    have hl : l.divNat = 0 := Subsingleton.elim _ _
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, capLoc_coord, capLoc_coord, hd, hm, hl,
      Fin.cons_zero]
  | right r =>
    have hd : (Fin.cast h (Fin.natAdd (1 * 2) r)).divNat = r.divNat.succ := by
      ext
      simp [Fin.coe_divNat]
    have hm : (Fin.cast h (Fin.natAdd (1 * 2) r)).modNat = r.modNat := by
      ext
      simp [Fin.coe_modNat]
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, capLoc_coord, capLoc_coord, hd, hm,
      Fin.cons_succ]

/-- The cross product of the standard complex classes of `ℂ` and `ℂ^k`, read in `ℂ^{k+1}` by
putting the coordinate of `ℂ` first, is the standard complex class. -/
@[blueprint "HodgeAtoms.capLocalization_complexCross"]
theorem capLocalization_complexCross (k : ℕ) (h : 1 * 2 + k * 2 = (k + 1) * 2)
    (κ : TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ) ⟶ TopCat.of (Fin (k + 1) → ℂ))
    (hκ : ∀ w, (κ w : Fin (k + 1) → ℂ) =
      Fin.cons ((fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w : Fin 1 → ℂ) 0)
        (snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w))
    (hmaps : Set.MapsTo κ
      (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin (k + 1) → ℂ))) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap κ hmaps) (ModuleCat.of ℚ ℚ)
        ((k + 1) * 2)).hom
      ((TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ ((k + 1) * 2)).hom
        ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin 1 → ℂ))
            (TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (1 * 2) (k * 2) ((k + 1) * 2) h).hom
          (((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) (1 * 2)).hom
              (standardComplexLocalClassMul 1)) ⊗ₜ
            ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ k) (k * 2)).hom
              (standardComplexLocalClassMul k))))) =
      (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ (k + 1)) ((k + 1) * 2)).hom
        (standardComplexLocalClassMul (k + 1)) := by
  let 𝔸 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  -- the standard complex class is the image of the standard real class
  have hT : ∀ p : ℕ,
      (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (p * 2)).hom
          (standardComplexLocalClassMul p) =
        (TopPair.singularHomologyMap (standardComplexRealPairIso p).inv 𝔸 (p * 2)).hom
          ((relativeHomologyTauCetiIso ℚ (puncturedPair ℝ (p * 2)) (p * 2)).hom
            (standardLocalClass ℚ (p * 2))) := by
    intro p
    exact ConcreteCategory.congr_hom
      (relativeHomologyTauCetiIso_naturality ℚ (standardComplexRealPairIso p).inv (p * 2))
      (standardLocalClass ℚ (p * 2))
  have hm : ∀ p : ℕ, Set.MapsTo (TopCat.ofHom
      ⟨(complexRealHomeomorph p).symm, (complexRealHomeomorph p).symm.continuous⟩) ({0}ᶜ) ({0}ᶜ) := by
    intro p v hv h0
    apply hv
    have h1 := congrArg (Complex.piCoordCLE p) h0
    rw [map_zero] at h1
    exact ((complexRealHomeomorph p).apply_symm_apply v).symm.trans h1
  have he : ∀ p : ℕ, (standardComplexRealPairIso p).inv =
      TopPair.ofSubsetMap (TopCat.ofHom
        ⟨(complexRealHomeomorph p).symm, (complexRealHomeomorph p).symm.continuous⟩) (hm p) := by
    intro p
    apply TopPair.hom_ext_of_fst
    rw [TopPair.ofSubsetMap_fst]
    rfl
  let a : TopCat.of (Fin (1 * 2) → ℝ) ⟶ TopCat.of (Fin 1 → ℂ) := TopCat.ofHom
    ⟨(complexRealHomeomorph 1).symm, (complexRealHomeomorph 1).symm.continuous⟩
  let b : TopCat.of (Fin (k * 2) → ℝ) ⟶ TopCat.of (Fin k → ℂ) := TopCat.ofHom
    ⟨(complexRealHomeomorph k).symm, (complexRealHomeomorph k).symm.continuous⟩
  let c : TopCat.of (Fin (k + 1) → ℂ) ⟶ TopCat.of (Fin ((k + 1) * 2) → ℝ) := TopCat.ofHom
    ⟨complexRealHomeomorph (k + 1), (complexRealHomeomorph (k + 1)).continuous⟩
  let K : TopCat.of (Fin (1 * 2) → ℝ) ⊗ TopCat.of (Fin (k * 2) → ℝ) ⟶
      TopCat.of (Fin ((k + 1) * 2) → ℝ) := (a ⊗ₘ b) ≫ κ ≫ c
  have hK : ∀ w i, (K w : Fin ((k + 1) * 2) → ℝ) i =
      Sum.elim (fst (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) w)
        (snd (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) w)
        (finSumFinEquiv.symm (Fin.cast h.symm i)) := by
    intro w i
    have h1 : fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ((a ⊗ₘ b) w) =
        a (fst (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) w) :=
      ConcreteCategory.congr_hom (tensorHom_fst a b) w
    have h2 : snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ((a ⊗ₘ b) w) =
        b (snd (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) w) :=
      ConcreteCategory.congr_hom (tensorHom_snd a b) w
    change complexRealHomeomorph (k + 1) (κ ((a ⊗ₘ b) w)) i = _
    rw [hκ, h1, h2, capLoc_coord_cons k h]
    change Sum.elim (complexRealHomeomorph 1 ((complexRealHomeomorph 1).symm _))
      (complexRealHomeomorph k ((complexRealHomeomorph k).symm _)) _ = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hab := TopCat.mapsTo_tensorHom_preimage_union a b (hm 1) (hm k)
  have hKm : Set.MapsTo K
      (fst (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) ⁻¹' ({0}ᶜ : Set _) ∪
        snd (TopCat.of (Fin (1 * 2) → ℝ)) (TopCat.of (Fin (k * 2) → ℝ)) ⁻¹' ({0}ᶜ : Set _))
      ({0}ᶜ : Set (Fin ((k + 1) * 2) → ℝ)) := by
    intro w hw h0
    apply hmaps (hab hw)
    apply (complexRealHomeomorph (k + 1)).injective
    exact h0.trans (map_zero (Complex.piCoordCLE (k + 1))).symm
  have hcomp : TopPair.ofSubsetMap (a ⊗ₘ b) hab ≫ TopPair.ofSubsetMap κ hmaps =
      TopPair.ofSubsetMap K hKm ≫ (standardComplexRealPairIso (k + 1)).inv := by
    rw [he]
    apply TopPair.hom_ext_of_fst
    simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
    ext w : 1
    exact ((complexRealHomeomorph (k + 1)).symm_apply_apply (κ ((a ⊗ₘ b) w))).symm
  have hreal := capLoc_realCross 1 (k * 2) ((k + 1) * 2) h K hK hKm
  have hnat := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCrossRelPair_naturality (TopCat.of (Fin (1 * 2) → ℝ))
      (TopCat.of (Fin (k * 2) → ℝ)) ({0}ᶜ) ({0}ᶜ) 𝔸 𝔸 (1 * 2) (k * 2) ((k + 1) * 2) h
      a (hm 1) b (hm k))
    (((relativeHomologyTauCetiIso ℚ (puncturedPair ℝ (1 * 2)) (1 * 2)).hom
        (standardLocalClass ℚ (1 * 2))) ⊗ₜ[ℚ]
      ((relativeHomologyTauCetiIso ℚ (puncturedPair ℝ (k * 2)) (k * 2)).hom
        (standardLocalClass ℚ (k * 2))))
  rw [hT 1, hT k, hT (k + 1), he 1, he k]
  refine (congrArg (fun z => (TopPair.singularHomologyMap (TopPair.ofSubsetMap κ hmaps) 𝔸
    ((k + 1) * 2)).hom ((TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ ((k + 1) * 2)).hom
      z)) hnat).trans ?_
  have hcoef : TopPair.singularHomologyMap (TopPair.ofSubsetMap (a ⊗ₘ b) hab) (𝔸 ⊗ 𝔸)
        ((k + 1) * 2) ≫
      TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ ((k + 1) * 2) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap κ hmaps) 𝔸 ((k + 1) * 2) =
      TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ ((k + 1) * 2) ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap K hKm) 𝔸 ((k + 1) * 2) ≫
      TopPair.singularHomologyMap (standardComplexRealPairIso (k + 1)).inv 𝔸 ((k + 1) * 2) := by
    rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      ← TopPair.singularHomologyMap_comp, hcomp, TopPair.singularHomologyMap_comp]
  refine (ConcreteCategory.congr_hom hcoef _).trans ?_
  exact congrArg (fun z => (TopPair.singularHomologyMap (standardComplexRealPairIso (k + 1)).inv
    𝔸 ((k + 1) * 2)).hom z) hreal

end HodgeAtoms
