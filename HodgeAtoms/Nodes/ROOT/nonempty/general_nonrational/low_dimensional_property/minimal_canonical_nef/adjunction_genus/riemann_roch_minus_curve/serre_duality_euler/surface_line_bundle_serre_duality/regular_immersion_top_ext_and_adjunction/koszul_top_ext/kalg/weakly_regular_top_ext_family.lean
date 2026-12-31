module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_free_resolution
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RingTheory.Regular.Cotangent
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import TauCeti.CategoryTheory.Abelian.Projective.Ext
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

public section

namespace HodgeAtoms

universe u

open CategoryTheory
open scoped TensorProduct

/-- For two sequences generating the same ideal as `f`, there is a Koszul comparison
lifting the identity of the quotient: a linear endomorphism of `A^c` intertwining the two
dot-product forms, and the quotient map along the equal generated ideals, compatible in degree
zero with the Koszul degree-zero augmentations along `exteriorPower.map`. -/
private theorem koszulComparisonOfWeaklyRegularGenerators
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (h h' : Fin c → A)
    (hI : Ideal.ofList (List.ofFn h) = Ideal.ofList (List.ofFn f))
    (hI' : Ideal.ofList (List.ofFn h') = Ideal.ofList (List.ofFn f)) :
    let E := Fin c → A
    ∃ (u : E →ₗ[A] E)
      (heq : (dotProductEquiv A (Fin c) h').comp u = dotProductEquiv A (Fin c) h)
      (q : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) →ₗ[A]
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h')))),
      (∀ a, q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a) ∧
      (∀ x : ExteriorAlgebra.exteriorPower A 0 E,
        q (koszulDegreeZeroAugmentation A E (Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))
            x) =
          koszulDegreeZeroAugmentation A E (Ideal.span (Set.range (dotProductEquiv A (Fin c) h')))
            (exteriorPower.map (R := A) (M := E) (N := E) 0 u x)) := by
  let E := Fin c → A
  let φ : Module.Dual A E := dotProductEquiv A (Fin c) h
  let ψ : Module.Dual A E := dotProductEquiv A (Fin c) h'
  have hspan : Ideal.span (Set.range φ) = Ideal.span (Set.range ψ) := by
    calc Ideal.span (Set.range φ)
        = Ideal.ofList (List.ofFn h) := koszulSequenceIdeal_eq_functionalRange (A := A) h
      _ = Ideal.ofList (List.ofFn f) := hI
      _ = Ideal.ofList (List.ofFn h') := hI'.symm
      _ = Ideal.span (Set.range ψ) := (koszulSequenceIdeal_eq_functionalRange (A := A) h').symm
  have hIdeals : Ideal.ofList (List.ofFn h) = Ideal.ofList (List.ofFn h') := by
    rw [hI, hI']
  have hmem (j : Fin c) : h j ∈ Ideal.span (Set.range h') := by
    have hj : h j ∈ Ideal.ofList (List.ofFn h) := by
      apply Ideal.subset_span
      change h j ∈ List.ofFn h
      rw [List.mem_ofFn']
      exact ⟨j, rfl⟩
    rw [hIdeals] at hj
    simpa [Ideal.ofList, Set.range, List.mem_ofFn'] using hj
  choose M hM using fun j => (Ideal.mem_span_range_iff_exists_fun.mp (hmem j))
  let u : E →ₗ[A] E := (Pi.basisFun A (Fin c)).constr A M
  have heq : ψ.comp u = φ := by
    apply (Pi.basisFun A (Fin c)).ext
    intro j
    have hu : u ((Pi.basisFun A (Fin c)) j) = M j :=
      Module.Basis.constr_basis (Pi.basisFun A (Fin c)) A M j
    change ψ (u ((Pi.basisFun A (Fin c)) j)) = φ ((Pi.basisFun A (Fin c)) j)
    rw [hu]
    have hψ : ψ (M j) = ∑ i : Fin c, h' i * M j i := by
      change ((dotProductEquiv A (Fin c)) h') (M j) = ∑ i, h' i * M j i
      rw [dotProductEquiv_apply_apply]
      rfl
    have hφ : φ ((Pi.basisFun A (Fin c)) j) = h j := by
      dsimp [φ]
      rw [Pi.basisFun_apply, dotProductEquiv_apply_apply]
      simp [dotProduct, Pi.single_apply]
    have hcomm : ∑ i : Fin c, h' i * M j i = ∑ i : Fin c, M j i * h' i := by
      congr 1; ext i; ring
    rw [hψ, hφ, hcomm, hM j]
  let qEquiv :=
    Submodule.quotEquivOfEq (Ideal.span (Set.range φ)) (Ideal.span (Set.range ψ)) hspan
  let q : (A ⧸ Ideal.span (Set.range φ)) →ₗ[A] (A ⧸ Ideal.span (Set.range ψ)) :=
    qEquiv.toLinearMap
  refine ⟨u, heq, q, ?_, ?_⟩
  · intro a
    exact Submodule.quotEquivOfEq_mk (p := Ideal.span (Set.range φ))
      (p' := Ideal.span (Set.range ψ)) hspan a
  · intro x
    have hq : ∀ a, q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := fun a =>
      Submodule.quotEquivOfEq_mk (p := Ideal.span (Set.range φ))
        (p' := Ideal.span (Set.range ψ)) hspan a
    have hL :
        koszulDegreeZeroAugmentation A E (Ideal.span (Set.range φ)) x =
          Ideal.Quotient.mk _ (ExteriorAlgebra.algebraMapInv (x : ExteriorAlgebra A E)) := by
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have hR :
        koszulDegreeZeroAugmentation A E (Ideal.span (Set.range ψ))
            (exteriorPower.map (R := A) (M := E) (N := E) 0 u x) =
          Ideal.Quotient.mk _
            (ExteriorAlgebra.algebraMapInv
              ((exteriorPower.map (R := A) (M := E) (N := E) 0 u x : ExteriorAlgebra A E))) := by
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have hcoe :
        (exteriorPower.map (R := A) (M := E) (N := E) 0 u x : ExteriorAlgebra A E) =
          ExteriorAlgebra.map u (x : ExteriorAlgebra A E) :=
      exteriorPower.coe_map (R := A) (M := E) (N := E) (n := 0) u x
    have hinv :
        ExteriorAlgebra.algebraMapInv
            ((exteriorPower.map (R := A) (M := E) (N := E) 0 u x : ExteriorAlgebra A E)) =
          ExteriorAlgebra.algebraMapInv (x : ExteriorAlgebra A E) := by
      rw [hcoe, ExteriorAlgebra.algebraMapInv_map]
    rw [hL, hR, hinv]
    exact hq _

/-- The Koszul comparison field for a sequence `f`: for two sequences `h` and `h'` generating
the same ideal as `f`, there is a Koszul comparison lifting
the identity of the quotient, compatible in degree zero with the Koszul augmentation chain
maps along the induced chain map. -/
private theorem koszulComparisonAugmentationOfWeaklyRegularGenerators
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (h h' : Fin c → A)
    (hI : Ideal.ofList (List.ofFn h) = Ideal.ofList (List.ofFn f))
    (hI' : Ideal.ofList (List.ofFn h') = Ideal.ofList (List.ofFn f)) :
    let E := Fin c → A
    ∃ (u : E →ₗ[A] E)
      (heq : (dotProductEquiv A (Fin c) h').comp u = dotProductEquiv A (Fin c) h)
      (q : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) →ₗ[A]
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h')))),
      (∀ a, q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a) ∧
      (∀ x : ExteriorAlgebra.exteriorPower A 0 E,
        q (ULift.down
            (((koszulAugmentationChainMap A E (dotProductEquiv A (Fin c) h)).f 0) x)) =
          ULift.down
            (((koszulAugmentationChainMap A E (dotProductEquiv A (Fin c) h')).f 0)
              (((TauCeti.koszulComplex.map u heq).f 0) x))) := by
  obtain ⟨u, heq, q, hq, haug⟩ :=
    koszulComparisonOfWeaklyRegularGenerators f h h' hI hI'
  refine ⟨u, heq, q, hq, fun x => ?_⟩
  have hmap : (((TauCeti.koszulComplex.map u heq).f 0) x) =
      exteriorPower.map 0 u x := by
    rw [TauCeti.koszulComplex.map_f]
    rfl
  have hR : ULift.down
        (((koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h')).f 0)
          (((TauCeti.koszulComplex.map u heq).f 0) x)) =
      koszulDegreeZeroAugmentation A (Fin c → A)
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) h')))
        (exteriorPower.map 0 u x) := by
    rw [hmap]
    exact koszulAugmentationChainMap_f_zero_down_apply A _ _ _
  rw [koszulAugmentationChainMap_f_zero_down_apply, hR]
  exact haug x

/-- The Koszul complex of a weakly regular sequence, augmented to the quotient by the
ideal generated by its associated linear functional, is a projective resolution of that
quotient, with the Koszul complex itself as the resolution complex. -/
private theorem koszulProjectiveResolutionOfWeaklyRegular
    {A : Type u} [CommRing A] {c : ℕ} (h : Fin c → A)
    (hh : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h)) :
    ∃ res : ProjectiveResolution
        (ModuleCat.of A (ULift.{u} (A ⧸
          Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))),
      ∃ isoK : res.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h),
        res.π = isoK.hom ≫ koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) h) := by
  classical
  obtain ⟨hFree, -, hExact, ⟨e0, he0⟩, hSurj, -⟩ := weakly_regular_free_resolution h hh
  let φ : Module.Dual A (Fin c → A) := dotProductEquiv A (Fin c) h
  let K : ChainComplex (ModuleCat.{u} A) ℕ := TauCeti.koszulComplex φ
  let Zobj : ModuleCat.{u} A :=
    ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range φ)))
  let L : ChainComplex (ModuleCat.{u} A) ℕ := (ChainComplex.single₀ (ModuleCat.{u} A)).obj Zobj
  let α : K ⟶ L := koszulAugmentationChainMap A (Fin c → A) φ
  let augSpan : ExteriorAlgebra.exteriorPower A 0 (Fin c → A) →ₗ[A]
      A ⧸ Ideal.span (Set.range φ) :=
    koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.span (Set.range φ))
  -- The quotient identification in degree zero, from the sibling free resolution.
  let qI : (A ⧸ Ideal.ofList (List.ofFn h)) ≃ₗ[A] A ⧸ Ideal.span (Set.range φ) :=
    Submodule.quotEquivOfEq _ _ (koszulSequenceIdeal_eq_functionalRange (A := A) h).symm
  have hqI : ∀ a : A, qI (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := fun a =>
    Submodule.quotEquivOfEq_mk _ _ _ a
  have qaug : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      qI (koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.ofList (List.ofFn h)) x) =
        augSpan x := by
    intro x
    have h1 : koszulDegreeZeroAugmentation A (Fin c → A) (Ideal.ofList (List.ofFn h)) x =
        Ideal.Quotient.mk _ (ExteriorAlgebra.algebraMapInv
          (x : ExteriorAlgebra A (Fin c → A))) := by
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    have h2 : augSpan x =
        Ideal.Quotient.mk _ (ExteriorAlgebra.algebraMapInv
          (x : ExteriorAlgebra A (Fin c → A))) := by
      show koszulDegreeZeroAugmentation A (Fin c → A) _ x = _
      rw [koszulDegreeZeroAugmentation_def]
      simp [Ideal.Quotient.mkₐ_eq_mk]
    rw [h1, h2]
    exact hqI _
  have haugSpan_surj : Function.Surjective augSpan := by
    intro b
    obtain ⟨x, hx⟩ := hSurj (qI.symm b)
    refine ⟨x, ?_⟩
    rw [← qaug x, hx]
    exact qI.apply_symm_apply b
  let E0 : (ExteriorAlgebra.exteriorPower A 0 (Fin c → A) ⧸
        LinearMap.range (TauCeti.koszulDifferential φ 0)) ≃ₗ[A]
      ULift.{u} (A ⧸ Ideal.span (Set.range φ)) :=
    e0.trans (qI.trans ULift.moduleEquiv.symm)
  have hE0 : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      E0 (Submodule.Quotient.mk x) = ULift.up (augSpan x) := by
    intro x
    show (ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φ))).symm
      (qI (e0 (Submodule.Quotient.mk x))) = ULift.up (augSpan x)
    rw [he0 x, qaug x]
    rfl
  -- The augmentation as a morphism to `Zobj`.
  let augMap : K.X 0 ⟶ Zobj :=
    ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
      (M := A ⧸ Ideal.span (Set.range φ))).symm.toLinearMap.comp augSpan)
  have haugMap_apply : ∀ x : ExteriorAlgebra.exteriorPower A 0 (Fin c → A),
      augMap.hom x = ULift.up (augSpan x) := fun x => rfl
  haveI : Epi augMap := by
    apply ConcreteCategory.epi_of_surjective
    intro b
    obtain ⟨b', hb'⟩ :=
      (ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range φ))).symm.surjective b
    obtain ⟨x, hx⟩ := haugSpan_surj b'
    refine ⟨x, ?_⟩
    rw [haugMap_apply, hx, ← hb']
    rfl
  have hself : (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom =
      𝟙 Zobj := rfl
  have haugf : α.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom =
      augMap := by
    rw [hself]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    show ULift.down ((α.f 0).hom x) = ULift.down (augMap.hom x)
    exact koszulAugmentationChainMap_f_zero_down_apply A (Fin c → A) φ x
  -- Identify `K.opcycles 0` with `Zobj` concretely.
  have hd : (K.sc' 1 0 0).f = ModuleCat.ofHom (TauCeti.koszulDifferential φ 0) := by
    change K.d (0 + 1) 0 = _
    exact TauCeti.koszulComplex_d φ 0
  let isoQuot : ModuleCat.of A
        (↑(K.X 0) ⧸ LinearMap.range ((K.sc' 1 0 0).f.hom)) ≅ Zobj := by
    rw [hd]
    change ModuleCat.of A (ExteriorAlgebra.exteriorPower A 0 (Fin c → A) ⧸
      LinearMap.range (TauCeti.koszulDifferential φ 0)) ≅ Zobj
    exact E0.toModuleIso
  let equivK : K.opcycles 0 ≅ Zobj :=
    K.opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero ≪≫
      (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ isoQuot
  have facK : K.pOpcycles 0 ≫ equivK.hom = augMap := by
    show K.pOpcycles 0 ≫ (K.opcyclesIsoSc' 1 0 0 (ChainComplex.prev ℕ 0)
      ChainComplex.next_nat_zero ≪≫ (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫ isoQuot).hom =
        augMap
    simp only [Iso.trans_hom, ← Category.assoc,
      HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom,
      ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show isoQuot.hom.hom (Submodule.Quotient.mk x) = augMap.hom x
    exact hE0 x
  let equivL : L.opcycles 0 ≅ Zobj :=
    (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 Zobj).symm
  have facL : L.pOpcycles 0 ≫ equivL.hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Zobj).hom :=
    HomologicalComplex.pOpcycles_singleObjOpcyclesSelfIso_inv _ _ _
  -- Hence `opcyclesMap α 0` is an isomorphism.
  have hpK : augMap ≫ equivK.inv = K.pOpcycles 0 := by
    rw [← facK, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp : equivK.inv ≫ HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom = 𝟙 Zobj := by
    rw [← cancel_epi augMap, ← Category.assoc augMap equivK.inv _, hpK,
      HomologicalComplex.p_opcyclesMap_assoc, facL, haugf, Category.comp_id]
  haveI : IsIso (HomologicalComplex.opcyclesMap α 0) := by
    have hiso : IsIso (equivK.inv ≫ HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom) := by
      rw [hcomp]
      infer_instance
    have h1 : IsIso (HomologicalComplex.opcyclesMap α 0 ≫ equivL.hom) :=
      IsIso.of_isIso_comp_left equivK.inv _
    exact IsIso.of_isIso_comp_right _ equivL.hom
  have h0iso : IsIso (HomologicalComplex.homologyMap α 0) := by
    have e : HomologicalComplex.homologyMap α 0 =
        K.homologyι 0 ≫ HomologicalComplex.opcyclesMap α 0 ≫ inv (L.homologyι 0) := by
      rw [← HomologicalComplex.homologyι_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  -- The augmentation is a quasi-isomorphism.
  have hα : QuasiIso α := by
    refine (quasiIso_iff α).2 fun i => ?_
    by_cases hi : i = 0
    · subst hi
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact h0iso
    · have hL : L.ExactAt i :=
        HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 0 Zobj i hi
      exact (quasiIsoAt_iff_exactAt' α i hL).mpr (hExact i (Nat.pos_of_ne_zero hi))
  refine ⟨⟨K, ?_, α, hα⟩, Iso.refl K, ?_⟩
  · intro n
    show Projective (ModuleCat.of A (ExteriorAlgebra.exteriorPower A n (Fin c → A)))
    haveI := (hFree n).1
    infer_instance
  · show α = (Iso.refl K).hom ≫ α
    simp

/-- The top Koszul cocycle condition, transported along any isomorphism `isoK` from a
projective resolution complex to the Koszul complex of `h`: the differential out of degree
`c` composed with the top Koszul cocycle map into any module `L` is zero. The Koszul
differential out of degree `c + 1` vanishes because the `(c + 1)`-st exterior power of
`Fin c → A` is a subsingleton, its exterior-power basis being indexed by the empty type of
`(c + 1)`-element subsets of `Fin c`. -/
private theorem koszulTopDifferentialComp_eq_zero
    {A : Type u} [CommRing A] {c : ℕ} (h : Fin c → A)
    (res : ProjectiveResolution
        (ModuleCat.of A (ULift.{u} (A ⧸
          Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))
    (isoK : res.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h))
    (L : Type u) [AddCommGroup L] [Module A L] (l : L)
    (topS : Set.powersetCard (Fin c) c) :
    res.complex.d (c + 1) c ≫
        (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight
            (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0 := by
  haveI hempty : IsEmpty (Set.powersetCard (Fin c) (c + 1)) := by
    refine ⟨fun s => ?_⟩
    have h1 : (s : Finset (Fin c)).card = c + 1 := Set.powersetCard.card_eq s
    have h2 : (s : Finset (Fin c)).card ≤ c := by
      simpa using Finset.card_le_univ (s : Finset (Fin c))
    omega
  haveI : Subsingleton ↥(ExteriorAlgebra.exteriorPower A (c + 1) (Fin c → A)) :=
    (Module.Basis.exteriorPower (c + 1) (Pi.basisFun A (Fin c))).repr.toEquiv.subsingleton
  have hdiff0 : TauCeti.koszulDifferential (dotProductEquiv A (Fin c) h) c = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    simp
  have hd0 : (TauCeti.koszulComplex (dotProductEquiv A (Fin c) h)).d (c + 1) c = 0 := by
    rw [TauCeti.koszulComplex_d, hdiff0]
    exact ModuleCat.ofHom_zero
  let g : (TauCeti.koszulComplex (dotProductEquiv A (Fin c) h)).X c ⟶ ModuleCat.of A L :=
    ModuleCat.ofHom (LinearMap.smulRight
      (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)
  show res.complex.d (c + 1) c ≫ (isoK.hom.f c ≫ g) = 0
  rw [← Category.assoc, ← isoK.hom.comm (c + 1) c, hd0]
  simp

/-- For a weakly regular sequence `h` generating a given ideal `I`, the classes of the
entries of `h` form a basis of `I.Cotangent` over `A ⧸ I`. -/
private theorem weaklyRegularCotangentBasisOfIdealEq
    {A : Type u} [CommRing A] {c : ℕ} {I : Ideal A} (h : Fin c → A)
    (hw : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h))
    (hI : Ideal.ofList (List.ofFn h) = I) :
    ∃ bh : Module.Basis (Fin c) (A ⧸ I) I.Cotangent,
      ∀ i, bh i = I.toCotangent ⟨h i, by
        have hmem : h i ∈ Ideal.ofList (List.ofFn h) := by
          apply Ideal.subset_span
          change h i ∈ List.ofFn h
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩
        rwa [hI] at hmem⟩ := by
  subst hI
  refine ⟨hw.cotangentBasis.reindex (finCongr List.length_ofFn), fun i => ?_⟩
  rw [Module.Basis.reindex_apply,
    RingTheory.Sequence.IsWeaklyRegular.cotangentBasis_apply]
  congr 1
  apply Subtype.ext
  simp

/-- When `h` generates `I`, the quotient by the ideal generated by the range of the
functional of `h` is linearly equivalent to `A ⧸ I`, sending each class to the class of
the same element. -/
private theorem koszulQuotientEquivOfIdealEq
    {A : Type u} [CommRing A] {c : ℕ} {I : Ideal A} (h : Fin c → A)
    (hI : Ideal.ofList (List.ofFn h) = I) :
    ∃ eIJ : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) ≃ₗ[A] (A ⧸ I),
      ∀ a, eIJ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk I a := by
  have hspan : Ideal.span (Set.range (dotProductEquiv A (Fin c) h)) = I := by
    rw [koszulSequenceIdeal_eq_functionalRange (A := A) h]
    exact hI
  exact ⟨Submodule.quotEquivOfEq _ _ hspan,
    fun a => Submodule.quotEquivOfEq_mk _ _ _ a⟩

/-- The `B`-module structure on `Ext^c_A(P, A)` for a `B`-module `P`, by precomposition with
scalar multiplication on `P`. -/
@[instance_reducible]
private noncomputable def extModuleB (A B : Type u) [CommRing A] [CommRing B]
    [Module A B] (P : Type u) [AddCommGroup P] [Module B P] [Module A P]
    [IsScalarTower A B P] (c : ℕ) :
    Module B (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) where
  smul b ξ := Abelian.Ext.precompOfLinear
    (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
    A (ModuleCat.of A A) (zero_add c) ξ
  smul_add b ξ η := map_add _ _ _
  smul_zero b := by
    show Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c)
        (0 : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) = 0
    simp
  add_smul b₁ b₂ ξ := by
    show Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (((b₁ + b₂) • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c) ξ =
      Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b₁ • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
          A (ModuleCat.of A A) (zero_add c) ξ +
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b₂ • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
          A (ModuleCat.of A A) (zero_add c) ξ
    rw [add_smul, LinearMap.restrictScalars_add, ModuleCat.ofHom_add, Abelian.Ext.mk₀_add]
    simp only [Abelian.Ext.precompOfLinear, map_add, LinearMap.add_apply]
  mul_smul b₁ b₂ ξ := by
    show Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (((b₁ * b₂) • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c) ξ =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b₁ • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c)
        (Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b₂ • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
          A (ModuleCat.of A A) (zero_add c) ξ)
    have hcomp : (ModuleCat.ofHom ((b₁ • LinearMap.id : P →ₗ[B] P).restrictScalars A)) ≫
        (ModuleCat.ofHom ((b₂ • LinearMap.id : P →ₗ[B] P).restrictScalars A)) =
        ModuleCat.ofHom (((b₁ * b₂) • LinearMap.id : P →ₗ[B] P).restrictScalars A) := by
      rw [← ModuleCat.ofHom_comp]
      congr 1
      ext p
      show b₂ • (b₁ • p) = (b₁ * b₂) • p
      rw [smul_smul, mul_comm b₂ b₁]
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom (((b₁ * b₂) • LinearMap.id : P →ₗ[B] P).restrictScalars A))).comp ξ (zero_add c) = _
    rw [← hcomp, ← Abelian.Ext.mk₀_comp_mk₀_assoc]
    rfl
  one_smul ξ := by
    show Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (((1 : B) • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c) ξ = ξ
    simp
  zero_smul ξ := by
    show Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (((0 : B) • LinearMap.id : P →ₗ[B] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c) ξ = 0
    simp

/-- For a quotient `B = A ⧸ I`, precomposition with multiplication by the class of `a`
on the source is the `A`-scalar action on Ext. -/
private theorem extPrecompQuotientMk_smul {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    (a : A) (ξ : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) :
    Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((Ideal.Quotient.mk I a) • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A)))
        A (ModuleCat.of A A) (zero_add c) ξ = a • ξ := by
  have hab : ∀ y : A ⧸ I, a • y = Ideal.Quotient.mk I a * y := by
    intro y
    obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Submodule.Quotient.mk_smul _ a y₀).symm.trans (by rw [smul_eq_mul]; exact map_mul (Ideal.Quotient.mk I) a y₀)
  have hmk : ∀ p : P, (Ideal.Quotient.mk I a) • p = a • p := by
    intro p
    conv_lhs => rw [← mul_one (Ideal.Quotient.mk I a), ← hab 1]
    rw [IsScalarTower.smul_assoc, one_smul]
  have hmor : ModuleCat.ofHom
        (((Ideal.Quotient.mk I a) • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A) =
      a • 𝟙 (ModuleCat.of A P) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [hmk p]
  rw [hmor, Abelian.Ext.mk₀_smul]
  show (a • Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A P))).comp ξ (zero_add c) = a • ξ
  rw [Abelian.Ext.smul_comp]
  simp

/-- The scalar towers `A → B → Ext^c_A(P, A)` for the `B`-module structure above, when
`B = A ⧸ I`: the `A`-action is precomposition with the class of `a`. -/
private theorem extIsScalarTowerB {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P] :
    letI := extModuleB A (A ⧸ I) P c
    IsScalarTower A (A ⧸ I) (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) := by
  letI := extModuleB A (A ⧸ I) P c
  show IsScalarTower A (A ⧸ I) (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c)
  refine ⟨fun a b ξ => ?_⟩
  have hab : a • b = Ideal.Quotient.mk I a * b := by
    obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (Submodule.Quotient.mk_smul _ a b₀).symm.trans (by rw [smul_eq_mul]; exact map_mul (Ideal.Quotient.mk I) a b₀)
  show ((a • b) • ξ) = a • (b • ξ)
  rw [hab]
  show Abelian.Ext.precompOfLinear
      (Abelian.Ext.mk₀ (ModuleCat.ofHom
        ((((Ideal.Quotient.mk I a) * b) • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A)))
      A (ModuleCat.of A A) (zero_add c) ξ = _
  rw [show (((Ideal.Quotient.mk I a) * b) • LinearMap.id : P →ₗ[A ⧸ I] P) =
      ((Ideal.Quotient.mk I a) • LinearMap.id : P →ₗ[A ⧸ I] P).comp
        (b • LinearMap.id : P →ₗ[A ⧸ I] P) from by
    ext p
    show ((Ideal.Quotient.mk I a) * b) • p = (Ideal.Quotient.mk I a) • (b • p)
    rw [smul_smul]]
  rw [LinearMap.restrictScalars_comp, ModuleCat.ofHom_comp]
  show (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A) ≫
      ModuleCat.ofHom (((Ideal.Quotient.mk I a) • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A))).comp ξ (zero_add c) = _
  rw [← Abelian.Ext.mk₀_comp_mk₀_assoc]
  show (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A))).comp
        (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((Ideal.Quotient.mk I a) • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A)))
          A (ModuleCat.of A A) (zero_add c) ξ) (zero_add c) = _
  rw [extPrecompQuotientMk_smul, Abelian.Ext.comp_smul]
  rfl

/-- The transported top Koszul cocycle with value `1` generates `Ext^c_A(A ⧸ (h), A)` over `A`,
with annihilator exactly the ideal generated by `h`. -/
private theorem koszulTopExtGen {A : Type u} [CommRing A] {c : ℕ} (h : Fin c → A)
    (res : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))
    (isoK : res.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h))
    (topS : Set.powersetCard (Fin c) c) :
    let ξ : Abelian.Ext _ (ModuleCat.of A A) c :=
      res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
        (c + 1) rfl (koszulTopDifferentialComp_eq_zero h res isoK A 1 topS)
    (∀ y, ∃ a : A, y = a • ξ) ∧
    (∀ a ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)), a • ξ = 0) ∧
    (∀ a : A, a • ξ = 0 → a ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) := by
  classical
  haveI : Subsingleton (Set.powersetCard (Fin c) c) := ⟨fun s t => Subtype.ext (by
    have hs : s.val = Finset.univ :=
      Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq s])
    have ht : t.val = Finset.univ :=
      Finset.eq_univ_of_card t.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq t])
    rw [hs, ht])⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨ψ, hψ, hψy⟩ := res.extMk_surjective y (c + 1) rfl
    let v := (isoK.inv.f c ≫ ψ).hom
      (exteriorPower.ιMulti_family A c (Pi.basisFun A (Fin c)) topS)
    have hψ' : (isoK.inv.f c ≫ ψ) = ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) v) := by
      apply ModuleCat.hom_ext
      apply (Module.Basis.exteriorPower c (Pi.basisFun A (Fin c))).ext
      intro s
      have hs : s = topS := Subsingleton.elim s topS
      subst hs
      rw [exteriorPower.basis_apply]
      show (isoK.inv.f c ≫ ψ).hom
          (exteriorPower.ιMulti_family A c (Pi.basisFun A (Fin c)) s) =
        LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) s) v
          (exteriorPower.ιMulti_family A c (Pi.basisFun A (Fin c)) s)
      simp only [LinearMap.smulRight_apply, exteriorPower.ιMultiDual_apply_diag, one_smul]
      rfl
    have hψeq : ψ = v • (isoK.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) := by
      have h1 : ψ = isoK.hom.f c ≫ (isoK.inv.f c ≫ ψ) := by
        rw [← Category.assoc]
        have h2 : isoK.hom.f c ≫ isoK.inv.f c = 𝟙 _ := by
          have h3 := congrArg (fun Φ : res.complex ⟶ res.complex => Φ.f c) (Iso.hom_inv_id isoK)
          simpa using h3
        rw [h2, Category.id_comp]
      rw [h1, hψ']
      have h2 : ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) v) =
          v • ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp [LinearMap.smulRight_apply, smul_eq_mul, mul_comm]
      rw [h2]
      exact Linear.comp_smul _ _ _ _ _ _
    refine ⟨v, ?_⟩
    show y = v • res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
      (c + 1) rfl _
    rw [ProjectiveResolution.smul_extMk, ← hψy]
    congr 1
  · intro a ha
    show a • res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
      (c + 1) rfl (koszulTopDifferentialComp_eq_zero h res isoK A 1 topS) = 0
    have hmor0 : a • 𝟙 (ModuleCat.of A
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨b⟩ := z
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hab : a * b₀ ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)) := by
        rw [show a * b₀ = b₀ • a by rw [smul_eq_mul, mul_comm]]
        exact (Ideal.span _).smul_mem b₀ ha
      have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))
          (a * b₀) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hab
      have hz : (0 : ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))) =
          ULift.up (Ideal.Quotient.mk _ (a * b₀)) := by
        rw [h0]
        rfl
      show a • (ULift.up (Ideal.Quotient.mk _ b₀) :
        ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))) = 0
      rw [hz]
      show ULift.up (a • Ideal.Quotient.mk _ b₀) = ULift.up (Ideal.Quotient.mk _ (a * b₀))
      congr 1
    have hsmul : a • res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          (c + 1) rfl (koszulTopDifferentialComp_eq_zero h res isoK A 1 topS) =
        (Abelian.Ext.mk₀ (a • 𝟙 (ModuleCat.of A
          (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))).comp
          (res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero h res isoK A 1 topS)) (zero_add c) := by
      rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp]
      simp
    rw [hsmul, hmor0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  · intro a ha0
    have ha0' : a • res.extMk (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          (c + 1) rfl (koszulTopDifferentialComp_eq_zero h res isoK A 1 topS) = 0 := ha0
    rw [ProjectiveResolution.smul_extMk] at ha0'
    have hag1 : a • (isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) =
        isoK.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) a) := by
      calc a • (isoK.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          = isoK.hom.f c ≫ (a • ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) :=
            (Linear.comp_smul _ _ _ _ _ _).symm
        _ = isoK.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) a) := by
            congr 1
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            simp [LinearMap.smulRight_apply, smul_eq_mul, mul_comm]
    by_cases hc : c = 0
    · subst hc
      have hmap0 : a • (isoK.hom.f 0 ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) (1 : A))) = 0 :=
        (res.extMk_eq_zero_iff_eq_zero _ _ _ _).mp ha0'
      rw [hag1] at hmap0
      have hmap1 : ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a) = 0 := by
        have h2 : isoK.inv.f 0 ≫ isoK.hom.f 0 = 𝟙 _ := by
          have h3 := congrArg (fun Φ : TauCeti.koszulComplex (dotProductEquiv A (Fin 0) h) ⟶
            TauCeti.koszulComplex (dotProductEquiv A (Fin 0) h) => Φ.f 0) (Iso.inv_hom_id isoK)
          simpa using h3
        have h2' : (𝟙 (ModuleCat.of A (ExteriorAlgebra.exteriorPower A 0 (Fin 0 → A)))) =
            isoK.inv.f 0 ≫ isoK.hom.f 0 := h2.symm
        rw [← Category.id_comp (ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a))]
        have step1 : (𝟙 (ModuleCat.of A (ExteriorAlgebra.exteriorPower A 0 (Fin 0 → A)))) ≫
              ModuleCat.ofHom (LinearMap.smulRight
                (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a) =
            (isoK.inv.f 0 ≫ isoK.hom.f 0) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a) :=
          congrArg (· ≫ ModuleCat.ofHom (LinearMap.smulRight
            (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a)) h2'
        have step2 : (isoK.inv.f 0 ≫ isoK.hom.f 0) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a) =
            isoK.inv.f 0 ≫ (isoK.hom.f 0 ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a)) :=
          Category.assoc _ _ _
        have step3 : isoK.inv.f 0 ≫ (isoK.hom.f 0 ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a)) =
            isoK.inv.f 0 ≫ 0 :=
          congrArg (isoK.inv.f 0 ≫ ·) hmap0
        have step4 : isoK.inv.f 0 ≫ (0 : res.complex.X 0 ⟶ ModuleCat.of A A) = 0 := by simp
        exact step1.trans (step2.trans (step3.trans step4))
      have hsm : LinearMap.smulRight
            (exteriorPower.ιMultiDual A 0 (Pi.basisFun A (Fin 0)) topS) a = 0 := by
        have h4 := congrArg ModuleCat.Hom.hom hmap1
        exact h4
      have hw : a = 0 := by
        have h5 := LinearMap.congr_fun hsm
          (exteriorPower.ιMulti_family A 0 (Pi.basisFun A (Fin 0)) topS)
        simp [exteriorPower.ιMultiDual_apply_diag] at h5
        exact h5
      rw [hw]
      exact Ideal.zero_mem _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
      obtain ⟨θ, hθ⟩ := (res.extMk_eq_zero_iff
        (a • (isoK.hom.f (m + 1) ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) (1 : A))))
        (m + 2) rfl _ m rfl).mp ha0'
      rw [hag1] at hθ
      have hK : ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a) =
          ModuleCat.ofHom (TauCeti.koszulDifferential (dotProductEquiv A (Fin (m + 1)) h) m) ≫
            (isoK.inv.f m ≫ θ) := by
        have h2 : isoK.inv.f (m + 1) ≫ isoK.hom.f (m + 1) = 𝟙 _ := by
          have h3 := congrArg (fun Φ : TauCeti.koszulComplex (dotProductEquiv A (Fin (m + 1)) h) ⟶
            TauCeti.koszulComplex (dotProductEquiv A (Fin (m + 1)) h) => Φ.f (m + 1))
            (Iso.inv_hom_id isoK)
          simpa using h3
        have step1 : ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a) =
            (isoK.inv.f (m + 1) ≫ isoK.hom.f (m + 1)) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a) :=
          (Category.id_comp _).symm.trans (congrArg
            (· ≫ ModuleCat.ofHom (LinearMap.smulRight
              (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a)) h2.symm)
        have step2 : (isoK.inv.f (m + 1) ≫ isoK.hom.f (m + 1)) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a) =
            isoK.inv.f (m + 1) ≫ (isoK.hom.f (m + 1) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a)) :=
          Category.assoc _ _ _
        have step3 : isoK.inv.f (m + 1) ≫ (isoK.hom.f (m + 1) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) a)) =
            isoK.inv.f (m + 1) ≫ (res.complex.d (m + 1) m ≫ θ) :=
          congrArg (fun φ => isoK.inv.f (m + 1) ≫ φ) hθ.symm
        have step4 : isoK.inv.f (m + 1) ≫ (res.complex.d (m + 1) m ≫ θ) =
            (isoK.inv.f (m + 1) ≫ res.complex.d (m + 1) m) ≫ θ :=
          (Category.assoc _ _ _).symm
        have step5 : (isoK.inv.f (m + 1) ≫ res.complex.d (m + 1) m) ≫ θ =
            ModuleCat.ofHom (TauCeti.koszulDifferential (dotProductEquiv A (Fin (m + 1)) h) m) ≫
              (isoK.inv.f m ≫ θ) :=
          (congrArg (· ≫ θ) (isoK.inv.comm (m + 1) m)).trans
            ((congrArg (fun ψ => (ψ ≫ isoK.inv.f m) ≫ θ)
              (TauCeti.koszulComplex_d (dotProductEquiv A (Fin (m + 1)) h) m)).trans
            (Category.assoc _ _ _))
        exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
      have heval : a = (isoK.inv.f m ≫ θ).hom
          (TauCeti.koszulDifferential (dotProductEquiv A (Fin (m + 1)) h) m
            (exteriorPower.ιMulti_family A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS)) := by
        have h3 := congrArg ModuleCat.Hom.hom hK
        have h4 := LinearMap.congr_fun h3
          (exteriorPower.ιMulti_family A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS)
        simp [exteriorPower.ιMultiDual_apply_diag] at h4
        exact h4
      have hdiff : TauCeti.koszulDifferential (dotProductEquiv A (Fin (m + 1)) h) m
            (exteriorPower.ιMulti_family A (m + 1) (Pi.basisFun A (Fin (m + 1))) topS) =
          ∑ i : Fin (m + 1), ((-1 : A) ^ (i : ℕ) *
              h (Set.powersetCard.ofFinEmbEquiv.symm topS i)) •
            exteriorPower.ιMulti A m
              (i.removeNth ((Pi.basisFun A (Fin (m + 1))) ∘
                Set.powersetCard.ofFinEmbEquiv.symm topS)) := by
        show TauCeti.koszulDifferential (dotProductEquiv A (Fin (m + 1)) h) m
            (exteriorPower.ιMulti A (m + 1)
              ((Pi.basisFun A (Fin (m + 1))) ∘ Set.powersetCard.ofFinEmbEquiv.symm topS)) = _
        rw [TauCeti.koszulDifferential_ιMulti]
        apply Finset.sum_congr rfl
        intro i _
        congr 2
        show (dotProductEquiv A (Fin (m + 1)) h)
            ((Pi.basisFun A (Fin (m + 1))) (Set.powersetCard.ofFinEmbEquiv.symm topS i)) =
          h (Set.powersetCard.ofFinEmbEquiv.symm topS i)
        rw [Pi.basisFun_apply, dotProductEquiv_apply_apply]
        simp [dotProduct, Pi.single_apply]
      rw [heval, hdiff]
      have hsum2 : (isoK.inv.f m ≫ θ).hom (∑ i : Fin (m + 1), ((-1 : A) ^ (i : ℕ) *
            h (Set.powersetCard.ofFinEmbEquiv.symm topS i)) •
          exteriorPower.ιMulti A m (i.removeNth ((Pi.basisFun A (Fin (m + 1))) ∘
            Set.powersetCard.ofFinEmbEquiv.symm topS))) =
          ∑ i : Fin (m + 1), ((-1 : A) ^ (i : ℕ) * h (Set.powersetCard.ofFinEmbEquiv.symm topS i)) *
            ((isoK.inv.f m ≫ θ).hom (exteriorPower.ιMulti A m (i.removeNth ((Pi.basisFun A (Fin (m + 1))) ∘
              Set.powersetCard.ofFinEmbEquiv.symm topS)))) := by
        exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ =>
          (map_smul _ _ _).trans (smul_eq_mul _ _))
      refine Eq.mpr (congrArg (· ∈ Ideal.span (Set.range (dotProductEquiv A (Fin (m + 1)) h))) hsum2) ?_
      apply Ideal.sum_mem
      intro i _
      have hh : h (Set.powersetCard.ofFinEmbEquiv.symm topS i) ∈
          Ideal.span (Set.range (dotProductEquiv A (Fin (m + 1)) h)) := by
        apply Ideal.subset_span
        exact ⟨(Pi.basisFun A (Fin (m + 1))) (Set.powersetCard.ofFinEmbEquiv.symm topS i), by
          rw [Pi.basisFun_apply, dotProductEquiv_apply_apply]
          simp [dotProduct, Pi.single_apply]⟩
      have h2 : (((-1 : A) ^ (i : ℕ)) * (isoK.inv.f m ≫ θ).hom
            (exteriorPower.ιMulti A m (i.removeNth ((Pi.basisFun A (Fin (m + 1))) ∘
              Set.powersetCard.ofFinEmbEquiv.symm topS)))) •
          h (Set.powersetCard.ofFinEmbEquiv.symm topS i) ∈
          Ideal.span (Set.range (dotProductEquiv A (Fin (m + 1)) h)) :=
        (Ideal.span _).smul_mem _ hh
      convert h2 using 1
      simp only [smul_eq_mul]
      ring

/-- Tensoring with a fixed element of `Hom_B(P, B)`, as an `A`-linear map out of `D`. -/
private noncomputable def tensorMkOfDual {A : Type u} [CommRing A] {I : Ideal A}
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (φi : P →ₗ[A ⧸ I] (A ⧸ I)) :
    (letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
      D →ₗ[A] (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D))) where
  toFun := fun d => (φi) ⊗ₜ[A ⧸ I] d
  map_add' := fun x y => by
    show (φi) ⊗ₜ[A ⧸ I] (x + y) = (φi) ⊗ₜ[A ⧸ I] x + (φi) ⊗ₜ[A ⧸ I] y
    rw [TensorProduct.tmul_add]
  map_smul' := fun a d => by
    haveI towerComp : @IsScalarTower A (A ⧸ I) (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) _ _
        ((Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D))
            (Ideal.Quotient.mk I)).toDistribMulAction.toDistribSMul.toSMul) := by
      refine ⟨fun a b x => ?_⟩
      have hab : ∀ y : A ⧸ I, a • y = Ideal.Quotient.mk I a * y := by
        intro y
        obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact (Submodule.Quotient.mk_smul _ a y₀).symm.trans (by
          rw [smul_eq_mul]
          exact map_mul (Ideal.Quotient.mk I) a y₀)
      rw [hab b]
      exact (smul_smul _ _ _).symm
    exact LinearMap.CompatibleSMul.map_smul (TensorProduct.mk (A ⧸ I) _ D (φi)) a d

/-- Given an `A`-linear equivalence `D ≃ Ext^c_A(B, A)` for `B = A ⧸ I` compatible with the
`B`-action by precomposition with scalars, precomposition with `lam : P → B` gives an equivalence
`Hom_B(P, B) ⊗[B] D ≃ Ext^c_A(P, A)` for every finite projective `B`-module `P`. -/
private theorem extPrecompEquivOfFundamental {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [Module.Finite (A ⧸ I) P] [Module.Projective (A ⧸ I) P] :
    ∃ Φ : (letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
        ((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D) ≃ₗ[A]
          Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c),
      ∀ (lam : P →ₗ[A ⧸ I] (A ⧸ I)) (d : D), Φ (lam ⊗ₜ[A ⧸ I] d) =
        Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A
          (ModuleCat.of A A) (zero_add c) (e d) := by
  classical
  letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I)
  letI := extModuleB A (A ⧸ I) P c
  haveI := extIsScalarTowerB (A := A) (I := I) (c := c) P
  haveI towerComp : @IsScalarTower A (A ⧸ I) (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) _ _
      ((Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D))
          (Ideal.Quotient.mk I)).toDistribMulAction.toDistribSMul.toSMul) := by
    refine ⟨fun a b x => ?_⟩
    have hab : ∀ y : A ⧸ I, a • y = Ideal.Quotient.mk I a * y := by
      intro y
      obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Submodule.Quotient.mk_smul _ a y₀).symm.trans (by
        rw [smul_eq_mul]
        exact map_mul (Ideal.Quotient.mk I) a y₀)
    rw [hab b]
    exact (smul_smul _ _ _).symm
  haveI compatT := LinearMap.IsScalarTower.compatibleSMul (R := A) (S := (A ⧸ I))
    (M := (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)))
    (M₂ := Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c)
  obtain ⟨n, x, φ, hx⟩ := TauCeti.exists_sum_dual_smul_eq (R := A ⧸ I) (M := P)
  let ΦB : ((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D) →ₗ[A ⧸ I]
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c :=
    TensorProduct.lift
      { toFun := fun lam =>
          { toFun := fun d => Abelian.Ext.precompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A (ModuleCat.of A A)
                (zero_add c) (e d)
            map_add' := fun d₁ d₂ => by simp
            map_smul' := fun b d => by
              show Abelian.Ext.precompOfLinear
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A (ModuleCat.of A A)
                  (zero_add c) (e (b • d)) = _
              rw [he b d]
              show (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))).comp
                    ((Abelian.Ext.mk₀ (ModuleCat.ofHom
                      ((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))).comp (e d)
                        (zero_add c)) (zero_add c) =
                  (Abelian.Ext.mk₀ (ModuleCat.ofHom
                      ((b • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A))).comp
                    ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))).comp (e d)
                      (zero_add c)) (zero_add c)
              rw [Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀_assoc]
              congr 2
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro p
              simp [map_smul] }
        map_add' := fun lam1 lam2 => by
          apply LinearMap.ext
          intro d
          show (Abelian.Ext.mk₀ (ModuleCat.ofHom ((lam1 + lam2).restrictScalars A))).comp (e d)
              (zero_add c) = _
          rw [LinearMap.restrictScalars_add, ModuleCat.ofHom_add, Abelian.Ext.mk₀_add,
            Abelian.Ext.add_comp]
          rfl
        map_smul' := fun b lam => by
          apply LinearMap.ext
          intro d
          show (Abelian.Ext.mk₀ (ModuleCat.ofHom ((b • lam).restrictScalars A))).comp (e d)
              (zero_add c) =
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((b • LinearMap.id : P →ₗ[A ⧸ I] P).restrictScalars A))).comp
              ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))).comp (e d) (zero_add c))
              (zero_add c)
          rw [Abelian.Ext.mk₀_comp_mk₀_assoc]
          congr 2
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro p
          simp [map_smul] }
  have hΦB : ∀ (lam : P →ₗ[A ⧸ I] (A ⧸ I)) (d : D), ΦB (lam ⊗ₜ[A ⧸ I] d) =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A
        (ModuleCat.of A A) (zero_add c) (e d) := fun lam d => TensorProduct.lift.tmul _ _
  have htmk : ∀ (φi : P →ₗ[A ⧸ I] (A ⧸ I)) (d : D),
      tensorMkOfDual P D φi d = (φi) ⊗ₜ[A ⧸ I] d := fun φi d => rfl
  let ΨB : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c →ₗ[A]
      ((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D) :=
    ∑ i : Fin n, (tensorMkOfDual P D (φ i)).comp
      (e.symm.toLinearMap.comp
        (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom
          ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).restrictScalars A))) A
          (ModuleCat.of A A) (zero_add c)))
  let ΦA := ΦB.restrictScalars A
  have hΦA : ∀ (lam : P →ₗ[A ⧸ I] (A ⧸ I)) (d : D), ΦA (lam ⊗ₜ[A ⧸ I] d) =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A
        (ModuleCat.of A A) (zero_add c) (e d) := fun lam d => hΦB lam d
  refine ⟨LinearEquiv.ofLinearMap ΦA ΨB ?_ ?_, fun lam d => hΦA lam d⟩
  swap
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul lam d =>
      have hlam : (∑ i, (lam (x i)) • φ i) = lam := by
        apply LinearMap.ext
        intro p
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        conv_rhs => rw [← hx p]
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm]
      have hterm : ∀ i, e.symm.toLinearMap ((Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).restrictScalars A))).comp
          ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))).comp (e d) (zero_add c))
          (zero_add c)) = (lam (x i)) • d := by
        intro i
        have hmor : (ModuleCat.ofHom
              ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).restrictScalars A)) ≫
            (ModuleCat.ofHom (lam.restrictScalars A)) =
            ModuleCat.ofHom (((lam (x i)) • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A) := by
          rw [← ModuleCat.ofHom_comp]
          congr 1
          apply LinearMap.ext
          intro b
          show lam (b • x i) = (lam (x i)) * b
          rw [map_smul, smul_eq_mul, mul_comm]
        have h1 : (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).restrictScalars A))).comp
            ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))).comp (e d) (zero_add c))
            (zero_add c) = e ((lam (x i)) • d) := by
          rw [Abelian.Ext.mk₀_comp_mk₀_assoc, hmor]
          exact (he (lam (x i)) d).symm
        rw [h1]
        simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hΦA, ΨB, htmk, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
        Abelian.Ext.precompOfLinear, Abelian.Ext.postcompOfLinear, Abelian.Ext.bilinearCompOfLinear_apply_apply, hterm,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hlam]
    | add t₁ t₂ ih1 ih2 => simp [map_add, ih1, ih2]
  · apply LinearMap.ext
    intro ξ
    have hsumid : (∑ i, ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).comp (φ i)).restrictScalars A) =
        LinearMap.id := by
      apply LinearMap.ext
      intro p
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
      exact hx p
    have hsumc : ∀ (s : Finset (Fin n)) (g : Fin n → P →ₗ[A] P),
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (∑ i ∈ s, g i))).comp ξ (zero_add c) =
          ∑ i ∈ s, (Abelian.Ext.mk₀ (ModuleCat.ofHom (g i))).comp ξ (zero_add c) := by
      intro s
      induction s using Finset.induction with
      | empty => intro g; simp
      | insert a s has ih =>
        intro g
        rw [Finset.sum_insert has, ModuleCat.ofHom_add, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp,
          ih, Finset.sum_insert has]
    have hterm : ∀ i, (Abelian.Ext.mk₀ (ModuleCat.ofHom ((φ i).restrictScalars A))).comp
          ((Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).restrictScalars A))).comp ξ (zero_add c))
          (zero_add c) =
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).comp (φ i)).restrictScalars A))).comp ξ
          (zero_add c) := by
      intro i
      rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← ModuleCat.ofHom_comp,
        ← LinearMap.restrictScalars_comp]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ΨB, htmk, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply, map_sum,
      hΦA, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Abelian.Ext.precompOfLinear, Abelian.Ext.postcompOfLinear, Abelian.Ext.bilinearCompOfLinear_apply_apply, hterm]
    show (∑ i, (Abelian.Ext.mk₀ (ModuleCat.ofHom
        (((LinearMap.toSpanSingleton (A ⧸ I) P (x i)).comp (φ i)).restrictScalars A))).comp ξ
        (zero_add c)) = ξ
    rw [← hsumc Finset.univ, hsumid]
    simp

/-- Postcomposition with `a ↦ a • l` gives an equivalence
`Ext^c_A(P, A) ⊗[A] L ≃ Ext^c_A(P, L)` for every finite projective `A`-module `L`. -/
private theorem extPostcompEquiv {A : Type u} [CommRing A] {c : ℕ}
    (P : Type u) [AddCommGroup P] [Module A P]
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Finite A L] [Module.Projective A L] :
    ∃ Ψ : (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) ⊗[A] L ≃ₗ[A]
        Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c,
      ∀ (ξ : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) (l : L), Ψ (ξ ⊗ₜ[A] l) =
        Abelian.Ext.postcompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
          (ModuleCat.of A P) (add_zero c) ξ := by
  classical
  obtain ⟨n, x, φ, hx⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := L)
  let ΨB : (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) ⊗[A] L →ₗ[A]
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c :=
    TensorProduct.lift
      { toFun := fun ξ =>
          { toFun := fun l => Abelian.Ext.postcompOfLinear
                (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
                (ModuleCat.of A P) (add_zero c) ξ
            map_add' := fun l₁ l₂ => by
              have hη : LinearMap.smulRight (1 : A →ₗ[A] A) (l₁ + l₂) =
                  LinearMap.smulRight (1 : A →ₗ[A] A) l₁ + LinearMap.smulRight (1 : A →ₗ[A] A) l₂ := by
                ext w
                simp [smul_add]
              show Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
                  (LinearMap.smulRight (1 : A →ₗ[A] A) (l₁ + l₂)))) (add_zero c) = _
              rw [hη, ModuleCat.ofHom_add, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
              rfl
            map_smul' := fun a l => by
              have hηa : LinearMap.smulRight (1 : A →ₗ[A] A) (a • l) =
                  a • LinearMap.smulRight (1 : A →ₗ[A] A) l := by
                apply LinearMap.ext
                intro w
                show w • (a • l) = a • (w • l)
                rw [smul_smul, smul_smul, mul_comm w a]
              show Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
                  (LinearMap.smulRight (1 : A →ₗ[A] A) (a • l)))) (add_zero c) =
                a • (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
                  (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c))
              rw [hηa, show ModuleCat.ofHom (a • LinearMap.smulRight (1 : A →ₗ[A] A) l) =
                  a • ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l) from by
                    apply ModuleCat.hom_ext
                    apply LinearMap.ext
                    intro y
                    simp,
                Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul] }
        map_add' := fun ξ₁ ξ₂ => by
          apply LinearMap.ext
          intro l
          show Abelian.Ext.postcompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
              (ModuleCat.of A P) (add_zero c) (ξ₁ + ξ₂) = _
          exact map_add _ _ _
        map_smul' := fun a ξ => by
          apply LinearMap.ext
          intro l
          show Abelian.Ext.postcompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
              (ModuleCat.of A P) (add_zero c) (a • ξ) = _
          exact map_smul _ _ _ }
  have hΨB : ∀ (ξ : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) (l : L),
      ΨB (ξ ⊗ₜ[A] l) = Abelian.Ext.postcompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
        (ModuleCat.of A P) (add_zero c) ξ := fun ξ l => TensorProduct.lift.tmul _ _
  let Ψinv : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c →ₗ[A]
      (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) ⊗[A] L :=
    ∑ i : Fin n, ((TensorProduct.mk A (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A A) c) L).flip
        (x i)).comp
      (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ i))) A
        (ModuleCat.of A P) (add_zero c))
  refine ⟨LinearEquiv.ofLinearMap ΨB Ψinv ?_ ?_, fun ξ l => hΨB ξ l⟩
  swap
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ξ l =>
      have hterm : ∀ i, (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
              (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ i))) (add_zero c) = (φ i l) • ξ := by
        intro i
        show (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
              (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ i))) (add_zero c) = _
        rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
          ← ModuleCat.ofHom_comp,
          show (φ i).comp (LinearMap.smulRight (1 : A →ₗ[A] A) l) =
            (φ i l) • LinearMap.id from by
            apply LinearMap.ext
            intro a
            show φ i (a • l) = (φ i l) * a
            rw [map_smul, smul_eq_mul, mul_comm],
          show ModuleCat.ofHom ((φ i l) • LinearMap.id) = (φ i l) • 𝟙 (ModuleCat.of A A) from by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro y
            simp,
          Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul]
        simp
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hΨB, Ψinv, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        Abelian.Ext.precompOfLinear, Abelian.Ext.postcompOfLinear, Abelian.Ext.bilinearCompOfLinear_apply_apply, hterm,
        TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hx l]
    | add t₁ t₂ ih1 ih2 => simp [map_add, ih1, ih2]
  · apply LinearMap.ext
    intro ξ
    have hsumid : (∑ i, (LinearMap.smulRight (1 : A →ₗ[A] A) (x i)).comp (φ i)) = LinearMap.id := by
      apply LinearMap.ext
      intro l
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
        Module.End.one_apply, LinearMap.id_apply]
      exact hx l
    have hsum' : ∀ (s : Finset (Fin n)) (g : Fin n → L →ₗ[A] L),
        Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom (∑ i ∈ s, g i))) (add_zero c) =
          ∑ i ∈ s, Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom (g i))) (add_zero c) := by
      intro s
      induction s using Finset.induction with
      | empty => intro g; simp
      | insert a s has ih =>
        intro g
        rw [Finset.sum_insert has, ModuleCat.ofHom_add, Abelian.Ext.mk₀_add,
          Abelian.Ext.comp_add, ih, Finset.sum_insert has]
    have hterm : ∀ i, (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ i))) (add_zero c)).comp
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) (x i)))) (add_zero c) =
        Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
          ((LinearMap.smulRight (1 : A →ₗ[A] A) (x i)).comp (φ i)))) (add_zero c) := by
      intro i
      show (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom (φ i))) (add_zero c)).comp
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) (x i))))
          (add_zero c) = _
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
        ← ModuleCat.ofHom_comp]
    simp only [LinearMap.comp_apply, Ψinv, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, map_sum, hΨB,
      Abelian.Ext.precompOfLinear, Abelian.Ext.postcompOfLinear, Abelian.Ext.bilinearCompOfLinear_apply_apply, hterm]
    show (∑ i, Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (ModuleCat.ofHom
      ((LinearMap.smulRight (1 : A →ₗ[A] A) (x i)).comp (φ i)))) (add_zero c)) = ξ
    rw [← hsum' Finset.univ, hsumid]
    simp

/-- Change of generators: for `h` generating the same ideal as `f`, the transported top class
of `h` is a scalar multiple (the determinant of a comparison matrix) of that of `f`, and the
same scalar relates their dual volume forms. -/
private theorem koszulTopExtClass_comp {A : Type u} [CommRing A] {c : ℕ} (f h : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (hw : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h))
    (hI : Ideal.ofList (List.ofFn h) = Ideal.ofList (List.ofFn f))
    (bf bh : Module.Basis (Fin c) (A ⧸ Ideal.ofList (List.ofFn f))
      (Ideal.ofList (List.ofFn f)).Cotangent)
    (hbf : ∀ i, bf i = (Ideal.ofList (List.ofFn f)).toCotangent ⟨f i, by
      apply Ideal.subset_span
      change f i ∈ List.ofFn f
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩⟩)
    (hbh : ∀ i, bh i = (Ideal.ofList (List.ofFn f)).toCotangent ⟨h i, by
      have hmem : h i ∈ Ideal.ofList (List.ofFn h) := by
        apply Ideal.subset_span
        change h i ∈ List.ofFn h
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩
      rwa [hI] at hmem⟩)
    (resf : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))))))
    (resh : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))
    (isoKf : resf.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) f))
    (isoKh : resh.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h))
    (hπf : resf.π = isoKf.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) f))
    (hπh : resh.π = isoKh.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h))
    (eIJf : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (eIJh : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (heIJf : ∀ a, eIJf (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a)
    (heIJh : ∀ a, eIJh (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a)
    (topS : Set.powersetCard (Fin c) c) :
    ∃ δ : A ⧸ Ideal.ofList (List.ofFn f),
      Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap)))
          A (ModuleCat.of A A) (zero_add c)
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS)) =
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            (((δ • LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
                (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
          A (ModuleCat.of A A) (zero_add c)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
                eIJf.symm.toLinearMap)))
            A (ModuleCat.of A A) (zero_add c)
            (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
              (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))) ∧
      exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS =
        δ • exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS := by
  classical
  haveI : Subsingleton (Set.powersetCard (Fin c) c) := ⟨fun s t => Subtype.ext (by
    have hs : s.val = Finset.univ :=
      Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq s])
    have ht : t.val = Finset.univ :=
      Finset.eq_univ_of_card t.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq t])
    rw [hs, ht])⟩
  haveI : Unique (Set.powersetCard (Fin c) c) := ⟨⟨topS⟩, fun s => Subsingleton.elim s topS⟩
  have hdetperm : ∀ {R : Type u} [CommRing R] (M : Matrix (Fin c) (Fin c) R) (σ : Fin c ↪o Fin c),
      (M.submatrix σ σ).det = M.det := by
    intro R _ M σ
    have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp σ.injective
    have h2 := Matrix.det_submatrix_equiv_self (Equiv.ofBijective σ hbij) M
    simpa using h2
  obtain ⟨u, heq, q, hq, haug⟩ := koszulComparisonAugmentationOfWeaklyRegularGenerators f f h rfl hI
  let Φ : TauCeti.koszulComplex (dotProductEquiv A (Fin c) f) ⟶
      TauCeti.koszulComplex (dotProductEquiv A (Fin c) h) := TauCeti.koszulComplex.map u heq
  let gZ : ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))) ⟶
      ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))) :=
    ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
      (q.comp (ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).toLinearMap))
  have hchain : Φ ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h) =
      koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) f) ≫
        (ChainComplex.single₀ (ModuleCat.{u} A)).map gZ := by
    apply HomologicalComplex.Hom.ext
    funext n
    by_cases hn : n = 0
    · subst hn
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero]
      apply ULift.ext
      show ULift.down (((koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) h)).f 0) ((Φ.f 0) y)) =
        ULift.down (gZ.hom (((koszulAugmentationChainMap A (Fin c → A)
          (dotProductEquiv A (Fin c) f)).f 0) y))
      rw [← haug y]
      rfl
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ n hn).eq_of_tgt _ _
  have hcomm : (isoKf.hom ≫ Φ ≫ isoKh.inv) ≫ resh.π =
      resf.π ≫ (ChainComplex.single₀ (ModuleCat.{u} A)).map gZ := by
    have h2 : isoKh.inv ≫ isoKh.hom = 𝟙 _ := by simp
    calc (isoKf.hom ≫ Φ ≫ isoKh.inv) ≫ resh.π
        = isoKf.hom ≫ (Φ ≫ koszulAugmentationChainMap A (Fin c → A)
            (dotProductEquiv A (Fin c) h)) := by
          rw [hπh]
          calc (isoKf.hom ≫ Φ ≫ isoKh.inv) ≫ (isoKh.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h))
              = isoKf.hom ≫ (Φ ≫ (isoKh.inv ≫ (isoKh.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h)))) := by
                simp only [Category.assoc]
            _ = isoKf.hom ≫ (Φ ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h)) :=
                congrArg (fun φ => isoKf.hom ≫ (Φ ≫ φ))
                  ((Category.assoc _ _ _).symm.trans (by rw [h2, Category.id_comp]))
      _ = isoKf.hom ≫ (koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) f) ≫
            (ChainComplex.single₀ (ModuleCat.{u} A)).map gZ) := by rw [hchain]
      _ = resf.π ≫ (ChainComplex.single₀ (ModuleCat.{u} A)).map gZ := by
          rw [hπf, Category.assoc]
  have hdetmap : (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)).comp
        (exteriorPower.map c u) =
      (LinearMap.det u) • LinearMap.smulRight
        (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A) := by
    apply (Module.Basis.exteriorPower c (Pi.basisFun A (Fin c))).ext
    intro s
    have hs : s = topS := Subsingleton.elim s topS
    rw [hs, exteriorPower.basis_apply]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul,
      exteriorPower.basis_apply, exteriorPower.ιMultiDual_apply_diag, mul_one, one_mul]
    show (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS)
        (exteriorPower.map c u (exteriorPower.ιMulti A c
          ((Pi.basisFun A (Fin c)) ∘ Set.powersetCard.ofFinEmbEquiv.symm topS))) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
    have hmat : (Matrix.of fun i j => (Pi.basisFun A (Fin c)).coord
          (Set.powersetCard.ofFinEmbEquiv.symm topS j)
          ((u ∘ (Pi.basisFun A (Fin c)) ∘ Set.powersetCard.ofFinEmbEquiv.symm topS) i)) =
        ((Matrix.transpose (LinearMap.toMatrix (Pi.basisFun A (Fin c)) (Pi.basisFun A (Fin c)) u)).submatrix
          (Set.powersetCard.ofFinEmbEquiv.symm topS) (Set.powersetCard.ofFinEmbEquiv.symm topS)) := by
      ext i j
      simp [LinearMap.toMatrix_apply]
    rw [hmat, hdetperm, Matrix.det_transpose, LinearMap.det_toMatrix]
  have hξZ : (Abelian.Ext.mk₀ gZ).comp
        (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS)) (zero_add c) =
      (LinearMap.det u) • (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
        (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS)) := by
    have hmap : (isoKf.hom ≫ Φ ≫ isoKh.inv).f c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) =
        isoKf.hom.f c ≫ ModuleCat.ofHom ((LinearMap.det u) • LinearMap.smulRight
          (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) := by
      have h2 : isoKh.inv.f c ≫ isoKh.hom.f c = 𝟙 _ := by
        have h3 := congrArg (fun Φ' : TauCeti.koszulComplex (dotProductEquiv A (Fin c) h) ⟶
          TauCeti.koszulComplex (dotProductEquiv A (Fin c) h) => Φ'.f c) (Iso.inv_hom_id isoKh)
        simpa using h3
      calc (isoKf.hom ≫ Φ ≫ isoKh.inv).f c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          = isoKf.hom.f c ≫ (Φ.f c ≫ (isoKh.inv.f c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))))) := by
            simp only [HomologicalComplex.comp_f, Category.assoc]
        _ = isoKf.hom.f c ≫ (Φ.f c ≫ ((isoKh.inv.f c ≫ isoKh.hom.f c) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))) :=
            congrArg (fun φ => isoKf.hom.f c ≫ (Φ.f c ≫ φ))
              (Category.assoc _ _ _).symm
        _ = isoKf.hom.f c ≫ (Φ.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) := by
            rw [h2]
            exact congrArg (fun φ => isoKf.hom.f c ≫ (Φ.f c ≫ φ)) (Category.id_comp _)
        _ = isoKf.hom.f c ≫ (ModuleCat.ofHom (exteriorPower.map c u) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) :=
            congrArg (fun φ => isoKf.hom.f c ≫ (φ ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))))
              (show Φ.f c = ModuleCat.ofHom (exteriorPower.map c u) from
                TauCeti.koszulComplex.map_f u heq c)
        _ = isoKf.hom.f c ≫ ModuleCat.ofHom ((LinearMap.det u) • LinearMap.smulRight
              (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) :=
            congrArg (isoKf.hom.f c ≫ ·) (show ModuleCat.ofHom (exteriorPower.map c u) ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) =
              ModuleCat.ofHom ((LinearMap.det u) • LinearMap.smulRight
                (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) from by
              rw [← ModuleCat.ofHom_comp, hdetmap])
    have hg1f : (LinearMap.det u) • (isoKf.hom.f c ≫ ModuleCat.ofHom
          (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) =
        isoKf.hom.f c ≫ ModuleCat.ofHom ((LinearMap.det u) • LinearMap.smulRight
          (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) := by
      calc (LinearMap.det u) • (isoKf.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          = isoKf.hom.f c ≫ ((LinearMap.det u) • ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) :=
            (Linear.comp_smul _ _ _ _ _ _).symm
        _ = isoKf.hom.f c ≫ ModuleCat.ofHom ((LinearMap.det u) • LinearMap.smulRight
              (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) := by
            congr 1
    rw [ProjectiveResolution.mk₀_comp_extMk _ _ _ _
      (⟨isoKf.hom ≫ Φ ≫ isoKh.inv, congrArg (fun Ψ => Ψ.f 0) hcomm⟩ : resf.Hom resh gZ),
      ProjectiveResolution.smul_extMk]
    congr 1
  have hsymmf : ∀ a, eIJf.symm (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := by
    intro a
    apply eIJf.injective
    rw [LinearEquiv.apply_symm_apply, heIJf a]
  have hsymmh : ∀ a, eIJh.symm (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := by
    intro a
    apply eIJh.injective
    rw [LinearEquiv.apply_symm_apply, heIJh a]
  have hι : ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
      eIJf.symm.toLinearMap) ≫ gZ =
      ModuleCat.ofHom ((ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
      eIJh.symm.toLinearMap) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply ULift.ext
    show q (eIJf.symm (Ideal.Quotient.mk _ a)) =
      ULift.down.{u, u} (ULift.up.{u, u} (eIJh.symm (Ideal.Quotient.mk _ a)))
    rw [hsymmf a, hsymmh a, hq a]
  refine ⟨Ideal.Quotient.mk _ (LinearMap.det u), ?_, ?_⟩
  · calc Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap)))
          A (ModuleCat.of A A) (zero_add c)
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS))
        = (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
              eIJf.symm.toLinearMap))).comp
            ((Abelian.Ext.mk₀ gZ).comp
              (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
                (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS)) (zero_add c))
            (zero_add c) := by
          show (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
                eIJh.symm.toLinearMap))).comp _ (zero_add c) = _
          rw [Abelian.Ext.mk₀_comp_mk₀_assoc, hι]
      _ = (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
              eIJf.symm.toLinearMap))).comp
            ((LinearMap.det u) • (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
              (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))) (zero_add c) := by
          rw [hξZ]
      _ = (LinearMap.det u) • (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
                eIJf.symm.toLinearMap)))
            A (ModuleCat.of A A) (zero_add c)
            (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
              (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))) :=
          Abelian.Ext.comp_smul _ _ _ _
      _ = Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((((Ideal.Quotient.mk _ (LinearMap.det u)) • LinearMap.id :
                (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
                  (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
            A (ModuleCat.of A A) (zero_add c)
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := A)
                    (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
                  eIJf.symm.toLinearMap)))
              A (ModuleCat.of A A) (zero_add c)
              (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
                (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))) :=
          (extPrecompQuotientMk_smul (A ⧸ Ideal.ofList (List.ofFn f)) (LinearMap.det u) _).symm
  · have hcot : ∀ (a : A) (x : (Ideal.ofList (List.ofFn f)).Cotangent),
        (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • x = a • x := fun a x =>
      TauCeti.quotient_mk_smul_of_isScalarTower a x
    have hmem : ∀ i, h i ∈ Ideal.ofList (List.ofFn f) := fun i => hI ▸ Ideal.subset_span (by
      change h i ∈ List.ofFn h
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩)
    have hfmem : ∀ i, f i ∈ Ideal.ofList (List.ofFn f) := fun i => Ideal.subset_span (by
      change f i ∈ List.ofFn f
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩)
    have hfk : ∀ k, f k = ∑ l, (u ((Pi.basisFun A (Fin c)) k)) l * h l := by
      intro k
      have h1 : (dotProductEquiv A (Fin c) h) (u ((Pi.basisFun A (Fin c)) k)) = f k := by
        have h2 := LinearMap.congr_fun heq ((Pi.basisFun A (Fin c)) k)
        simpa [dotProductEquiv_apply_apply, Pi.basisFun_apply, dotProduct, Pi.single_apply] using h2
      rw [dotProductEquiv_apply_apply] at h1
      simp only [dotProduct] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_comm]
    have hbfrel : ∀ k, bf k = ∑ l, (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) k)) l)) • bh l := by
      intro k
      have hsum : (∑ l, (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) k)) l)) • bh l) =
          (Ideal.ofList (List.ofFn f)).toCotangent ⟨f k, hfmem k⟩ := by
        calc (∑ l, (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) k)) l)) • bh l)
            = ∑ l, ((u ((Pi.basisFun A (Fin c)) k)) l) •
                (Ideal.ofList (List.ofFn f)).toCotangent ⟨h l, hmem l⟩ := by
              apply Finset.sum_congr rfl
              intro l _
              rw [hbh l, hcot]
          _ = (Ideal.ofList (List.ofFn f)).toCotangent
                (∑ l, ((u ((Pi.basisFun A (Fin c)) k)) l) • (⟨h l, hmem l⟩ :
                  Ideal.ofList (List.ofFn f))) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro l _
              rw [map_smul]
          _ = (Ideal.ofList (List.ofFn f)).toCotangent ⟨f k, hfmem k⟩ := by
              congr 1
              apply Subtype.ext
              simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
              exact (hfk k).symm
      rw [hbf k, hsum]
    have hcoord : ∀ i j, bh.coord j (bf i) =
        Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) i)) j) := by
      intro i j
      rw [hbfrel i, map_sum]
      simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Finsupp.single_apply, hlj]
      · simp
    have hdvolf : (Module.Basis.exteriorPower c bf).dualBasis topS =
        exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS := by
      apply (Module.Basis.exteriorPower c bf).ext
      intro s
      have hs : s = topS := Subsingleton.elim s topS
      subst hs
      simp [exteriorPower.basis_apply, exteriorPower.ιMultiDual_apply_diag]
    calc exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS
        = ((Module.Basis.exteriorPower c bf).dualBasis.repr
            (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS) topS) •
          ((Module.Basis.exteriorPower c bf).dualBasis topS) := by
          rw (occs := [1]) [← Module.Basis.sum_repr ((Module.Basis.exteriorPower c bf).dualBasis)
            (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS)]
          refine Finset.sum_eq_single (f := fun s =>
            ((Module.Basis.exteriorPower c bf).dualBasis.repr
              (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS) s) •
              ((Module.Basis.exteriorPower c bf).dualBasis s)) topS ?_ ?_
          · intro b _ hb
            exact (hb (Subsingleton.elim b topS)).elim
          · intro hmem
            exact (hmem (Finset.mem_univ topS)).elim
      _ = (Ideal.Quotient.mk _ (LinearMap.det u)) •
          exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS := by
          rw [hdvolf]
          congr 1
          rw [Module.Basis.dualBasis_repr, exteriorPower.basis_apply]
          show exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS
              (exteriorPower.ιMulti (A ⧸ Ideal.ofList (List.ofFn f)) c
                (bf ∘ Set.powersetCard.ofFinEmbEquiv.symm topS)) = _
          rw [exteriorPower.ιMultiDual_apply_ιMulti]
          have hmat : (Matrix.of fun i j => bh.coord (Set.powersetCard.ofFinEmbEquiv.symm topS j)
                (bf (Set.powersetCard.ofFinEmbEquiv.symm topS i))) =
              ((Matrix.transpose (Matrix.of fun l k => Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) k)) l))).submatrix
                (Set.powersetCard.ofFinEmbEquiv.symm topS)
                (Set.powersetCard.ofFinEmbEquiv.symm topS)) := by
            ext i j
            simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
            exact hcoord _ _
          simp only [Function.comp_apply]
          rw [hmat]
          have hmap : (Matrix.of fun l k => Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) ((u ((Pi.basisFun A (Fin c)) k)) l)) =
              (LinearMap.toMatrix (Pi.basisFun A (Fin c)) (Pi.basisFun A (Fin c)) u).map
                (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f))) := by
            ext l k
            simp [LinearMap.toMatrix_apply]
          exact (hdetperm _ _).trans ((Matrix.det_transpose _).trans (by
            rw [hmap]
            exact (RingHom.map_det (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))
              (LinearMap.toMatrix (Pi.basisFun A (Fin c)) (Pi.basisFun A (Fin c)) u)).symm.trans
              (congrArg _ (LinearMap.det_toMatrix (Pi.basisFun A (Fin c)) u))))

/-- The combined equivalence `Ext^c_A(P, L) ≃ (Hom_B(P, B) ⊗[B] D) ⊗[A] L` built from the
precomposition and postcomposition equivalences. -/
private noncomputable def extFamilyEquiv {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [Module.Invertible (A ⧸ I) P] :
    (letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
      Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c ≃ₗ[A]
        ((((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) ⊗[A] L)) :=
  ((TensorProduct.congr (Classical.choose (extPrecompEquivOfFundamental D e he P))
    (LinearEquiv.refl A L)).trans
    (Classical.choose (extPostcompEquiv P L))).symm

/-- The pure-tensor formula for the combined equivalence. -/
private theorem extFamilyEquiv_tmul {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [Module.Invertible (A ⧸ I) P]
    (lam : P →ₗ[A ⧸ I] (A ⧸ I)) (d : D) (l : L) :
    (extFamilyEquiv D e he L P).symm ((lam ⊗ₜ[A ⧸ I] d) ⊗ₜ[A] l) =
      Abelian.Ext.postcompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
        (ModuleCat.of A P) (add_zero c)
        (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (lam.restrictScalars A))) A
          (ModuleCat.of A A) (zero_add c) (e d)) := by
  have h1 := Classical.choose_spec (extPrecompEquivOfFundamental D e he P)
  have h2 := Classical.choose_spec (extPostcompEquiv (A := A) (c := c) P L)
  show (Classical.choose (extPostcompEquiv (A := A) (c := c) P L))
      ((TensorProduct.congr (Classical.choose (extPrecompEquivOfFundamental D e he P))
        (LinearEquiv.refl A L)) ((lam ⊗ₜ[A ⧸ I] d) ⊗ₜ[A] l)) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, h1, h2]

/-- The fundamental class for one weakly regular sequence gives a basis of the top Ext group
over the quotient. -/
private theorem koszulTopExtBasisEquiv {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (resf : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))))))
    (isoKf : resf.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) f))
    (eIJf : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (heIJf : ∀ a, eIJf (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a)
    (topS : Set.powersetCard (Fin c) c) :
    ∃ θB : (letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c;
        (A ⧸ Ideal.ofList (List.ofFn f)) ≃ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
          Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c),
      θB 1 = Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          ((ULift.moduleEquiv (R := A)
              (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
            eIJf.symm.toLinearMap)))
        A (ModuleCat.of A A) (zero_add c)
        (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS)) := by
  classical
  let ξZf := resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
      (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
    (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS)
  let isoB : ((A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A]
      ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))) :=
    (ULift.moduleEquiv (R := A)
      (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
      eIJf.symm.toLinearMap
  let isoB' : (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) →ₗ[A]
      (A ⧸ Ideal.ofList (List.ofFn f))) :=
    eIJf.toLinearMap.comp
      (ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).toLinearMap
  let ξf := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
    (ModuleCat.of A A) (zero_add c) ξZf
  obtain ⟨hgenZ, hannZ, hfaithZ⟩ := koszulTopExtGen f resf isoKf topS
  have hsymm : ∀ a, eIJf.symm (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := by
    intro a
    apply eIJf.injective
    rw [LinearEquiv.apply_symm_apply, heIJf a]
  have hiso1 : isoB' ∘ₗ isoB = LinearMap.id := by
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    show eIJf (ULift.down.{u, u} (ULift.up.{u, u} (eIJf.symm (Ideal.Quotient.mk _ a)))) =
      Ideal.Quotient.mk _ a
    rw [hsymm a]
    exact heIJf a
  have hiso2 : isoB ∘ₗ isoB' = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨b⟩ := z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply ULift.ext
    show eIJf.symm (eIJf (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ a
    rw [LinearEquiv.symm_apply_apply]
  have hpreiso : ∀ y : Abelian.Ext
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))))
        (ModuleCat.of A A) c,
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
          (ModuleCat.of A A) (zero_add c)
          (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
            (ModuleCat.of A A) (zero_add c) y) = y := by
    intro y
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)).comp y (zero_add c)) (zero_add c) = y
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← ModuleCat.ofHom_comp, hiso2]
    simp
  have hpreiso' : ∀ y : Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f)))
        (ModuleCat.of A A) c,
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
          (ModuleCat.of A A) (zero_add c)
          (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
            (ModuleCat.of A A) (zero_add c) y) = y := by
    intro y
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')).comp y (zero_add c)) (zero_add c) = y
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← ModuleCat.ofHom_comp, hiso1]
    simp
  letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c
  haveI := extIsScalarTowerB (A := A) (I := Ideal.ofList (List.ofFn f)) (c := c)
    (A ⧸ Ideal.ofList (List.ofFn f))
  let θBmap : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
      Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c :=
    { toFun := fun b => b • ξf
      map_add' := fun b₁ b₂ => add_smul b₁ b₂ ξf
      map_smul' := fun b₁ b₂ => mul_smul b₁ b₂ ξf }
  have hθsurj : Function.Surjective θBmap := by
    intro y
    obtain ⟨a, ha⟩ := hgenZ (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
      (ModuleCat.of A A) (zero_add c) y)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    simp only [θBmap]
    show (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = y
    rw [show (Ideal.Quotient.mk _ a) • ξf = a • ξf from
      extPrecompQuotientMk_smul (A ⧸ Ideal.ofList (List.ofFn f)) a ξf]
    show a • Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
        (ModuleCat.of A A) (zero_add c) ξZf = y
    rw [← map_smul, ← ha]
    exact hpreiso' y
  have hθinj : Function.Injective θBmap := by
    intro b₁ b₂ hb
    have key : ∀ b : A ⧸ Ideal.ofList (List.ofFn f), θBmap b = 0 → b = 0 := by
      intro b hb0
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hb0' : (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = 0 := hb0
      have h1 : a • ξZf = 0 := by
        have h3 : Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
            (ModuleCat.of A A) (zero_add c) ((Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf) = a • ξZf := by
          rw [show (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = a • ξf from
            extPrecompQuotientMk_smul (A ⧸ Ideal.ofList (List.ofFn f)) a ξf]
          show Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
              (ModuleCat.of A A) (zero_add c)
              (a • Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
                (ModuleCat.of A A) (zero_add c) ξZf) = a • ξZf
          rw [← map_smul, hpreiso]
        rw [hb0'] at h3
        simpa using h3.symm
      have hmem : a ∈ Ideal.ofList (List.ofFn f) := by
        have h2 := hfaithZ a h1
        rwa [koszulSequenceIdeal_eq_functionalRange] at h2
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hsub : θBmap (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
    exact sub_eq_zero.mp (key _ hsub)
  refine ⟨LinearEquiv.ofBijective θBmap ⟨hθinj, hθsurj⟩, ?_⟩
  show θBmap 1 = ξf
  show (1 : A ⧸ Ideal.ofList (List.ofFn f)) • ξf = ξf
  exact one_smul _ _

private theorem extFamilyEquiv_precomp_natural {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P]
      [IsScalarTower A (A ⧸ I) P]
      [Module.Invertible (A ⧸ I) P]
      (P' : Type u) [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P']
      [IsScalarTower A (A ⧸ I) P']
      [Module.Invertible (A ⧸ I) P']
      (e' : P ≃ₗ[A ⧸ I] P')
      (t : @TensorProduct A _ (((P' →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) L _ _ (Module.compHom (((P' →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I)) _):
      (extFamilyEquiv D e he L P).symm
          (TensorProduct.map (@LinearMap.restrictScalars A (A ⧸ I) _ _ _ _ _ _ _ _ _ _
            ⟨fun g a x => g.map_smul (Ideal.Quotient.mk _ a) x⟩
            (TensorProduct.map (LinearMap.lcomp _ _ e'.toLinearMap) LinearMap.id)) LinearMap.id t) =
        Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
          (ModuleCat.of A L) (zero_add c) ((extFamilyEquiv D e he L P').symm t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
    | tmul y l =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
      | tmul lam' d =>
        simp only [LinearMap.restrictScalars_apply, TensorProduct.map_tmul, LinearMap.lcomp_apply,
          LinearMap.id_apply, extFamilyEquiv_tmul]
        show ((Abelian.Ext.mk₀ (ModuleCat.ofHom ((lam'.comp e'.toLinearMap).restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c) =
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))).comp
            (((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
              (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)) (zero_add c)
        rw [LinearMap.restrictScalars_comp, ModuleCat.ofHom_comp,
          ← Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.comp_assoc_of_third_deg_zero]
      | add y₁ y₂ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]
    | add t₁ t₂ ih1 ih2 => simp only [map_add, ih1, ih2]

private theorem extFamilyEquiv_postcomp_natural {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P]
      [IsScalarTower A (A ⧸ I) P]
      [Module.Invertible (A ⧸ I) P]
      (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
      (ψ : L ≃ₗ[A] L')
      (t : @TensorProduct A _ (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) L _ _ (Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I)) _):
      (extFamilyEquiv D e he L' P).symm (TensorProduct.map LinearMap.id ψ.toLinearMap t) =
        Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
          (ModuleCat.of A P) (add_zero c) ((extFamilyEquiv D e he L P).symm t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
    | tmul y l =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
      | tmul lam' d =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, extFamilyEquiv_tmul, extFamilyEquiv_tmul]
        show ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) (ψ l)))) (add_zero c) =
          (((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) (add_zero c)
        rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
          Abelian.Ext.mk₀_comp_mk₀, ← ModuleCat.ofHom_comp, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
        congr 1
        congr 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        simp [map_smul]
      | add y₁ y₂ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]
    | add t₁ t₂ ih1 ih2 => simp only [map_add, ih1, ih2]

private theorem koszulTopExtClassPostcomp {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (h : Fin c → A) (topS : Set.powersetCard (Fin c) c)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (resh : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))
    (isoKh : resh.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h))
    (eIJh : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (l : L) (hf0 : resh.complex.d (c + 1) c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
        (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0) :
Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap)))
          A (ModuleCat.of A L) (zero_add c)
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
            (c + 1) rfl hf0) =
        Abelian.Ext.postcompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) A
          (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (add_zero c)
          (Abelian.Ext.precompOfLinear
            (Abelian.Ext.mk₀ (ModuleCat.ofHom
              ((ULift.moduleEquiv (R := A)
                  (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
                eIJh.symm.toLinearMap)))
            A (ModuleCat.of A A) (zero_add c)
            (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
                (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
              (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS))) := by
      show (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap))).comp
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
            (c + 1) rfl hf0) (zero_add c) =
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap))).comp
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS)) (zero_add c)).comp
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, ProjectiveResolution.extMk_comp_mk₀]
      congr 2
      calc isoKh.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)
          = isoKh.hom.f c ≫ (ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) ≫
            ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l)) := by
            congr 1
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            show (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) x • l =
              (LinearMap.smulRight (1 : A →ₗ[A] A) l)
                ((LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)) x)
            simp only [LinearMap.smulRight_apply, Module.End.one_apply, smul_eq_mul, mul_one]
        _ = (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) ≫
            ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l) :=
            (Category.assoc _ _ _).symm

private theorem koszulTopExtFormula {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (bf : Module.Basis (Fin c) (A ⧸ Ideal.ofList (List.ofFn f)) (Ideal.ofList (List.ofFn f)).Cotangent)
    (hbf : ∀ i, bf i = (Ideal.ofList (List.ofFn f)).toCotangent ⟨f i, by
      apply Ideal.subset_span
      change f i ∈ List.ofFn f
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩⟩)
    (resf : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))))))
    (isoKf : resf.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) f))
    (hπf : resf.π = isoKf.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) f))
    (eIJf : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (heIJf : ∀ a, eIJf (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a)
    (topS : Set.powersetCard (Fin c) c)
    (μ : (letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c;
      (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) ≃ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
        Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c))
    (e : (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ Ideal.ofList (List.ofFn f)) (d : (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f))))), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
              (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (heμ : ∀ d, e d = μ d)
    (hμ : μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          ((ULift.moduleEquiv (R := A)
              (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
            eIJf.symm.toLinearMap)))
        A (ModuleCat.of A A) (zero_add c)
        (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
          (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS)))
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (h : Fin c → A)
    (hw : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn h))
    (hI : Ideal.ofList (List.ofFn h) = Ideal.ofList (List.ofFn f)) :
    (letI := Module.compHom (((A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
        (A ⧸ Ideal.ofList (List.ofFn f))) ⊗[A ⧸ Ideal.ofList (List.ofFn f)] (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))))
      (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)));
    letI := IsScalarTower.of_compHom A (A ⧸ Ideal.ofList (List.ofFn f)) (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))));
    ∃ bh : Module.Basis (Fin c) (A ⧸ Ideal.ofList (List.ofFn f)) (Ideal.ofList (List.ofFn f)).Cotangent,
      (∀ i, bh i = (Ideal.ofList (List.ofFn f)).toCotangent ⟨h i, by
        have hmem : h i ∈ Ideal.ofList (List.ofFn h) := by
          apply Ideal.subset_span
          change h i ∈ List.ofFn h
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩
        rwa [hI] at hmem⟩) ∧
      ∃ (eIJh : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))) ≃ₗ[A]
          A ⧸ Ideal.ofList (List.ofFn f))
        (resh : ProjectiveResolution
          (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h))))))
        (isoKh : resh.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) h)),
        (∀ a, eIJh (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a) ∧
        resh.π = isoKh.hom ≫ koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) h) ∧
        (∀ (l : L), resh.complex.d (c + 1) c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0) ∧
        ∀ (l : L) (hf0 : resh.complex.d (c + 1) c ≫ (isoKh.hom.f c ≫ ModuleCat.ofHom
            (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l)) = 0),
          (extFamilyEquiv (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he L (A ⧸ Ideal.ofList (List.ofFn f)))
            (Abelian.Ext.precompOfLinear
              (Abelian.Ext.mk₀ (ModuleCat.ofHom
                ((ULift.moduleEquiv (R := A)
                    (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
                  eIJh.symm.toLinearMap)))
              A (ModuleCat.of A L) (zero_add c)
              (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
                  (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) l))
                (c + 1) rfl hf0)) =
            ((LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))) ⊗ₜ[A ⧸ Ideal.ofList (List.ofFn f)]
              (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS)) ⊗ₜ[A] l) := by
    letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c
    haveI towerExt := extIsScalarTowerB (A := A) (I := Ideal.ofList (List.ofFn f)) (c := c)
      (A ⧸ Ideal.ofList (List.ofFn f))
    letI : Module A (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) :=
      Module.compHom _ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))
    letI := IsScalarTower.of_compHom A (A ⧸ Ideal.ofList (List.ofFn f)) (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))))
    obtain ⟨bh, hbh⟩ := weaklyRegularCotangentBasisOfIdealEq h hw hI
    obtain ⟨resh, isoKh, hπh⟩ := koszulProjectiveResolutionOfWeaklyRegular h hw
    obtain ⟨eIJh, heIJh⟩ := koszulQuotientEquivOfIdealEq h hI
    obtain ⟨δ, hξh, hdvol⟩ := koszulTopExtClass_comp f h hf hw hI bf bh hbf hbh resf resh isoKf isoKh
      hπf hπh eIJf eIJh heIJf heIJh topS
    refine ⟨bh, hbh, eIJh, resh, isoKh, heIJh, hπh,
      fun l => koszulTopDifferentialComp_eq_zero h resh isoKh L l topS, fun l hf0 => ?_⟩
    have hμh : μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS) =
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) h)))).symm.toLinearMap.comp
              eIJh.symm.toLinearMap)))
          A (ModuleCat.of A A) (zero_add c)
          (resh.extMk (isoKh.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero h resh isoKh A 1 topS)) := by
      rw [hdvol, map_smul, hμ]
      exact hξh.symm
    have hclass := koszulTopExtClassPostcomp f h topS L resh isoKh eIJh l hf0
    rw [show (extFamilyEquiv (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he L (A ⧸ Ideal.ofList (List.ofFn f))) =
        (extFamilyEquiv (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he L (A ⧸ Ideal.ofList (List.ofFn f))).symm.symm from rfl,
      LinearEquiv.symm_apply_eq]
    rw [hclass, extFamilyEquiv_tmul]
    congr 1
    rw [← hμh, heμ]
    show μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS) =
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((LinearMap.id).restrictScalars A))) A
        (ModuleCat.of A A) (zero_add c)
        (μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bh topS))
    simp

private theorem extFamilyEquiv_natural_module {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [Module.Invertible (A ⧸ I) P]
    (P' : Type u) [AddCommGroup P'] [Module (A ⧸ I) P'] [Module A P'] [IsScalarTower A (A ⧸ I) P']
    [Module.Invertible (A ⧸ I) P']
    (e' : P ≃ₗ[A ⧸ I] P') (x : Abelian.Ext (ModuleCat.of A P') (ModuleCat.of A L) c) :
    (letI := Module.compHom (((P' →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
     letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
     TensorProduct.map (@LinearMap.restrictScalars A (A ⧸ I) _ _ _ _ _ _ _ _ _ _
        ⟨fun g a x => g.map_smul (Ideal.Quotient.mk I a) x⟩
        (TensorProduct.map (LinearMap.lcomp _ _ e'.toLinearMap) LinearMap.id)) LinearMap.id
        ((extFamilyEquiv D e he L P') x) =
      (extFamilyEquiv D e he L P)
        (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
          (ModuleCat.of A L) (zero_add c) x)) := by
    apply (extFamilyEquiv D e he L P).symm.injective
    calc (extFamilyEquiv D e he L P).symm (TensorProduct.map _ _ ((extFamilyEquiv D e he L P') x))
        = Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
            (ModuleCat.of A L) (zero_add c)
            ((extFamilyEquiv D e he L P').symm ((extFamilyEquiv D e he L P') x)) :=
          extFamilyEquiv_precomp_natural D e he L P P' e' _
      _ = Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
            (ModuleCat.of A L) (zero_add c) x := by
          rw [LinearEquiv.symm_apply_apply]
      _ = (extFamilyEquiv D e he L P).symm (((extFamilyEquiv D e he L P).symm).symm
            (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
              (ModuleCat.of A L) (zero_add c) x)) := by
          rw [LinearEquiv.apply_symm_apply]

private theorem extFamilyEquiv_natural_line {A : Type u} [CommRing A] {I : Ideal A} {c : ℕ}
    (D : Type u) [AddCommGroup D] [Module (A ⧸ I) D] [Module A D] [IsScalarTower A (A ⧸ I) D]
    (e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) c)
    (he : ∀ (b : A ⧸ I) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ I) →ₗ[A ⧸ I] (A ⧸ I)).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d))
    (P : Type u) [AddCommGroup P] [Module (A ⧸ I) P] [Module A P] [IsScalarTower A (A ⧸ I) P]
    [Module.Invertible (A ⧸ I) P]
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
    (ψ : L ≃ₗ[A] L') (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) :
    (letI := Module.compHom (((P →ₗ[A ⧸ I] (A ⧸ I)) ⊗[A ⧸ I] D)) (Ideal.Quotient.mk I);
     TensorProduct.map LinearMap.id ψ.toLinearMap ((extFamilyEquiv D e he L P) x) =
      (extFamilyEquiv D e he L' P)
        (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
          (ModuleCat.of A P) (add_zero c) x)) := by
    apply (extFamilyEquiv D e he L' P).symm.injective
    calc (extFamilyEquiv D e he L' P).symm (TensorProduct.map _ _ ((extFamilyEquiv D e he L P) x))
        = Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
            (ModuleCat.of A P) (add_zero c)
            ((extFamilyEquiv D e he L P).symm ((extFamilyEquiv D e he L P) x)) :=
          extFamilyEquiv_postcomp_natural D e he P L L' ψ _
      _ = Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
            (ModuleCat.of A P) (add_zero c) x := by
          rw [LinearEquiv.symm_apply_apply]
      _ = (extFamilyEquiv D e he L' P).symm (((extFamilyEquiv D e he L' P).symm).symm
            (Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
              (ModuleCat.of A P) (add_zero c) x)) := by
          rw [LinearEquiv.apply_symm_apply]


private theorem koszulTopExtFundamentalEquiv {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (bf : Module.Basis (Fin c) (A ⧸ Ideal.ofList (List.ofFn f)) (Ideal.ofList (List.ofFn f)).Cotangent)
    (hbf : ∀ i, bf i = (Ideal.ofList (List.ofFn f)).toCotangent ⟨f i, by
      apply Ideal.subset_span
      change f i ∈ List.ofFn f
      rw [List.mem_ofFn']
      exact ⟨i, rfl⟩⟩)
    (resf : ProjectiveResolution
      (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))))))
    (isoKf : resf.complex ≅ TauCeti.koszulComplex (dotProductEquiv A (Fin c) f))
    (eIJf : (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) ≃ₗ[A]
      A ⧸ Ideal.ofList (List.ofFn f))
    (heIJf : ∀ a, eIJf (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a)
    (topS : Set.powersetCard (Fin c) c) :
    (letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c;
     letI := Module.compHom
       (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
         (A ⧸ Ideal.ofList (List.ofFn f)))) (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)));
     ∃ (μ : (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
          (A ⧸ Ideal.ofList (List.ofFn f)))) ≃ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
        Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c)
       (e : (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
          (A ⧸ Ideal.ofList (List.ofFn f)))) ≃ₗ[A]
        Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c),
       (∀ (b : A ⧸ Ideal.ofList (List.ofFn f))
          (d : (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
            (A ⧸ Ideal.ofList (List.ofFn f))))),
        e (b • d) = Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            (((b • LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
                (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
          A (ModuleCat.of A A) (zero_add c) (e d)) ∧ (∀ d, e d = μ d) ∧
       μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS) =
        Abelian.Ext.precompOfLinear
          (Abelian.Ext.mk₀ (ModuleCat.ofHom
            ((ULift.moduleEquiv (R := A)
                (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
              eIJf.symm.toLinearMap)))
          A (ModuleCat.of A A) (zero_add c)
          (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
              (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
            (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))) := by
  classical
  haveI : Unique (Set.powersetCard (Fin c) c) := ⟨⟨topS⟩, fun s => by
    show s = topS
    apply Subtype.ext
    have hs : s.val = Finset.univ :=
      Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq s])
    have ht : topS.val = Finset.univ :=
      Finset.eq_univ_of_card topS.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq topS])
    rw [hs, ht]⟩
  haveI : Subsingleton (Set.powersetCard (Fin c) c) := inferInstance
  let ξZf := resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom
      (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A)))
    (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS)
  let isoB : ((A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A]
      ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))) :=
    (ULift.moduleEquiv (R := A)
      (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp
      eIJf.symm.toLinearMap
  let isoB' : (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f))) →ₗ[A]
      (A ⧸ Ideal.ofList (List.ofFn f))) :=
    eIJf.toLinearMap.comp
      (ULift.moduleEquiv (R := A)
        (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).toLinearMap
  let ξf := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
    (ModuleCat.of A A) (zero_add c) ξZf
  obtain ⟨hgenZ, hannZ, hfaithZ⟩ := koszulTopExtGen f resf isoKf topS
  have hsymm : ∀ a, eIJf.symm (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a := by
    intro a
    apply eIJf.injective
    rw [LinearEquiv.apply_symm_apply, heIJf a]
  have hiso1 : isoB' ∘ₗ isoB = LinearMap.id := by
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    show eIJf (ULift.down.{u, u} (ULift.up.{u, u} (eIJf.symm (Ideal.Quotient.mk _ a)))) =
      Ideal.Quotient.mk _ a
    rw [hsymm a]
    exact heIJf a
  have hiso2 : isoB ∘ₗ isoB' = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨b⟩ := z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply ULift.ext
    show eIJf.symm (eIJf (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ a
    rw [LinearEquiv.symm_apply_apply]
  have hpreiso : ∀ y : Abelian.Ext
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))))
        (ModuleCat.of A A) c,
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
          (ModuleCat.of A A) (zero_add c)
          (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
            (ModuleCat.of A A) (zero_add c) y) = y := by
    intro y
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)).comp y (zero_add c)) (zero_add c) = y
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← ModuleCat.ofHom_comp, hiso2]
    simp
  have hpreiso' : ∀ y : Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f)))
        (ModuleCat.of A A) c,
      Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
          (ModuleCat.of A A) (zero_add c)
          (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
            (ModuleCat.of A A) (zero_add c) y) = y := by
    intro y
    show (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')).comp y (zero_add c)) (zero_add c) = y
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ← ModuleCat.ofHom_comp, hiso1]
    simp
  letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c
  haveI towerExt := extIsScalarTowerB (A := A) (I := Ideal.ofList (List.ofFn f)) (c := c)
    (A ⧸ Ideal.ofList (List.ofFn f))
  let θBmap : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
      Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c :=
    { toFun := fun b => b • ξf
      map_add' := fun b₁ b₂ => add_smul b₁ b₂ ξf
      map_smul' := fun b₁ b₂ => mul_smul b₁ b₂ ξf }
  have hθsurj : Function.Surjective θBmap := by
    intro y
    obtain ⟨a, ha⟩ := hgenZ (Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
      (ModuleCat.of A A) (zero_add c) y)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    simp only [θBmap]
    show (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = y
    rw [show (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = a • ξf from
      extPrecompQuotientMk_smul (A ⧸ Ideal.ofList (List.ofFn f)) a ξf]
    show a • Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
        (ModuleCat.of A A) (zero_add c) ξZf = y
    rw [← map_smul, ← ha]
    exact hpreiso' y
  have hθinj : Function.Injective θBmap := by
    intro b₁ b₂ hb
    have key : ∀ b : A ⧸ Ideal.ofList (List.ofFn f), θBmap b = 0 → b = 0 := by
      intro b hb0
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hb0' : (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = 0 := hb0
      have h1 : a • ξZf = 0 := by
        have h3 : Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
            (ModuleCat.of A A) (zero_add c) ((Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf) = a • ξZf := by
          rw [show (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) a) • ξf = a • ξf from
            extPrecompQuotientMk_smul (A ⧸ Ideal.ofList (List.ofFn f)) a ξf]
          show Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB')) A
              (ModuleCat.of A A) (zero_add c)
              (a • Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom isoB)) A
                (ModuleCat.of A A) (zero_add c) ξZf) = a • ξZf
          rw [← map_smul, hpreiso]
        rw [hb0'] at h3
        simpa using h3.symm
      have hmem : a ∈ Ideal.ofList (List.ofFn f) := by
        have h2 := hfaithZ a h1
        rwa [koszulSequenceIdeal_eq_functionalRange] at h2
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hsub : θBmap (b₁ - b₂) = 0 := by rw [map_sub, hb, sub_self]
    exact sub_eq_zero.mp (key _ hsub)
  let θB := LinearEquiv.ofBijective θBmap ⟨hθinj, hθsurj⟩
  let D : Type u := ((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c
    ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
    (A ⧸ Ideal.ofList (List.ofFn f)))
  let bD := (Module.Basis.exteriorPower c bf).dualBasis
  have hdvolf : bD topS = exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS := by
    apply (Module.Basis.exteriorPower c bf).ext
    intro s
    have hs : s = topS := Subsingleton.elim s topS
    subst hs
    simp [bD, exteriorPower.basis_apply, exteriorPower.ιMultiDual_apply_diag]
  let basisExt : Module.Basis (Set.powersetCard (Fin c) c) (A ⧸ Ideal.ofList (List.ofFn f))
      (Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c) :=
    (Module.Basis.singleton _ _).map θB
  have hbasisExt : basisExt topS = ξf := by
    show ((Module.Basis.singleton _ _).map θB) topS = ξf
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    show θBmap 1 = ξf
    show (1 : A ⧸ Ideal.ofList (List.ofFn f)) • ξf = ξf
    exact one_smul _ _
  let μ : D ≃ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
      Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c :=
    bD.equiv basisExt (Equiv.refl _)
  have hμ : μ (exteriorPower.ιMultiDual (A ⧸ Ideal.ofList (List.ofFn f)) c bf topS) = ξf := by
    rw [← hdvolf]
    show μ (bD topS) = ξf
    rw [Module.Basis.equiv_apply]
    exact hbasisExt
  letI : Module A D := Module.compHom D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))
  haveI towerD : @IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) D _ _
      ((Module.compHom D (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))).toDistribMulAction.toDistribSMul.toSMul) := by
    have hab : ∀ (a : A) (y : A ⧸ Ideal.ofList (List.ofFn f)),
        a • y = Ideal.Quotient.mk _ a * y := by
      intro a y
      obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Submodule.Quotient.mk_smul _ a y₀).symm.trans (by
        rw [smul_eq_mul]
        exact map_mul (Ideal.Quotient.mk _) a y₀)
    refine ⟨fun a b x => ?_⟩
    rw [hab a b]
    exact (smul_smul _ _ _).symm
  haveI compatDE := LinearMap.IsScalarTower.compatibleSMul (R := A)
    (S := (A ⧸ Ideal.ofList (List.ofFn f))) (M := D)
    (M₂ := Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f))) (ModuleCat.of A A) c)
  let e : D ≃ₗ[A] Abelian.Ext (ModuleCat.of A (A ⧸ Ideal.ofList (List.ofFn f)))
      (ModuleCat.of A A) c :=
    μ.restrictScalars A
  have he : ∀ (b : A ⧸ Ideal.ofList (List.ofFn f)) (d : D), e (b • d) =
      Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
              (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (e d) := by
    intro b d
    show μ (b • d) = Abelian.Ext.precompOfLinear
        (Abelian.Ext.mk₀ (ModuleCat.ofHom
          (((b • LinearMap.id : (A ⧸ Ideal.ofList (List.ofFn f)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
              (A ⧸ Ideal.ofList (List.ofFn f))).restrictScalars A))))
        A (ModuleCat.of A A) (zero_add c) (μ d)
    rw [map_smul μ b d]
    rfl
  have hnatP : ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
      (P' : Type u) [AddCommGroup P'] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P'] [Module A P']
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P']
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P']
      (e' : P ≃ₗ[A ⧸ Ideal.ofList (List.ofFn f)] P')
      (t : (letI := Module.compHom (((P' →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))) ⊗[A ⧸ Ideal.ofList (List.ofFn f)] D)) (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f))); (((P' →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))) ⊗[A ⧸ Ideal.ofList (List.ofFn f)] D) ⊗[A] L))),
      (extFamilyEquiv D e he L P).symm
          (TensorProduct.map (@LinearMap.restrictScalars A (A ⧸ Ideal.ofList (List.ofFn f)) _ _ _ _ _ _ _ _ _ _
            ⟨fun g a x => g.map_smul (Ideal.Quotient.mk _ a) x⟩
            (TensorProduct.map (LinearMap.lcomp _ _ e'.toLinearMap) LinearMap.id)) LinearMap.id t) =
        Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))) A
          (ModuleCat.of A L) (zero_add c) ((extFamilyEquiv D e he L P').symm t) := by
    intro L _ _ _ P _ _ _ _ _ P' _ _ _ _ _ e' t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
    | tmul y l =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
      | tmul lam' d =>
        simp only [LinearMap.restrictScalars_apply, TensorProduct.map_tmul, LinearMap.lcomp_apply,
          LinearMap.id_apply, extFamilyEquiv_tmul]
        show ((Abelian.Ext.mk₀ (ModuleCat.ofHom ((lam'.comp e'.toLinearMap).restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c) =
          (Abelian.Ext.mk₀ (ModuleCat.ofHom (e'.toLinearMap.restrictScalars A))).comp
            (((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
              (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)) (zero_add c)
        rw [LinearMap.restrictScalars_comp, ModuleCat.ofHom_comp,
          ← Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.comp_assoc_of_third_deg_zero]
      | add y₁ y₂ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]
    | add t₁ t₂ ih1 ih2 => simp only [map_add, ih1, ih2]
  have hnatL : ∀ (P : Type u) [AddCommGroup P] [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
      (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (L' : Type u) [AddCommGroup L'] [Module A L'] [Module.Invertible A L']
      (ψ : L ≃ₗ[A] L')
      (t : (letI := Module.compHom (((P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))) ⊗[A ⧸ Ideal.ofList (List.ofFn f)] D)) (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f))); (((P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))) ⊗[A ⧸ Ideal.ofList (List.ofFn f)] D) ⊗[A] L))),
      (extFamilyEquiv D e he L' P).symm (TensorProduct.map LinearMap.id ψ.toLinearMap t) =
        Abelian.Ext.postcompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) A
          (ModuleCat.of A P) (add_zero c) ((extFamilyEquiv D e he L P).symm t) := by
    intro P _ _ _ _ _ L _ _ _ L' _ _ _ ψ t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
    | tmul y l =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, Abelian.Ext.comp_zero]
      | tmul lam' d =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, extFamilyEquiv_tmul, extFamilyEquiv_tmul]
        show ((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) (ψ l)))) (add_zero c) =
          (((Abelian.Ext.mk₀ (ModuleCat.ofHom (lam'.restrictScalars A))).comp (e d) (zero_add c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.smulRight (1 : A →ₗ[A] A) l))) (add_zero c)).comp
            (Abelian.Ext.mk₀ (ModuleCat.ofHom ψ.toLinearMap)) (add_zero c)
        rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
          Abelian.Ext.mk₀_comp_mk₀, ← ModuleCat.ofHom_comp, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
        congr 1
        congr 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        simp [map_smul]
      | add y₁ y₂ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]
    | add t₁ t₂ ih1 ih2 => simp only [map_add, ih1, ih2]
  exact ⟨μ, e, he, fun d => rfl, hμ⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_family"]
theorem weaklyRegularTopExtFamily
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    Nonempty (KoszulTopExtFamily f) := by
  classical
  obtain ⟨bf, hbf⟩ := weaklyRegularCotangentBasisOfIdealEq f hf rfl
  obtain ⟨resf, isoKf, hπf⟩ := koszulProjectiveResolutionOfWeaklyRegular f hf
  obtain ⟨eIJf, heIJf⟩ := koszulQuotientEquivOfIdealEq f rfl
  let topS : Set.powersetCard (Fin c) c := ⟨Finset.univ, by
    rw [Set.powersetCard.mem_iff]
    simp⟩
  haveI : Unique (Set.powersetCard (Fin c) c) := ⟨⟨topS⟩, fun s => by
    show s = topS
    apply Subtype.ext
    have hs : s.val = Finset.univ :=
      Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq s])
    have ht : topS.val = Finset.univ :=
      Finset.eq_univ_of_card topS.val (by rw [Fintype.card_fin, Set.powersetCard.card_eq topS])
    rw [hs, ht]⟩
  haveI : Subsingleton (Set.powersetCard (Fin c) c) := inferInstance
  letI := extModuleB A (A ⧸ Ideal.ofList (List.ofFn f)) (A ⧸ Ideal.ofList (List.ofFn f)) c
  let ξf := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom ((ULift.moduleEquiv (R := A) (M := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) f)))).symm.toLinearMap.comp eIJf.symm.toLinearMap))) A (ModuleCat.of A A) (zero_add c)
    (resf.extMk (isoKf.hom.f c ≫ ModuleCat.ofHom (LinearMap.smulRight (exteriorPower.ιMultiDual A c (Pi.basisFun A (Fin c)) topS) (1 : A))) (c + 1) rfl (koszulTopDifferentialComp_eq_zero f resf isoKf A 1 topS))
  obtain ⟨μ, e, he, heμ, hμ⟩ := koszulTopExtFundamentalEquiv f hf bf hbf resf isoKf eIJf heIJf topS
  letI : Module A (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) :=
    Module.compHom _ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))
  letI := IsScalarTower.of_compHom A (A ⧸ Ideal.ofList (List.ofFn f)) (((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] (A ⧸ Ideal.ofList (List.ofFn f))))
  refine ⟨⟨fun L _ _ _ P _ _ _ _ _ => extFamilyEquiv (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he L P,
    fun L _ _ _ h hw hI => koszulTopExtFormula f hf bf hbf resf isoKf hπf eIJf heIJf topS μ e he heμ hμ L h hw hI,
    fun h h' _ _ hI hI' => koszulComparisonAugmentationOfWeaklyRegularGenerators f h h' hI hI',
    fun L _ _ _ P _ _ _ _ _ P' _ _ _ _ _ e' x => extFamilyEquiv_natural_module (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he L P P' e' x,
    fun L _ _ _ L' _ _ _ P _ _ _ _ _ ψ x => extFamilyEquiv_natural_line (((⋀[(A ⧸ Ideal.ofList (List.ofFn f))]^c ((Ideal.ofList (List.ofFn f)).Cotangent)) →ₗ[(A ⧸ Ideal.ofList (List.ofFn f))] (A ⧸ Ideal.ofList (List.ofFn f)))) e he P L L' ψ x⟩⟩


end HodgeAtoms
