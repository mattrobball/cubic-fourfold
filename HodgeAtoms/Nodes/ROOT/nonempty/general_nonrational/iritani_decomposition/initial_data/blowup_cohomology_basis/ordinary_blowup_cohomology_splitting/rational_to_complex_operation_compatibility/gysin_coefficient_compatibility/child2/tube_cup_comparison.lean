module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.oriented_real_vector_bundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.Relative
import SymplecticGeometry.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.child2.singular_relative_cup_empty_to_aw_cup

public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms


/-- Tube cup comparison (middle equality of `gysin_thom_class_formula`, with no bijectivity
or Gysin conclusion): the Thom map of `u` transported to `(M, M ∖ N)` along the tube and
excision is cup product with the normalized Thom class `τ` on the tubular neighborhood. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.child2.tube_cup_comparison"]
theorem gysin_tube_cup_comparison
    {E0 V0 H0 K0 N M : Type u} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    [FiniteDimensional ℝ E0] [NormedAddCommGroup V0] [NormedSpace ℝ V0]
    [FiniteDimensional ℝ V0] [TopologicalSpace H0] [TopologicalSpace K0]
    {I : ModelWithCorners ℝ E0 H0} {J : ModelWithCorners ℝ V0 K0}
    [TopologicalSpace N] [ChartedSpace H0 N]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) N] [T2Space N] [SecondCountableTopology N]
    [CompactSpace N] [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace K0 M]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SecondCountableTopology M]
    [J.Boundaryless]
    (emb : TauCeti.SmoothEmbedding I J ((⊤ : ℕ∞) : WithTop ℕ∞) N M)
    (hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ V0 - Module.finrank ℝ E0)
    (normalOrientation :
      letI : ∀ y : N, FiniteDimensional ℝ (emb.isImmersion.NormalSpace y hn) := fun y => by
        change FiniteDimensional ℝ
          (TangentSpace J (emb y) ⧸ emb.isImmersion.tangentRange y hn)
        infer_instance
      letI : FiberBundle (EuclideanSpace ℝ (Fin 2))
          (fun y : N => emb.isImmersion.NormalSpace y hn) :=
        emb.normalSpaceFiberBundle hn hdim
      letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2))
          (fun y : N => emb.isImmersion.NormalSpace y hn) :=
        emb.normalSpaceVectorBundle hn hdim
      HodgeAtoms.OrientedRealVectorBundle N (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) (Fin 2)) :
    letI : FiberBundle (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) :=
      emb.normalSpaceFiberBundle hn hdim
    letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) :=
      emb.normalSpaceVectorBundle hn hdim
    let E : N → Type u := fun y : N => emb.isImmersion.NormalSpace y hn
    ∀ (K : Type u) [CommRing K] (n : ℕ)
      (Ut : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) (toFun : Ut → M)
      (hTub : TauCeti.IsTubularNeighborhood (⇑emb) Ut toFun),
      let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of M) (Set.range ⇑emb)ᶜ
      let Q : TopPair.{u} := TopPair.ofSubset (X := TopCat.of ↥Ut) {v : Ut | v.1.2 ≠ 0}
      let incE : Q ⟶ TauCeti.thomPair.{u} (EuclideanSpace ℝ (Fin 2)) E :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv)
      let tubMap : Q ⟶ P :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
          (fun v hv ⟨x, hx⟩ ↦
            (TauCeti.zeroSectionCompl_eq_compl_range (F := EuclideanSpace ℝ (Fin 2)) (E := E) ▸
              TauCeti.mem_zeroSectionCompl.2 hv)
              ⟨x, congrArg Subtype.val
                (hTub.isOpenEmbedding.injective ((hTub.map_zeroSection x).trans hx))⟩)
      let UM : Set M := Set.range toFun
      let UMpair : TopPair.{u} :=
        TopPair.ofSubset (X := TopCat.of ↥UM) {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
      let ePair : UMpair ⟶ P :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ hv)
      let iC : C(N, ↥UM) :=
        ⟨fun y => ⟨emb y, Set.mem_range.2
          ⟨⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E y, hTub.zero_mem y⟩,
            hTub.map_zeroSection y⟩⟩,
          emb.isEmbedding.continuous.subtype_mk _⟩
      ∀ [IsEmpty ↥((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).snd)]
        (τ : ↥(P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2))
        (heN : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair (n + 2)).hom)
        (hiN : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom iC) n).hom)
        (hexcN : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap (n + 2)).hom)
        (u : ↥((TauCeti.thomPair.{u} (EuclideanSpace ℝ (Fin 2)) E).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
        (hτu : (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) incE
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom u =
          (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg
              (fun d : ℕ => ↥(P.singularCohomology (ModuleCat.of K K) K
                (ModuleCat.of K K) d))
              (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from by simp).symm) τ)),
        ∀ w, (LinearEquiv.ofBijective
            (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap (n + 2)).hom hexcN).symm
            ((TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) incE (n + 2)).hom
              (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
                (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w)) =
          (LinearEquiv.ofBijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair (n + 2)).hom
            heN).symm
            ((TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥UM))
                (Set.subset_union_left : Set.MapsTo (𝟙 (TopCat.of ↥UM))
                  {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
                  ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅))) (n + 2)).hom
              (TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := TopCat.of ↥UM)
                (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
                (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
                K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                {y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∅
                (by
                  rw [show ((↑) ⁻¹' {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :
                      Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) = Set.univ from
                    Set.eq_univ_of_forall fun t => by simpa using t.2]
                  exact isOpen_univ)
                (by rw [Set.preimage_empty]; exact isOpen_empty)
                2 n (n + 2) (Nat.add_comm 2 n)
                ((TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair 2).hom τ)
                ((inv ((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomologyπ
                    (ModuleCat.of K K) K (ModuleCat.of K K) n)).hom
                  ((LinearEquiv.ofBijective
                    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom iC) n).hom hiN).symm w)))) := by
  intro E K _ n Ut toFun hTub P Q incE tubMap UM UMpair ePair iC _ τ heN hiN hexcN u hτu w
  letI : FiberBundle (EuclideanSpace ℝ (Fin 2)) E := emb.normalSpaceFiberBundle hn hdim
  letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E :=
    emb.normalSpaceVectorBundle hn hdim
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  -- The tube-to-neighborhood map of pairs.
  let φC : C(↥Ut, ↥UM) :=
    ⟨fun v => ⟨toFun v, Set.mem_range_self v⟩, hTub.isOpenEmbedding.continuous.subtype_mk _⟩
  have hφmaps : Set.MapsTo φC {v : ↥Ut | v.1.2 ≠ 0} {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :=
    fun v hv ⟨x, hx⟩ =>
      (TauCeti.zeroSectionCompl_eq_compl_range (F := EuclideanSpace ℝ (Fin 2)) (E := E) ▸
        TauCeti.mem_zeroSectionCompl.2 hv)
        ⟨x, congrArg Subtype.val
          (hTub.isOpenEmbedding.injective ((hTub.map_zeroSection x).trans hx))⟩
  let φ : Q ⟶ UMpair := TopPair.ofSubsetMap (TopCat.ofHom φC) hφmaps
  have hφe : φ ≫ ePair = tubMap :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext v; rfl)
  -- Cast commutation for pullbacks along a pair map.
  have hcastmap : ∀ {P' P'' : TopPair.{u}} (f : P' ⟶ P'') {d e : ℕ} (h : d = e)
      (x : ↥(P''.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)),
      (TopPair.singularCohomologyMap f e).hom
          (cast (congrArg (fun d => ↥(P''.singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) d)) h) x) =
        cast (congrArg (fun d => ↥(P'.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) d)) h) ((TopPair.singularCohomologyMap f d).hom x) := by
    intro P' P'' f d e h x
    subst h
    rfl
  -- The two classes on the neighborhood, and the tube Thom class cast to degree `r`.
  set A : ↥((TopCat.of ↥UM).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
    (LinearEquiv.ofBijective (TopCat.singularCohomologyMap (TopCat.ofHom iC) n).hom
      hiN).symm w with hAdef
  set τU : ↥(UMpair.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :=
    (TopPair.singularCohomologyMap ePair 2).hom τ with hτUdef
  let τQ : ↥(Q.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :=
    (TopPair.singularCohomologyMap φ 2).hom τU
  have hτQcast : cast (congrArg (fun d => ↥(Q.singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) d)) hr.symm) τQ
      = (TopPair.singularCohomologyMap incE
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom u := by
    have step1 : cast (congrArg (fun d => ↥(Q.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) d)) hr.symm) τQ
        = (TopPair.singularCohomologyMap φ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τU) :=
      (hcastmap φ hr.symm τU).symm
    have step2 : cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) d)) hr.symm) τU
        = (TopPair.singularCohomologyMap ePair
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg (fun d => ↥(P.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τ) :=
      (hcastmap ePair hr.symm τ).symm
    rw [step1, step2]
    have hcomp : (TopPair.singularCohomologyMap φ
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
          ((TopPair.singularCohomologyMap ePair
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg (fun d => ↥(P.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τ))
        = (TopPair.singularCohomologyMap (φ ≫ ePair)
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg (fun d => ↥(P.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τ) :=
      (TopPair.singularCohomologyMap_comp_apply φ ePair _ _).symm
    rw [hcomp, hφe]
    exact hτu.symm
  -- The inverse homeomorphism `UM ≃ Ut` and its map of pairs `ψ`.
  let eHomeo : ↥Ut ≃ₜ ↥UM := hTub.isOpenEmbedding.isEmbedding.toHomeomorph
  let ψC : C(↥UM, ↥Ut) := ⟨⇑eHomeo.symm, eHomeo.symm.continuous⟩
  have hψC_toFun : ∀ y : ↥UM, toFun (ψC y) = (y : M) := by
    intro y
    have h1 : eHomeo (ψC y) = y := eHomeo.apply_symm_apply y
    have h2 := congrArg Subtype.val h1
    exact h2
  have heφ : ∀ v : ↥Ut, eHomeo v = φC v := by
    intro v
    apply Subtype.ext
    exact Topology.IsEmbedding.toHomeomorph_apply_coe hTub.isOpenEmbedding.isEmbedding v
  have hψC_φC : ∀ v : ↥Ut, ψC (φC v) = v := by
    intro v
    show eHomeo.symm (φC v) = v
    rw [← heφ v]
    exact eHomeo.symm_apply_apply v
  have hψmaps : Set.MapsTo ψC {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
      {v : ↥Ut | v.1.2 ≠ 0} := by
    intro y hy h0
    have hv0 : (ψC y).1 =
        Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E (ψC y).1.proj :=
      Bundle.TotalSpace.ext rfl (by rw [h0, Bundle.zeroSection_snd]; exact HEq.refl _)
    have hvEq : ψC y =
        ⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E (ψC y).1.proj,
          hTub.zero_mem _⟩ := Subtype.ext hv0
    have hmem : (y : M) ∈ Set.range ⇑emb := by
      rw [← hψC_toFun y, hvEq]
      exact ⟨_, (hTub.map_zeroSection _).symm⟩
    exact hy hmem
  let ψ : UMpair ⟶ Q := TopPair.ofSubsetMap (TopCat.ofHom ψC) hψmaps
  have hcompψφ : (TopCat.ofHom ψC) ≫ (TopCat.ofHom φC) = 𝟙 (TopCat.of ↥UM) := by
    ext y : 1
    exact Subtype.ext (hψC_toFun y)
  have hcompφψ : (TopCat.ofHom φC) ≫ (TopCat.ofHom ψC) = 𝟙 (TopCat.of ↥Ut) := by
    ext v : 1
    exact hψC_φC v
  have hψφ : ψ ≫ φ = 𝟙 UMpair :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
      (B := {y : ↥UM | (y : M) ∉ Set.range ⇑emb})
      (B' := {v : ↥Ut | v.1.2 ≠ 0})
      (B'' := {y : ↥UM | (y : M) ∉ Set.range ⇑emb})
      hψmaps hφmaps (fun x hx => hx) hcompψφ).trans
      (TopPair.ofSubsetMap_id _)
  have hφψ : φ ≫ ψ = 𝟙 Q :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
      (B := {v : ↥Ut | v.1.2 ≠ 0})
      (B' := {y : ↥UM | (y : M) ∉ Set.range ⇑emb})
      (B'' := {v : ↥Ut | v.1.2 ≠ 0})
      hφmaps hψmaps (fun x hx => hx) hcompφψ).trans
      (TopPair.ofSubsetMap_id _)
  -- Identity pullbacks, in the application form used by the cup lemmas.
  have hidT : ∀ (X : TopCat.{u}) (d : ℕ)
      (x : ↥(X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)),
      (TopCat.singularCohomologyMap (𝟙 X) d) x = x := by
    intro X d x
    exact CategoryTheory.ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_id X d) x
  have hidP : ∀ (P' : TopPair.{u}) (d : ℕ)
      (x : ↥(P'.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)),
      (TopPair.singularCohomologyMap (𝟙 P') d) x = x := by
    intro P' d x
    exact CategoryTheory.ConcreteCategory.congr_hom
      (TopPair.singularCohomologyMap_id P' d) x
  -- The projection `ρ : UM → N` through the tube, and `ρ^* w = A`.
  let ρC : C(↥UM, N) :=
    ⟨fun y => (ψC y).1.proj, hTub.continuous_proj.comp ψC.continuous⟩
  let ρmap : TopCat.of ↥UM ⟶ TopCat.of N := TopCat.ofHom ρC
  have hzi : ∀ y : N, ψC (iC y) =
      ⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E y, hTub.zero_mem y⟩ := by
    intro y
    have hezi : eHomeo ⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E y,
        hTub.zero_mem y⟩ = iC y := by
      apply Subtype.ext
      show toFun ⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E y,
        hTub.zero_mem y⟩ = emb y
      exact hTub.map_zeroSection y
    show eHomeo.symm (iC y) = _
    rw [← hezi]
    exact eHomeo.symm_apply_apply _
  have hcomp_iCρ : (TopCat.ofHom iC) ≫ ρmap = 𝟙 (TopCat.of N) := by
    ext y
    show (ψC (iC y)).1.proj = y
    rw [hzi y]
    rfl
  have hiCA : (TopCat.singularCohomologyMap (TopCat.ofHom iC) n) A = w := by
    show (TopCat.singularCohomologyMap (TopCat.ofHom iC) n).hom
        ((LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (TopCat.ofHom iC) n).hom hiN).symm w) = w
    rw [← LinearEquiv.ofBijective_apply]
    exact LinearEquiv.apply_symm_apply _ _
  have hρw : (TopCat.singularCohomologyMap ρmap n) w = A := by
    have hstep : (TopCat.singularCohomologyMap (TopCat.ofHom iC) n)
        ((TopCat.singularCohomologyMap ρmap n) w) =
        (TopCat.singularCohomologyMap (TopCat.ofHom iC) n) A := by
      rw [← TopCat.singularCohomologyMap_comp_apply, hcomp_iCρ, hidT, hiCA]
    exact hiN.injective hstep
  -- Pullback of the Thom class along `ψ ≫ incE` is the cast of `τU`.
  let ψ' : UMpair ⟶ TauCeti.thomPair (EuclideanSpace ℝ (Fin 2)) E := ψ ≫ incE
  have hψτQ : ((TopPair.singularCohomologyMap ψ 2).hom) τQ = τU := by
    have h1 : (TopPair.singularCohomologyMap ψ 2)
        ((TopPair.singularCohomologyMap φ 2) τU) = τU := by
      show (TopPair.singularCohomologyMap ψ 2)
          ((TopPair.singularCohomologyMap φ 2) τU) = τU
      rw [← TopPair.singularCohomologyMap_comp_apply, hψφ, hidP]
    exact h1
  have hψ'u : (TopPair.singularCohomologyMap ψ'
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u =
      cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) d)) hr.symm) τU := by
    calc (TopPair.singularCohomologyMap ψ'
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u
        = (TopPair.singularCohomologyMap ψ
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            ((TopPair.singularCohomologyMap incE
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom u) :=
          TopPair.singularCohomologyMap_comp_apply ψ incE _ u
      _ = (TopPair.singularCohomologyMap ψ
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg (fun d => ↥(Q.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τQ) := by
          rw [← hτQcast]
      _ = cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) d)) hr.symm)
            ((TopPair.singularCohomologyMap ψ 2).hom τQ) :=
          hcastmap ψ hr.symm τQ
      _ = cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) d)) hr.symm) τU := by
          rw [hψτQ]
  -- Naturality of the Thom map along `ψ'`.
  have hgNat : TopPair.Hom.fst ψ' ≫
        TauCeti.thomPairProj (EuclideanSpace ℝ (Fin 2)) E =
      (𝟙 (TopCat.of ↥UM)) ≫ ρmap := by
    ext y
    have hψ'eq : ψ' = ψ ≫ incE := rfl
    have hψfst : TopPair.Hom.fst ψ y = ψC y := TopPair.ofSubsetMap_fst_apply _ _ _
    have hincfst : TopPair.Hom.fst incE (ψC y) = (ψC y).1 :=
      TopPair.ofSubsetMap_fst_apply _ _ _
    simp only [hψ'eq, TopPair.Hom.fst_comp, CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.Category.id_comp, hψfst, hincfst]
    exact (TauCeti.thomPairProj_apply _ _ _).trans rfl
  have hdeg : n + Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = n + 2 := by
    rw [hr]
  have hthom : TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w =
      (TauCeti.thomPair (EuclideanSpace ℝ (Fin 2)) E).pullbackCup (ModuleCat.of K K)
        (TauCeti.thomPairProj (EuclideanSpace ℝ (Fin 2)) E)
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) hdeg u w := by
    rw [TauCeti.thomMap_def]
  have hnat := TopPair.pullbackCup_naturality ψ' (𝟙 (TopCat.of ↥UM))
    (TauCeti.thomPairProj (EuclideanSpace ℝ (Fin 2)) E) ρmap hgNat hdeg u w
  have hLHSψ : (TopPair.singularCohomologyMap ψ' (n + 2))
        (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w) =
      UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
        (ρ_ (ModuleCat.of K K)).hom n
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (n + 2) hdeg A
        (cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) d)) hr.symm) τU) := by
    have step1 : (TopPair.singularCohomologyMap ψ' (n + 2))
          (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w) =
        UMpair.pullbackCup (ModuleCat.of K K) (𝟙 (TopCat.of ↥UM))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) hdeg
          ((TopPair.singularCohomologyMap ψ'
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u)
          ((TopCat.singularCohomologyMap ρmap n) w) := by
      rw [hthom]
      exact hnat.symm
    rw [step1]
    have step2 : UMpair.pullbackCup (ModuleCat.of K K) (𝟙 (TopCat.of ↥UM))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) hdeg
          ((TopPair.singularCohomologyMap ψ'
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u)
          ((TopCat.singularCohomologyMap ρmap n) w) =
        UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (ρ_ (ModuleCat.of K K)).hom n
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (n + 2) hdeg
          ((TopCat.singularCohomologyMap (𝟙 (TopCat.of ↥UM)) n)
            ((TopCat.singularCohomologyMap ρmap n) w))
          ((TopPair.singularCohomologyMap ψ'
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u) :=
      TopPair.pullbackCup_apply UMpair (𝟙 (TopCat.of ↥UM)) hdeg _ _
    rw [step2, hidT]
    exact (congrArg
      (fun t : ↥((TopCat.of ↥UM).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) n) =>
        UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (ρ_ (ModuleCat.of K K)).hom n
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (n + 2) hdeg t
          ((TopPair.singularCohomologyMap ψ'
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) u)) hρw).trans
      (congrArg
        (fun s : ↥(UMpair.singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =>
          UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
            (ρ_ (ModuleCat.of K K)).hom n
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (n + 2) hdeg A s) hψ'u)
  -- The relative cup on the neighborhood, via the empty-subset conversion.
  have hUopen : IsOpen ((↑) ⁻¹' {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :
      Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) := by
    rw [show ((↑) ⁻¹' {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :
        Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) = Set.univ from
      Set.eq_univ_of_forall fun t => by simpa using t.2]
    exact isOpen_univ
  have hVopen : IsOpen ((↑) ⁻¹' (∅ : Set ↥UM) :
      Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) := by
    rw [Set.preimage_empty]
    exact isOpen_empty
  let Arel : ↥((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
    (CategoryTheory.inv ((TopPair.ofSubset (X := TopCat.of ↥UM)
      (∅ : Set ↥UM)).singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) n)).hom A
  have hπA : (((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) n).hom) Arel = A := by
    have hcomp : (CategoryTheory.inv ((TopPair.ofSubset (X := TopCat.of ↥UM)
          (∅ : Set ↥UM)).singularCohomologyπ (ModuleCat.of K K) K
          (ModuleCat.of K K) n)) ≫
        ((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) n) =
        𝟙 ((TopCat.of ↥UM).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
      CategoryTheory.IsIso.inv_hom_id _
    have h2 := CategoryTheory.ConcreteCategory.congr_hom hcomp A
    exact h2
  let Rel : ↥((TopPair.ofSubset (X := TopCat.of ↥UM)
      ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (n + 2)) :=
    TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := TopCat.of ↥UM)
      (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
      (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
      K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
      {y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∅ hUopen hVopen
      2 n (n + 2) (Nat.add_comm 2 n) τU Arel
  let ι : UMpair ⟶ TopPair.ofSubset (X := TopCat.of ↥UM)
      ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of ↥UM))
      (Set.subset_union_left : Set.MapsTo (𝟙 (TopCat.of ↥UM))
        {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
        ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅))
  have h22617eq : (TopPair.singularCohomologyMap ι (n + 2)) Rel =
      TauCeti.ChainComplex.cup K
        (UMpair.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
        (λ_ (ModuleCat.of K K)).hom 2 n (n + 2) (Nat.add_comm 2 n) τU A := by
    have h := HodgeAtoms.singularRelativeCupEmptyToAwCup K (TopCat.of ↥UM)
      {y : ↥UM | (y : M) ∉ Set.range ⇑emb} (Nat.add_comm 2 n) hUopen hVopen τU Arel
    rw [hπA] at h
    exact h
  -- Graded commutativity: the relative-first cup is the absolute-first cup (even degree).
  have hu_gc : (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
        (β_ (ModuleCat.of K K) (ModuleCat.of K K)).hom =
      (λ_ (ModuleCat.of K K)).inv := by
    have hβ : (β_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom =
        𝟙 (𝟙_ (ModuleCat.{u} K) ⊗ 𝟙_ (ModuleCat.{u} K)) := by
      rw [CategoryTheory.braiding_tensorUnit_left]
      have hu2 : (λ_ (𝟙_ (ModuleCat.{u} K))) = (ρ_ (𝟙_ (ModuleCat.{u} K))) :=
        CategoryTheory.Iso.ext CategoryTheory.MonoidalCategory.unitors_equal
      rw [hu2]
      exact CategoryTheory.Iso.hom_inv_id _
    calc (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
            (β_ (ModuleCat.of K K) (ModuleCat.of K K)).hom
        = (λ_ (𝟙_ (ModuleCat.{u} K))).inv ≫
            (β_ (𝟙_ (ModuleCat.{u} K)) (𝟙_ (ModuleCat.{u} K))).hom := rfl
      _ = (λ_ (𝟙_ (ModuleCat.{u} K))).inv := by
          rw [hβ, CategoryTheory.Category.comp_id]
      _ = (λ_ (ModuleCat.of K K)).inv := rfl
  have hμ_gc : (β_ (ModuleCat.of K K) (ModuleCat.of K K)).hom ≫
        (λ_ (ModuleCat.of K K)).hom =
      (ρ_ (ModuleCat.of K K)).hom :=
    CategoryTheory.braiding_leftUnitor (ModuleCat.of K K)
  have hgrad := TopPair.singularCup_gradedComm (k := K) UMpair hu_gc hμ_gc rfl A τU
  have hsign : (-1 : ℤ) ^ (n * 2) = 1 := by
    rw [mul_comm n 2, pow_mul]
    simp
  have hgrad2 : ((-1 : ℤ) ^ (n * 2)) •
        (UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (ρ_ (ModuleCat.of K K)).hom n 2 (n + 2) rfl A τU) =
      UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
        (ρ_ (ModuleCat.of K K)).hom n 2 (n + 2) rfl A τU := by
    rw [hsign, one_smul]
  have hgrad' : TauCeti.ChainComplex.cup K
        (UMpair.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
        (λ_ (ModuleCat.of K K)).hom 2 n (n + 2) (Nat.add_comm 2 n) τU A =
      UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
        (ρ_ (ModuleCat.of K K)).hom n 2 (n + 2) rfl A τU :=
    hgrad.trans hgrad2
  have hcastcup : ∀ {d e : ℕ} (h : d = e) (hm_e : n + e = n + 2)
      (hm_d : n + d = n + 2)
      (x : ↥(UMpair.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d)),
      UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (ρ_ (ModuleCat.of K K)).hom n e (n + 2) hm_e A
          (cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) d)) h) x) =
        UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
          (ρ_ (ModuleCat.of K K)).hom n d (n + 2) hm_d A x := by
    intro d e h hm_e hm_d x
    subst h
    rfl
  have hEqUM : (TopPair.singularCohomologyMap ψ' (n + 2))
        (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w) =
      (TopPair.singularCohomologyMap ι (n + 2)) Rel := by
    calc (TopPair.singularCohomologyMap ψ' (n + 2))
            (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w)
        = UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
            (ρ_ (ModuleCat.of K K)).hom n
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (n + 2) hdeg A
            (cast (congrArg (fun d => ↥(UMpair.singularCohomology (ModuleCat.of K K) K
              (ModuleCat.of K K) d)) hr.symm) τU) := hLHSψ
      _ = UMpair.singularCup K (λ_ (𝟙_ (ModuleCat.{u} K))).inv
            (ρ_ (ModuleCat.of K K)).hom n 2 (n + 2) rfl A τU :=
          hcastcup hr.symm hdeg rfl τU
      _ = TauCeti.ChainComplex.cup K
            (UMpair.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
            (λ_ (ModuleCat.of K K)).hom 2 n (n + 2) (Nat.add_comm 2 n) τU A :=
          hgrad'.symm
      _ = (TopPair.singularCohomologyMap ι (n + 2)) Rel := h22617eq.symm
  have hEqψ : (TopPair.singularCohomologyMap ψ (n + 2))
        ((TopPair.singularCohomologyMap incE (n + 2))
          (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w)) =
      (TopPair.singularCohomologyMap ι (n + 2)) Rel := by
    rw [← TopPair.singularCohomologyMap_comp_apply]
    exact hEqUM
  have hEqQ : (TopPair.singularCohomologyMap incE (n + 2))
        (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w) =
      (TopPair.singularCohomologyMap φ (n + 2))
        ((TopPair.singularCohomologyMap ι (n + 2)) Rel) := by
    have h := congrArg (fun x => (TopPair.singularCohomologyMap φ (n + 2)) x) hEqψ
    rw [← TopPair.singularCohomologyMap_comp_apply, hφψ,
      TopPair.singularCohomologyMap_id] at h
    exact h
  have hL1 : (TopPair.singularCohomologyMap tubMap (n + 2))
        ((LinearEquiv.ofBijective
          (TopPair.singularCohomologyMap tubMap (n + 2)).hom hexcN).symm
          ((TopPair.singularCohomologyMap incE (n + 2)).hom
            (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w))) =
      (TopPair.singularCohomologyMap incE (n + 2))
        (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w) := by
    have h1 := LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (TopPair.singularCohomologyMap tubMap (n + 2)).hom hexcN)
      ((TopPair.singularCohomologyMap incE (n + 2)).hom
        (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w))
    rw [LinearEquiv.ofBijective_apply] at h1
    exact h1
  have heqR : (TopPair.singularCohomologyMap ePair (n + 2))
        ((LinearEquiv.ofBijective
          (TopPair.singularCohomologyMap ePair (n + 2)).hom heN).symm
          ((TopPair.singularCohomologyMap ι (n + 2)).hom Rel)) =
      (TopPair.singularCohomologyMap ι (n + 2)) Rel := by
    have h1 := LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (TopPair.singularCohomologyMap ePair (n + 2)).hom heN)
      ((TopPair.singularCohomologyMap ι (n + 2)).hom Rel)
    rw [LinearEquiv.ofBijective_apply] at h1
    exact h1
  have hR1 : (TopPair.singularCohomologyMap tubMap (n + 2))
        ((LinearEquiv.ofBijective
          (TopPair.singularCohomologyMap ePair (n + 2)).hom heN).symm
          ((TopPair.singularCohomologyMap ι (n + 2)).hom Rel)) =
      (TopPair.singularCohomologyMap φ (n + 2))
        ((TopPair.singularCohomologyMap ι (n + 2)) Rel) := by
    calc (TopPair.singularCohomologyMap tubMap (n + 2))
            ((LinearEquiv.ofBijective
              (TopPair.singularCohomologyMap ePair (n + 2)).hom heN).symm
              ((TopPair.singularCohomologyMap ι (n + 2)).hom Rel))
        = (TopPair.singularCohomologyMap φ (n + 2))
            ((TopPair.singularCohomologyMap ePair (n + 2))
              ((LinearEquiv.ofBijective
                (TopPair.singularCohomologyMap ePair (n + 2)).hom heN).symm
                ((TopPair.singularCohomologyMap ι (n + 2)).hom Rel))) := by
          rw [← hφe]
          exact TopPair.singularCohomologyMap_comp_apply φ ePair _ _
      _ = (TopPair.singularCohomologyMap φ (n + 2))
            ((TopPair.singularCohomologyMap ι (n + 2)) Rel) := by
          rw [heqR]
  apply hexcN.injective
  exact (hL1.trans hEqQ).trans hR1.symm

end HodgeAtoms
