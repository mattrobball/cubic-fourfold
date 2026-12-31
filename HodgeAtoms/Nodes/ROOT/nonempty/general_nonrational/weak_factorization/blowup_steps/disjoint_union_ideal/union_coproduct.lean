module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.disjoint_union_ideal.union_coproduct"]
theorem HodgeAtoms.union_coproduct
    (X : Scheme.{u}) (r : ℕ) (_hr : 1 ≤ r)
    (I : Fin r → X.IdealSheafData)
    (hdisjoint : ∀ i j, i ≠ j → (I i).support ⊓ (I j).support = ⊥) :
    IsIso (Sigma.desc (fun i =>
      Scheme.IdealSheafData.inclusion (iInf_le I i)) :
        (∐ fun i => (I i).subscheme) ⟶ (⨅ i, I i).subscheme) := by
  classical
  let T : X.IdealSheafData := ⨅ i, I i
  let L : Type u := ULift.{u} (Fin r)
  let e : L ≃ Fin r := Equiv.ulift
  let J : L → X.IdealSheafData := fun i => I (e i)
  let BaseFam : Fin r → Scheme.{u} := fun i => (I i).subscheme
  let Fam : L → Scheme.{u} := BaseFam ∘ e
  let f : (∐ Fam) ⟶ X := Sigma.desc (fun i => (J i).subschemeι)
  let gLift : (∐ Fam) ⟶ T.subscheme :=
    Sigma.desc (fun i => Scheme.IdealSheafData.inclusion (iInf_le I (e i)))
  let g : (∐ fun i => (I i).subscheme) ⟶ T.subscheme :=
    Sigma.desc (fun i => Scheme.IdealSheafData.inclusion (iInf_le I i))
  let F : (Σ i, Fam i) → X := fun z => (J z.1).subschemeι z.2
  have hFcontinuous : Continuous F := by
    apply continuous_sigma
    intro i
    exact (J i).subschemeι.continuous
  have hFinj : Function.Injective F := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    by_cases hij : i = j
    · subst j
      congr 1
      exact (J i).subschemeι.isClosedEmbedding.injective hxy
    · have hdown : e i ≠ e j := fun heq => hij (e.injective heq)
      have hdis : Disjoint ((J i).support : Set X) ((J j).support : Set X) := by
        apply Set.disjoint_left.mpr
        intro z hzI hzJ
        have hz : z ∈ (((J i).support ⊓ (J j).support :
            TopologicalSpace.Closeds X) : Set X) := by
          simp only [TopologicalSpace.Closeds.coe_inf, Set.mem_inter_iff]
          exact ⟨hzI, hzJ⟩
        rw [hdisjoint (e i) (e j) hdown] at hz
        simp at hz
      have hrangeI : Set.range (J i).subschemeι.base = (J i).support := by simp [J]
      have hrangeJ : Set.range (J j).subschemeι.base = (J j).support := by simp [J]
      have hxI : F ⟨i, x⟩ ∈ (J i).support := by
        have hx : F ⟨i, x⟩ ∈ Set.range (J i).subschemeι.base := ⟨x, rfl⟩
        rw [hrangeI] at hx
        exact hx
      have hxJ : F ⟨i, x⟩ ∈ (J j).support := by
        have hy : F ⟨j, y⟩ ∈ Set.range (J j).subschemeι.base := ⟨y, rfl⟩
        rw [hrangeJ] at hy
        rw [hxy]
        exact hy
      exact False.elim ((Set.disjoint_left.mp hdis) hxI hxJ)
  have hFclosed : IsClosedMap F := by
    intro s hs
    have himage :
        F '' s = ⋃ i : L, (fun x : Fam i => F ⟨i, x⟩) ''
          ((fun x : Fam i => (Sigma.mk i x : Σ j : L, Fam j)) ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨⟨i, x⟩, hxs, rfl⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        exact ⟨x, hxs, rfl⟩
      · intro hy
        rcases Set.mem_iUnion.mp hy with ⟨i, ⟨x, hxs, hzy⟩⟩
        exact ⟨⟨i, x⟩, hxs, hzy⟩
    rw [himage]
    apply isClosed_iUnion_of_finite
    intro i
    apply (J i).subschemeι.isClosedEmbedding.isClosedMap
    exact hs.preimage IsEmbedding.sigmaMk.continuous
  have hFclosedEmbedding : IsClosedEmbedding F :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap
      hFcontinuous hFinj hFclosed
  have hbase : f.base ∘ AlgebraicGeometry.sigmaMk Fam = F := by
    funext z
    rcases z with ⟨i, x⟩
    change f.base ((AlgebraicGeometry.sigmaMk Fam) ⟨i, x⟩) = F ⟨i, x⟩
    rw [AlgebraicGeometry.sigmaMk_mk]
    change (Sigma.ι Fam i ≫ f).base x = (J i).subschemeι.base x
    rw [Sigma.ι_comp_desc]
  have hbaseClosedEmbedding : IsClosedEmbedding f.base := by
    have hfactor : f.base = F ∘ (AlgebraicGeometry.sigmaMk Fam).symm := by
      funext z
      have hz := congrFun hbase ((AlgebraicGeometry.sigmaMk Fam).symm z)
      simpa using hz
    rw [hfactor]
    exact hFclosedEmbedding.comp (AlgebraicGeometry.sigmaMk Fam).symm.isClosedEmbedding
  have hfPre : IsPreimmersion f := by
    refine { isEmbedding := hbaseClosedEmbedding.isEmbedding, stalkMap_surjective := ?_ }
    intro z
    obtain ⟨w, rfl⟩ := (AlgebraicGeometry.sigmaMk Fam).surjective z
    rcases w with ⟨i, x⟩
    rw [AlgebraicGeometry.sigmaMk_mk]
    have hcomp : Sigma.ι Fam i ≫ f = (J i).subschemeι := by
      simp [f]
    have hsurj := (J i).subschemeι.stalkMap_surjective x
    rw [← hcomp, Scheme.Hom.stalkMap_comp] at hsurj
    have hinj : Function.Injective ((Sigma.ι Fam i).stalkMap x) :=
      (ConcreteCategory.bijective_of_isIso _).1
    intro y
    obtain ⟨y', hy'⟩ := hsurj ((Sigma.ι Fam i).stalkMap x y)
    exact ⟨y', hinj hy'⟩
  have hfClosed : IsClosedImmersion f :=
    IsClosedImmersion.of_isPreimmersion f hbaseClosedEmbedding.isClosed_range
  have hfAffine : IsAffineHom f :=
    AlgebraicGeometry.isAffineHom_of_isInducing f
      hbaseClosedEmbedding.isInducing hbaseClosedEmbedding.isClosed_range
  have hfQuasiCompact : QuasiCompact f := by
    apply quasiCompact_iff_forall_isAffineOpen.mpr
    intro U hU
    exact (hfAffine.isAffine_preimage U hU).isCompact
  let 𝒰 := AlgebraicGeometry.sigmaOpenCover Fam
  have hInf : (⨅ i : L, J i) = T := by
    change (⨅ i : ULift.{u} (Fin r), I (Equiv.ulift i)) = ⨅ i : Fin r, I i
    rw [iInf_ulift]
    simp [Equiv.ulift]
  have hker : f.ker = T := by
    rw [← @Scheme.Hom.iInf_ker_openCover_map_comp _ _ f hfQuasiCompact 𝒰]
    calc
      (⨅ i, (𝒰.f i ≫ f).ker) = ⨅ i : L, (J i).subschemeι.ker := by
        apply iInf_congr
        intro i
        apply congrArg Scheme.Hom.ker
        change Sigma.ι Fam i ≫ f = (J i).subschemeι
        simp [f]
      _ = ⨅ i : L, J i := by simp [Scheme.IdealSheafData.ker_subschemeι]
      _ = T := hInf
  have hfac : gLift ≫ T.subschemeι = f := by
    apply Sigma.hom_ext
    intro i
    simp [gLift, f, J, T, Scheme.IdealSheafData.inclusion_subschemeι]
  have hLiftIso : IsIso gLift :=
    @IsClosedImmersion.isIso_of_ker_eq _ _ _ f T.subschemeι hfClosed inferInstance
      gLift hfac (by rw [hker, Scheme.IdealSheafData.ker_subschemeι])
  let eIso : (∐ fun i : L => (I (e i)).subscheme) ≅
      (∐ fun i : Fin r => (I i).subscheme) :=
    Sigma.reindex e BaseFam
  have hmap : eIso.hom ≫ g = gLift := by
    apply Sigma.hom_ext
    intro i
    change (Sigma.ι (BaseFam ∘ e) i ≫ eIso.hom) ≫ g =
      Sigma.ι (BaseFam ∘ e) i ≫ gLift
    rw [Sigma.ι_reindex_hom]
    simp [g, gLift, T, e, BaseFam, Fam]
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ eIso.hom g gLift inferInstance
    hLiftIso hmap
