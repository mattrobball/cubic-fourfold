module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Step 1 of `HodgeAtoms.centerSectionTranslationNormalization`: a section of `P(G)`
avoiding the infinity divisor restricts to a section of each Hironaka affine chart, and
its image on the chart is disjoint from the image of the affine infinity chart map. -/
@[blueprint "iritani_center_section_translation_normalization_chart_section"]
theorem HodgeAtoms.centerSectionTranslationNormalizationChartSection
    {Z : Scheme.{0}} (N : Z.Modules)
    (hF : (SheafOfModules.dual N).IsQuasicoherent)
    (hG : (SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)).IsQuasicoherent) :
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules)
    letI := hF
    letI := hG
    ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
      (∀ U : Z.affineOpens,
        let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
        let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
          (q.val.app (Opposite.op U.1)).hom
        ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
          colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U) →
      ∀ (a : Z ⟶ G.projectiveBundle),
        a ≫ G.projectiveBundleπ = 𝟙 Z →
        j.ker.comap a = ⊤ →
        ∀ U : Z.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules)
          let qU : Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(Z, U.1) (Set.range qU) = ⊤,
            ∃ aU : U.1.toScheme ⟶ (projectiveBundleGluingData G).functor.obj U,
              aU ≫ (projectiveBundleGluingData G).natTrans.app U = 𝟙 U.1.toScheme ∧
              aU ≫ colimit.ι (projectiveBundleGluingData G).functor U = U.1.ι ≫ a ∧
              Disjoint (Set.range aU) (Set.range
                (affineProjectiveBundle.map (RingHom.id Γ(Z, U.1)) qU hq)) := by
  intro F G j hj a ha havoid U
  obtain ⟨hq, hjU⟩ := hj U
  refine ⟨hq, ?_⟩
  let i : Z.directedAffineCover.I₀ := U
  have hpb := (projectiveBundleGluingData G).isPullback_natTrans_ι_toBase i
  have hπ : a ≫ (projectiveBundleGluingData G).toBase = 𝟙 Z := ha
  have hw : (𝟙 Z.directedAffineCover.X i) ≫ Z.directedAffineCover.f i =
      (Z.directedAffineCover.f i ≫ a) ≫ (projectiveBundleGluingData G).toBase := by
    calc (𝟙 Z.directedAffineCover.X i) ≫ Z.directedAffineCover.f i
        = Z.directedAffineCover.f i := Category.id_comp _
      _ = Z.directedAffineCover.f i ≫ 𝟙 Z := (Category.comp_id _).symm
      _ = Z.directedAffineCover.f i ≫
          (a ≫ (projectiveBundleGluingData G).toBase) := by rw [hπ]
      _ = (Z.directedAffineCover.f i ≫ a) ≫
          (projectiveBundleGluingData G).toBase := (Category.assoc _ _ _).symm
  let aU := hpb.lift (𝟙 Z.directedAffineCover.X i) (Z.directedAffineCover.f i ≫ a) hw
  have haU1 : aU ≫ (projectiveBundleGluingData G).natTrans.app i =
      𝟙 Z.directedAffineCover.X i :=
    hpb.lift_fst _ _ _
  have haU2 : aU ≫ colimit.ι (projectiveBundleGluingData G).functor i =
      Z.directedAffineCover.f i ≫ a :=
    hpb.lift_snd _ _ _
  let jU : (projectiveBundleGluingData F).functor.obj i ⟶
      (projectiveBundleGluingData G).functor.obj i :=
    affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
      (((MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules)).val.app (Opposite.op U.1)).hom hq
  have hjU' : colimit.ι (projectiveBundleGluingData F).functor i ≫ j =
      jU ≫ colimit.ι (projectiveBundleGluingData G).functor i := hjU
  have hdisj : Disjoint (Set.range a) (Set.range j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hmem : a x ∈ (j.ker.support : Set G.projectiveBundle) :=
      hy ▸ j.range_subset_ker_support ⟨y, rfl⟩
    have hmem2 : x ∈ ((j.ker.comap a).support : Set Z) := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [havoid, Scheme.IdealSheafData.support_top] at hmem2
    simp at hmem2
  refine ⟨aU, haU1, haU2, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hy' : jU y = aU x := hy
  have hpt : j ((colimit.ι (projectiveBundleGluingData F).functor i) y) =
      a (Z.directedAffineCover.f i x) := by
    have s1 : j ((colimit.ι (projectiveBundleGluingData F).functor i) y) =
        (colimit.ι (projectiveBundleGluingData G).functor i) (jU y) := by
      have e : ((colimit.ι (projectiveBundleGluingData F).functor i ≫ j) y) =
          ((jU ≫ colimit.ι (projectiveBundleGluingData G).functor i) y) := by
        rw [hjU']
        rfl
      have e1 : ((colimit.ι (projectiveBundleGluingData F).functor i ≫ j) y) =
          j ((colimit.ι (projectiveBundleGluingData F).functor i) y) :=
        Scheme.Hom.comp_apply _ _ _
      have e2 : ((jU ≫ colimit.ι (projectiveBundleGluingData G).functor i) y) =
          (colimit.ι (projectiveBundleGluingData G).functor i) (jU y) :=
        Scheme.Hom.comp_apply _ _ _
      exact e1.symm.trans (e.trans e2)
    have s2 : (colimit.ι (projectiveBundleGluingData G).functor i) (jU y) =
        (colimit.ι (projectiveBundleGluingData G).functor i) (aU x) :=
      congrArg _ hy'
    have s3 : (colimit.ι (projectiveBundleGluingData G).functor i) (aU x) =
        a (Z.directedAffineCover.f i x) := by
      have e : ((aU ≫ colimit.ι (projectiveBundleGluingData G).functor i) x) =
          ((Z.directedAffineCover.f i ≫ a) x) := by
        rw [haU2]
        rfl
      have e1 : ((aU ≫ colimit.ι (projectiveBundleGluingData G).functor i) x) =
          (colimit.ι (projectiveBundleGluingData G).functor i) (aU x) :=
        Scheme.Hom.comp_apply _ _ _
      have e2 : ((Z.directedAffineCover.f i ≫ a) x) =
          a (Z.directedAffineCover.f i x) :=
        Scheme.Hom.comp_apply _ _ _
      exact e1.symm.trans (e.trans e2)
    exact s1.trans (s2.trans s3)
  exact Set.disjoint_left.mp hdisj ⟨Z.directedAffineCover.f i x, rfl⟩ ⟨_, hpt⟩
