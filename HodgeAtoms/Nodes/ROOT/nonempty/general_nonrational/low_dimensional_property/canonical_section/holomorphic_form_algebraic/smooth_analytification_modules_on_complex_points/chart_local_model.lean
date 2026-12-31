module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.AnalyticSpace.Basic
public import Oka.AnalyticSpace.Restrict
public import Hironaka.AnalyticSpace.Manifold.Chart
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import Oka.StructureSheaf
public import Oka.ComplexSpace

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- A function on an open subset of `ℂ^m` is `C^ω` for the model structure if and
only if it is Oka-analytic. -/
private theorem contMDiff_iff_okaAnalytic (m : ℕ) {W : Opens (ULift.{0} (Fin m) → ℂ)}
    {f : W → ℂ} :
    ContMDiff 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) 𝓘(ℂ) ω f ↔ OkaAnalytic f := by
  rw [okaAnalytic_iff]
  constructor
  · intro hf x hx
    have h1 := (TauCeti.contMDiffAt_omega_iff_analyticAt).mp (hf ⟨x, hx⟩)
    rw [TopologicalSpace.Opens.extChartAt_opens_apply] at h1
    refine h1.congr ?_
    filter_upwards [W.isOpen.mem_nhds hx] with z hz
    show f ((extChartAt 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) (⟨x, hx⟩ : W)).symm z) =
      Function.extend Subtype.val f 0 z
    rw [TopologicalSpace.Opens.extChartAt_opens_model_space_symm_apply]
    exact (Subtype.val_injective.extend_apply f 0 ⟨z, hz⟩).symm
  · intro hf y
    rw [TauCeti.contMDiffAt_omega_iff_analyticAt,
      TopologicalSpace.Opens.extChartAt_opens_apply]
    refine (hf y.1 y.2).congr ?_
    filter_upwards [W.isOpen.mem_nhds y.2] with z hz
    show Function.extend Subtype.val f 0 z =
      f ((extChartAt 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) y).symm z)
    rw [TopologicalSpace.Opens.extChartAt_opens_model_space_symm_apply]
    exact Subtype.val_injective.extend_apply f 0 ⟨z, hz⟩

/-- The ring equivalence between the Oka ring of an open of `ℂ^m` and the Hironaka
structure-sheaf sections over it: the identity on underlying functions. -/
private noncomputable def secEquiv (m : ℕ) (U : Opens (ULift.{0} (Fin m) → ℂ)) :
    OkaRing U ≃+* (Manifold.structureSheaf ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).presheaf.obj (op U) where
  toFun f := ⟨f.toFun U, (contMDiff_iff_okaAnalytic m (W := U)).mpr f.2⟩
  invFun g := ⟨g.1, (contMDiff_iff_okaAnalytic m (W := U)).mp g.2⟩
  left_inv f := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The forward ring homomorphism of `secEquiv`, as a standalone definition. -/
private noncomputable def secHom (m : ℕ) (U : Opens (ULift.{0} (Fin m) → ℂ)) :
    OkaRing U →+* (Manifold.structureSheaf ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).presheaf.obj (op U) :=
  (secEquiv m U).toRingHom

/-- The backward ring homomorphism of `secEquiv`, as a standalone definition. -/
private noncomputable def secHomInv (m : ℕ) (U : Opens (ULift.{0} (Fin m) → ℂ)) :
    (Manifold.structureSheaf ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).presheaf.obj (op U) →+* OkaRing U :=
  (secEquiv m U).symm.toRingHom

/-- The sheaf map from the Oka presheaf of `ℂ^m` to the pushforward of the manifold
structure sheaf along the identity, given at each open by `secHom`. -/
private noncomputable def gammaOf (m : ℕ) : (complexAffineSpace.{0} m).presheaf ⟶
    (𝟙 (TopCat.of (ULift.{0} (Fin m) → ℂ))) _*
      (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.presheaf where
  app U := CommRingCat.ofHom (secHom m (U.unop : Opens (ULift.{0} (Fin m) → ℂ)))
  naturality U V h := by
    ext f
    apply Subtype.ext
    funext x
    rfl

/-- The inverse sheaf map of `gammaOf`, given at each open by `secHomInv`. -/
private noncomputable def gammaInv (m : ℕ) :
    (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.presheaf ⟶
    (𝟙 (TopCat.of (ULift.{0} (Fin m) → ℂ))) _* (complexAffineSpace.{0} m).presheaf where
  app U := CommRingCat.ofHom (secHomInv m (U.unop : Opens (ULift.{0} (Fin m) → ℂ)))
  naturality U V h := by
    ext f
    apply Subtype.ext
    funext x
    rfl

/-- The presheafed-space isomorphism over the identity between the manifold space of
`ℂ^m` and complex affine `m`-space. -/
private noncomputable def preshIso (m : ℕ) :
    (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.toPresheafedSpace ≅
    (complexAffineSpace.{0} m).toPresheafedSpace where
  hom := { base := 𝟙 _, c := gammaOf m }
  inv := { base := 𝟙 _, c := gammaInv m }
  hom_inv_id := by
    refine PresheafedSpace.ext _ _ ?_ ?_
    · exact CategoryTheory.Category.id_comp _
    · ext U f
      apply Subtype.ext
      funext y
      rfl
  inv_hom_id := by
    refine PresheafedSpace.ext _ _ ?_ ?_
    · exact CategoryTheory.Category.id_comp _
    · ext U f
      apply Subtype.ext
      funext y
      rfl

/-- The isomorphism of locally ringed spaces between the restrictions to an open
`V'` of the manifold space of `ℂ^m` and of complex affine `m`-space, obtained by
restricting the ambient identification. -/
private noncomputable def eConvR (m : ℕ) (V' : Opens (ULift.{0} (Fin m) → ℂ)) :
    (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
      (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.restrict V'.isOpenEmbedding ≅
    (complexAffineSpace.{0} m).restrict V'.isOpenEmbedding := by
  have hId : ∀ {X : LocallyRingedSpace.{0}} (V : Opens X),
      ComplexAnalytic.restrictHom (𝟙 X) V = 𝟙 _ := by
    intro X V
    apply (cancel_mono (X.ofRestrict V.isOpenEmbedding)).1
    rw [ComplexAnalytic.restrictHom_fac]
    exact (CategoryTheory.Category.comp_id _).trans
      (CategoryTheory.Category.id_comp (X.ofRestrict V.isOpenEmbedding)).symm
  let eConv : (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace ≅ complexAffineSpace.{0} m :=
    LocallyRingedSpace.isoOfSheafedSpaceIso (SheafedSpace.isoMk (preshIso m))
  refine ⟨ComplexAnalytic.restrictHom eConv.hom V', ComplexAnalytic.restrictHom eConv.inv V', ?_, ?_⟩
  · apply (cancel_mono
      ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.ofRestrict V'.isOpenEmbedding)).1
    exact (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (ComplexAnalytic.restrictHom eConv.hom V' ≫ ·)
        (ComplexAnalytic.restrictHom_fac eConv.inv V')).trans
      (((CategoryTheory.Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ eConv.inv) (ComplexAnalytic.restrictHom_fac eConv.hom V'))).trans
      ((CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
              (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.ofRestrict V'.isOpenEmbedding ≫ ·) eConv.hom_inv_id).trans
      ((CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm)))))
  · apply (cancel_mono ((complexAffineSpace.{0} m).ofRestrict V'.isOpenEmbedding)).1
    exact (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (ComplexAnalytic.restrictHom eConv.inv V' ≫ ·)
        (ComplexAnalytic.restrictHom_fac eConv.hom V')).trans
      (((CategoryTheory.Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ eConv.hom) (ComplexAnalytic.restrictHom_fac eConv.inv V'))).trans
      ((CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg ((complexAffineSpace.{0} m).ofRestrict V'.isOpenEmbedding ≫ ·) eConv.inv_hom_id).trans
      ((CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm)))))

/-- The underlying locally-ringed-space isomorphism of a `K`-isomorphism. -/
private noncomputable def kIsoLrs {A B : AnalyticSpace.KLocallyRingedSpace.{0} ℂ} (e : A ≅ B) :
    A.toLocallyRingedSpace ≅ B.toLocallyRingedSpace where
  hom := e.hom.1
  inv := e.inv.1
  hom_inv_id := by
    have h := congrArg Subtype.val e.hom_inv_id
    exact h
  inv_hom_id := by
    have h := congrArg Subtype.val e.inv_hom_id
    exact h

/-- A `K`-morphism is `ℂ`-linear for the `K`-algebra structures of its source and
target. -/
private theorem kCLinear {A B : AnalyticSpace.KLocallyRingedSpace.{0} ℂ} (f : A ⟶ B) :
    ComplexAnalytic.IsCLinearHom f.1 A.algebraMap B.algebraMap := by
  intro c
  have h := RingHom.congr_fun f.2 c
  rw [RingHom.comp_apply] at h
  exact h

/-- The ambient identification of the manifold space of `ℂ^m` with complex affine
`m`-space is `ℂ`-linear for the constant structures. -/
private theorem eConvCLinear (m : ℕ) (c : ℂ) :
    LocallyRingedSpace.Γ.map
        (LocallyRingedSpace.isoOfSheafedSpaceIso
          (SheafedSpace.isoMk (preshIso m))).hom.op
        (Algebra.algebraMap ℂ (OkaRing (⊤ : Opens (ULift.{0} (Fin m) → ℂ))) c) =
      Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ) c := by
  have hc : (LocallyRingedSpace.isoOfSheafedSpaceIso
      (SheafedSpace.isoMk (preshIso m))).hom.c = gammaOf m := rfl
  change (((LocallyRingedSpace.isoOfSheafedSpaceIso
      (SheafedSpace.isoMk (preshIso m))).hom.c).app (op ⊤)).hom
      (Algebra.algebraMap ℂ (OkaRing (⊤ : Opens (ULift.{0} (Fin m) → ℂ))) c) =
    Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ) c
  rw [hc]
  apply Subtype.ext
  funext y
  rfl

/-- The restricted ambient identification is `ℂ`-linear for the restricted
constant structure on the manifold side and the constant structure on the affine
side. -/
private theorem isoRestrictCLinear (m : ℕ) (V' : Opens (ULift.{0} (Fin m) → ℂ)) :
    ComplexAnalytic.IsCLinearHom (eConvR m V').hom
      ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).restrictOpen V').algebraMap
      (ComplexAnalytic.constantsAlgMap m V') := by
  refine ComplexAnalytic.IsCLinearHom.of_comp
    (α := Algebra.algebraMap ℂ (OkaRing (⊤ : Opens (ULift.{0} (Fin m) → ℂ))))
    (g := (eConvR m V').hom)
    (q := (complexAffineSpace.{0} m).ofRestrict V'.isOpenEmbedding)
    (p := (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace.ofRestrict V'.isOpenEmbedding ≫
      (LocallyRingedSpace.isoOfSheafedSpaceIso
        (SheafedSpace.isoMk (preshIso m))).hom) ?hfac ?hp ?hq
  · exact ComplexAnalytic.restrictHom_fac _ _
  · have eConvCL : ComplexAnalytic.IsCLinearHom
        (LocallyRingedSpace.isoOfSheafedSpaceIso
          (SheafedSpace.isoMk (preshIso m))).hom
        (Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ))
        (Algebra.algebraMap ℂ (OkaRing (⊤ : Opens (ULift.{0} (Fin m) → ℂ)))) :=
      fun c => eConvCLinear m c
    exact (ComplexAnalytic.isCLinearHom_ofRestrict
      (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
        (ULift.{0} (Fin m) → ℂ)).toLocallyRingedSpace
      (Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) (ULift.{0} (Fin m) → ℂ)) V').comp eConvCL
  · exact (ComplexAnalytic.constantsAlgMap_eq_resAlgMap m V') ▸
      ComplexAnalytic.isCLinearHom_ofRestrict _ _ _

/-- Every complex point has a neighbourhood in the complex-point space which is
cut out inside an open of complex affine space, compatibly with constants. -/
@[blueprint "smooth_complex_point_chart_local_model"]
theorem smoothComplexPointChartLocalModel
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom] :
    ∀ x : complexPointLocallyRingedSpace Y m, ∃ (U : OpenNhds x) (n k : ℕ)
      (V : Opens (complexAffineSpace n))
      (i : (complexPointLocallyRingedSpace Y m).restrict U.1.isOpenEmbedding ⟶
        (complexAffineSpace n).restrict V.isOpenEmbedding)
      (f : Fin k → ((complexAffineSpace n).restrict
        V.isOpenEmbedding).presheaf.obj (op ⊤)),
      ComplexAnalytic.IsCutOutBy i f ∧
        ComplexAnalytic.IsCLinearHom i
          ((complexPointLocallyRingedSpace Y m).resAlgMap
            (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y)) U.1)
          (ComplexAnalytic.constantsAlgMap n V) := by
  intro x
  obtain ⟨x', hx'⟩ : ∃ x' : ComplexPoint Y, x' = x := ⟨x, rfl⟩
  subst hx'
  let φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin m → ℂ) := chartAt (Fin m → ℂ) x'
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin m → ℂ) ω (ComplexPoint Y) :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)
  have hφmem : x' ∈ φ.source := mem_chart_source (Fin m → ℂ) x'
  let trE : AnalyticSpace.Kn.{0} ℂ m ≃L[ℂ] (ULift.{0} (Fin m) → ℂ) :=
    ContinuousLinearEquiv.ulift.trans
      (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ULift.{0} (Fin m) => ℂ) Equiv.ulift.symm)
  let V₁ : Opens (AnalyticSpace.Kn.{0} ℂ m) :=
    AnalyticSpace.KLocallyRingedSpace.chartOpens (ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)) φ
  let V' : Opens (ULift.{0} (Fin m) → ℂ) := trE.toHomeomorph.opensCongr V₁
  let ψ : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) := ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)
  have htrEsub : ContMDiff 𝓘(ℂ, AnalyticSpace.Kn.{0} ℂ m) 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) ω
      (fun y : V₁ => (⟨trE y.1, by
        have h : trE.toHomeomorph.symm (trE y.1) ∈ V₁ := by simpa using y.2
        exact h⟩ : V')) := by
    refine (AnalyticSpace.KLocallyRingedSpace.contMDiff_subtypeVal_comp_iff' _).mp ?_
    have h : (Subtype.val ∘ fun y : V₁ => (⟨trE y.1, by
          have h : trE.toHomeomorph.symm (trE y.1) ∈ V₁ := by simpa using y.2
          exact h⟩ : V')) = trE ∘ Subtype.val := rfl
    rw [h]
    exact ((trE : AnalyticSpace.Kn.{0} ℂ m →L[ℂ] (ULift.{0} (Fin m) → ℂ))).contMDiff.comp
      contMDiff_subtypeVal
  have htrEsubSymm : ContMDiff 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) 𝓘(ℂ, AnalyticSpace.Kn.{0} ℂ m) ω
      (fun z : V' => (⟨trE.symm z.1, z.2⟩ : V₁)) := by
    refine (AnalyticSpace.KLocallyRingedSpace.contMDiff_subtypeVal_comp_iff' _).mp ?_
    have h : (Subtype.val ∘ fun z : V' => (⟨trE.symm z.1, z.2⟩ : V₁)) =
        trE.symm ∘ Subtype.val := rfl
    rw [h]
    exact ((trE.symm : (ULift.{0} (Fin m) → ℂ) →L[ℂ] AnalyticSpace.Kn.{0} ℂ m)).contMDiff.comp
      contMDiff_subtypeVal
  let fwd : ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ) → ↥V' :=
    fun x => ⟨trE (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).1, by
      have h : trE.toHomeomorph.symm
          (trE (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).1) ∈ V₁ := by
        simpa using (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).2
      exact h⟩
  let bwd : ↥V' → ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ) :=
    fun z => AnalyticSpace.KLocallyRingedSpace.chartFromOpens ψ φ ⟨trE.symm z.1, z.2⟩
  have hfwd : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) ω fwd :=
    htrEsub.comp (AnalyticSpace.KLocallyRingedSpace.contMDiff_chartToOpens ψ hφ)
  have hbwd : ContMDiff 𝓘(ℂ, ULift.{0} (Fin m) → ℂ) 𝓘(ℂ, Fin m → ℂ) ω bwd :=
    (AnalyticSpace.KLocallyRingedSpace.contMDiff_chartFromOpens ψ hφ).comp htrEsubSymm
  have hgf : ∀ x, bwd (fwd x) = x := by
    intro x
    have e1 : (⟨trE.symm (trE (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).1), by
        have h : trE.toHomeomorph.symm
            (trE (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).1) ∈ V₁ := by
          simpa using (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x).2
        exact h⟩ : V₁) =
        AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ x :=
      Subtype.ext (by simp)
    exact (congrArg (AnalyticSpace.KLocallyRingedSpace.chartFromOpens ψ φ) e1).trans
      (AnalyticSpace.KLocallyRingedSpace.chartFromOpens_chartToOpens ψ φ x)
  have hfg : ∀ z, fwd (bwd z) = z := by
    intro z
    apply Subtype.ext
    show trE (AnalyticSpace.KLocallyRingedSpace.chartToOpens ψ φ
        (AnalyticSpace.KLocallyRingedSpace.chartFromOpens ψ φ ⟨trE.symm z.1, z.2⟩)).1 = z.1
    rw [AnalyticSpace.KLocallyRingedSpace.chartToOpens_chartFromOpens]
    simp
  have chartIso : AnalyticSpace.KLocallyRingedSpace.KIso
      (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin m → ℂ)
        ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))
      (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ) ↥V') :=
    AnalyticSpace.KLocallyRingedSpace.ofManifoldIso fwd bwd hfwd hbwd hgf hfg
  let eTotal : (complexPointLocallyRingedSpace Y m).restrict
        (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ).isOpenEmbedding ≅
      (complexAffineSpace.{0} m).restrict V'.isOpenEmbedding :=
    (kIsoLrs (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso
      (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))).trans
      ((kIsoLrs chartIso).trans
        ((kIsoLrs (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso V')).symm.trans
          (eConvR m V')))
  refine ⟨⟨AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ, hφmem⟩, m, 0, V',
    eTotal.hom, (fun j : Fin 0 => j.elim0), ?_, ?_⟩
  · have hIdCut : ComplexAnalytic.IsCutOutBy
        (𝟙 ((complexAffineSpace.{0} m).restrict V'.isOpenEmbedding))
        (fun j : Fin 0 => j.elim0) :=
      { isClosedEmbedding := Topology.IsClosedEmbedding.id
        range_base := by simp [Set.eq_univ_of_forall]
        surjective_stalkMap := fun x v => ⟨v, by
          rw [LocallyRingedSpace.stalkMap_id]
          rfl⟩
        ker_stalkMap := fun x => by
          rw [LocallyRingedSpace.stalkMap_id]
          ext v
          simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot]
          constructor
          · intro hv
            have h0 := RingHom.mem_ker.mp hv
            exact h0
          · intro hv
            exact RingHom.mem_ker.mpr hv }
    have hcut := hIdCut.comp_iso eTotal
    rwa [CategoryTheory.Category.comp_id] at hcut
  · have h1 : ComplexAnalytic.IsCLinearHom
        (kIsoLrs (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))).hom
        ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin m → ℂ)
          (ComplexPoint Y)).restrictOpen
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ)).algebraMap
        (Manifold.constHom ℂ (Fin m → ℂ)
          ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ)) :=
      kCLinear (A := (AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin m → ℂ)
          (ComplexPoint Y)).restrictOpen
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))
        (B := AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin m → ℂ)
          ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))
        (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ)).hom
    have h2 : ComplexAnalytic.IsCLinearHom (kIsoLrs chartIso).hom
        (Manifold.constHom ℂ (Fin m → ℂ)
          ↥(AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))
        (Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) ↥V') :=
      kCLinear chartIso.hom
    have h3 : ComplexAnalytic.IsCLinearHom
        (kIsoLrs (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso V')).symm.hom
        (Manifold.constHom ℂ (ULift.{0} (Fin m) → ℂ) ↥V')
        ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
          (ULift.{0} (Fin m) → ℂ)).restrictOpen V').algebraMap :=
      kCLinear (AnalyticSpace.KLocallyRingedSpace.ofManifold_restrictOpen_iso V').inv
    have h4 : ComplexAnalytic.IsCLinearHom (eConvR m V').hom
        ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (ULift.{0} (Fin m) → ℂ)
          (ULift.{0} (Fin m) → ℂ)).restrictOpen V').algebraMap
        (ComplexAnalytic.constantsAlgMap m V') :=
      isoRestrictCLinear m V'
    have hα : (complexPointLocallyRingedSpace Y m).resAlgMap
          (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y))
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ) =
        ((AnalyticSpace.KLocallyRingedSpace.ofManifold ℂ (Fin m → ℂ)
          (ComplexPoint Y)).restrictOpen
          (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ)).algebraMap := rfl
    show ComplexAnalytic.IsCLinearHom eTotal.hom
      ((complexPointLocallyRingedSpace Y m).resAlgMap
        (Manifold.constHom ℂ (Fin m → ℂ) (ComplexPoint Y))
        (AnalyticSpace.KLocallyRingedSpace.chartSourceOpens φ))
      (ComplexAnalytic.constantsAlgMap m V')
    rw [hα]
    exact h1.comp (h2.comp (h3.comp h4))

end HodgeAtoms
