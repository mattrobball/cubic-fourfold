module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open TopologicalSpace.Opens
open scoped Manifold ContDiff
namespace HodgeAtoms

/-- If two oplax monoidal left adjoints have monoidally isomorphic lax monoidal right adjoints,
and the tensor comparison of the second is an isomorphism at `X, Y`, so is that of the first. -/
private theorem isIso_δ_of_conjugate {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [L₁.OplaxMonoidal] [L₂.OplaxMonoidal]
    [R₁.LaxMonoidal] [R₂.LaxMonoidal] [adj₁.IsMonoidal] [adj₂.IsMonoidal]
    (τ : R₁ ⟶ R₂) (hτ : IsIso τ) (hτm : NatTrans.IsMonoidal τ) (X Y : C)
    (h : IsIso (Functor.OplaxMonoidal.δ L₂ X Y)) :
    IsIso (Functor.OplaxMonoidal.δ L₁ X Y) := by
  let σ := (conjugateEquiv adj₁ adj₂).symm τ
  have hσ : conjugateEquiv adj₁ adj₂ σ = τ := by simp [σ]
  have e := Adjunction.app_tensor_comp_δ_of_conjugateEquiv adj₁ adj₂ hσ X Y
  have : Functor.OplaxMonoidal.δ L₁ X Y = inv (σ.app (X ⊗ Y)) ≫
      Functor.OplaxMonoidal.δ L₂ X Y ≫ (σ.app X ⊗ₘ σ.app Y) := by
    rw [IsIso.eq_inv_comp, e]
  rw [this]
  infer_instance

/-- If the tensor comparison of `F ⋙ G` and that of `G` are isomorphisms, then `G` carries the
tensor comparison of `F` to an isomorphism. -/
private theorem isIso_map_δ_of_comp {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E)
    [iF : F.OplaxMonoidal] [iG : G.OplaxMonoidal] (X Y : C)
    (h : IsIso (Functor.OplaxMonoidal.δ (F ⋙ G) X Y))
    (hG : IsIso (Functor.OplaxMonoidal.δ G (F.obj X) (F.obj Y))) :
    IsIso (G.map (Functor.OplaxMonoidal.δ F X Y)) := by
  rw [Functor.OplaxMonoidal.comp_δ] at h
  exact IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ G (F.obj X) (F.obj Y))

/-- The tensor comparison of a composite of oplax monoidal functors is an isomorphism when
`G` carries the comparison of `F` to an isomorphism and that of `G` is one. -/
private theorem isIso_δ_comp {C D E : Type*} [Category C] [Category D] [Category E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E)
    [iF : F.OplaxMonoidal] [iG : G.OplaxMonoidal] (X Y : C)
    (hF : IsIso (Functor.OplaxMonoidal.δ F X Y))
    (hG : IsIso (Functor.OplaxMonoidal.δ G (F.obj X) (F.obj Y))) :
    IsIso (Functor.OplaxMonoidal.δ (F ⋙ G) X Y) := by
  rw [Functor.OplaxMonoidal.comp_δ]
  infer_instance

/-- Restriction of sheaves of modules to a slice, as the left adjoint of pushforward along
`Over.star`, has invertible tensor comparison. -/
private theorem isIso_δ_overPushforwardOverAdj {C : Type} [SmallCategory C]
    [Limits.HasBinaryProducts C] {J : GrothendieckTopology C} (x : C)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
    [(J.over x).HasSheafCompose (forget₂ CommRingCat RingCat)]
    [HasWeakSheafify (J.over x) AddCommGrpCat] [(J.over x).WEqualsLocallyBijective AddCommGrpCat]
    {R : Sheaf J CommRingCat}
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) :
    let adj : @Adjunction (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) _
        (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (R.over x))) _
        (SheafOfModules.pushforward (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf R).over x)))
        (SheafOfModules.pushforward
          (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) x)) :=
      SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf R) x
    letI := SheafOfModules.pushforwardLaxMonoidal (S := R) (R := R.over x)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) x)
    IsIso (Functor.OplaxMonoidal.δ (self := adj.leftAdjointOplaxMonoidal) _ M N) := by
  intro adj
  have hμ := TauCeti.SheafOfModules.isIso_pushforward_μ_of_adjunction (Over.forgetAdjStar x)
    (S := R.over x) (R := R) (𝟙 _)
    (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) x)
    (by ext y : 2; simp [SheafOfModules.pushforwardOver]; rfl)
    (by
      ext y : 2
      change 𝟙 _ ≫ (forget₂ CommRingCat RingCat).map (R.obj.map Limits.prod.snd.op) ≫
        (forget₂ CommRingCat RingCat).map
          (R.obj.map ((Over.forgetAdjStar x).unit.app y.unop).left.op) = 𝟙 _
      have hc : ((Over.forgetAdjStar x).unit.app y.unop).left ≫
          (Limits.prod.snd : x ⨯ y.unop.left ⟶ y.unop.left) = 𝟙 _ := by
        simp only [Over.forgetAdjStar_unit_app_left]
        exact Limits.prod.lift_snd _ _
      rw [Category.id_comp, ← Functor.map_comp]
      erw [← Functor.map_comp, ← op_comp, hc]
      simp) M N
  have hinv := TauCeti.SheafOfModules.inv_pushforward_μ_of_adjunction (Over.forgetAdjStar x)
    (S := R.over x) (R := R) (𝟙 _)
    (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) x)
    (by ext y : 2; simp [SheafOfModules.pushforwardOver]; rfl)
    (by
      ext y : 2
      change 𝟙 _ ≫ (forget₂ CommRingCat RingCat).map (R.obj.map Limits.prod.snd.op) ≫
        (forget₂ CommRingCat RingCat).map
          (R.obj.map ((Over.forgetAdjStar x).unit.app y.unop).left.op) = 𝟙 _
      have hc : ((Over.forgetAdjStar x).unit.app y.unop).left ≫
          (Limits.prod.snd : x ⨯ y.unop.left ⟶ y.unop.left) = 𝟙 _ := by
        simp only [Over.forgetAdjStar_unit_app_left]
        exact Limits.prod.lift_snd _ _
      rw [Category.id_comp, ← Functor.map_comp]
      erw [← Functor.map_comp, ← op_comp, hc]
      simp) M N
  letI := SheafOfModules.pushforwardLaxMonoidal (S := R) (R := R.over x)
    (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf R) x)
  rw [show Functor.OplaxMonoidal.δ (self := adj.leftAdjointOplaxMonoidal) _ M N = _ from hinv.symm]
  exact @IsIso.inv_isIso _ _ _ _ _ hμ

/-- Pushforward of sheaves of modules along a natural transformation of continuous functors
respects the tensor structures of the two pushforwards. -/
private theorem isMonoidal_pushforwardNatTrans {C D : Type} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]
    [HasWeakSheafify K AddCommGrpCat] [K.WEqualsLocallyBijective AddCommGrpCat]
    {F G : C ⥤ D} [F.IsContinuous J K] [G.IsContinuous J K]
    {S : Sheaf J CommRingCat} {R : Sheaf K CommRingCat}
    (φ : TauCeti.SheafOfModules.ringCatSheaf S ⟶
      (G.sheafPushforwardContinuous RingCat J K).obj (TauCeti.SheafOfModules.ringCatSheaf R))
    (α : F ⟶ G) :
    NatTrans.IsMonoidal (SheafOfModules.pushforwardNatTrans φ α) where
  unit := by
    rw [SheafOfModules.pushforward_ε, SheafOfModules.pushforward_ε]
    ext V
    rfl
  tensor M N := by
    apply TauCeti.SheafOfModules.tensor_hom_ext
    ext V : 1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro m n
    set P := SheafOfModules.pushforwardNatTrans φ α
    have hφ := SheafOfModules.pushforward_μ_app_tmul φ M N V m n
    have hφ' := SheafOfModules.pushforward_μ_app_tmul (φ ≫ (Functor.sheafPushforwardContinuousNatTrans α RingCat J K).app
      (TauCeti.SheafOfModules.ringCatSheaf R)) M N V ((P.app M).val.app V m) ((P.app N).val.app V n)
    have hnat := congrArg (fun f ↦ f.app V (m ⊗ₜ n))
      (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S))
        (P.app M) (P.app N))
    have hres := PresheafOfModules.naturality_apply
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N)
      (α.app V.unop).op (m ⊗ₜ n)
    refine (congrArg (((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S)).map
      (P.app (M ⊗ N))).app V) hφ).trans ?_
    refine hres.symm.trans ?_
    refine Eq.trans ?_ (congrArg (((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf S)).map
      (Functor.LaxMonoidal.μ (SheafOfModules.pushforward (φ ≫ (Functor.sheafPushforwardContinuousNatTrans
        α RingCat J K).app (TauCeti.SheafOfModules.ringCatSheaf R))) M N)).app V) hnat)
    exact hφ'.symm

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1.bridge"]
theorem bridge
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 Y) z))
    [hWeakSource : HasWeakSheafify (Opens.grothendieckTopology Y.left) AddCommGrpCat]
    [hLocallySource : (Opens.grothendieckTopology Y.left).WEqualsLocallyBijective AddCommGrpCat]
    [hWeakTarget : HasWeakSheafify (Opens.grothendieckTopology (ComplexPoint Y)) AddCommGrpCat]
    [hLocallyTarget : (Opens.grothendieckTopology (ComplexPoint Y)).WEqualsLocallyBijective AddCommGrpCat]
    [hSheafifySource : HasSheafify (Opens.grothendieckTopology Y.left) AddCommGrpCat]
    [hSheafifyTarget : HasSheafify (Opens.grothendieckTopology (ComplexPoint Y)) AddCommGrpCat]
    [hAdj : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [hSheafAdj : (SheafOfModules.pushforward φ).IsRightAdjoint]
    (V : Y.left.Opens)
    (A B : Y.left.Modules) :
    letI : CategoryTheory.RepresentablyFlat (Opens.map a) := instRepresentablyFlatOpensCarrierMap a
    letI : CategoryTheory.Limits.PreservesFiniteLimits (Opens.map a) :=
      CategoryTheory.preservesFiniteLimits_of_flat (Opens.map a)
    letI : CategoryTheory.Limits.PreservesFiniteLimits (Over.post (X := V) (Opens.map a)) := inferInstance
    letI : CategoryTheory.RepresentablyFlat (Over.post (X := V) (Opens.map a)) :=
      CategoryTheory.flat_of_preservesFiniteLimits _
    letI : (Over.post (X := V) (Opens.map a)).IsContinuous
        ((Opens.grothendieckTopology Y.left).over V)
        ((Opens.grothendieckTopology (ComplexPoint Y)).over ((Opens.map a).obj V)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreservingOfFlat _ _)
        ((coverPreserving_opens_map a).overPost V)
    let ψ_V : (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V)) ⟶
        ((Over.post (X := V) (Opens.map a)).sheafPushforwardContinuous RingCat
          ((Opens.grothendieckTopology Y.left).over V)
          ((Opens.grothendieckTopology (ComplexPoint Y)).over ((Opens.map a).obj V))).obj
          (TauCeti.SheafOfModules.ringCatSheaf ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over ((Opens.map a).obj V))) :=
      ((Opens.grothendieckTopology Y.left).overPullback RingCat V).map φ
    letI : (PresheafOfModules.pushforward ψ_V.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward ψ_V).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward ψ_V
    letI : MonoidalCategory (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over V)
    letI : MonoidalCategory (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over ((Opens.map a).obj V)))) :=
      TauCeti.SheafOfModules.monoidalCategory ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over ((Opens.map a).obj V))
    letI : (SheafOfModules.pullback ψ_V).OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal ψ_V
    letI : (SheafOfModules.pushforward ψ_V).LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal ψ_V
    (hV : IsIso (Functor.OplaxMonoidal.δ (SheafOfModules.pullback ψ_V) (A.over V) (B.over V))) →
    let F := SheafOfModules.pullback φ
    letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
      TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
    letI : MonoidalCategory (SheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
      TauCeti.SheafOfModules.monoidalCategory (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : MonoidalCategory (PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf Y.left.sheaf
    letI : MonoidalCategory (PresheafOfModules
        (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))).LaxMonoidal :=
        TauCeti.SheafOfModules.forgetLaxMonoidal (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
    letI : (SheafOfModules.pushforward φ).LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal φ
    IsIso ((Functor.OplaxMonoidal.δ F A B).over ((Opens.map a).obj V)) := by
  intro ψ_V hV F
  -- the analytic and algebraic structure sheaves, and the open `U = a⁻¹(V)`
  let O := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)
  let U := (Opens.map a).obj V
  letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf O)) :=
    TauCeti.SheafOfModules.monoidalCategory O
  letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (O.over U))) :=
    TauCeti.SheafOfModules.monoidalCategory (O.over U)
  letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
  letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over V)
  letI : MonoidalCategory Y.left.Modules := TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
  letI : MonoidalCategory (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf O).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (O.over U)
  letI : MonoidalCategory (SheafOfModules
      ((TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).over V)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over V)
  haveI : CategoryTheory.RepresentablyFlat (Opens.map a) := instRepresentablyFlatOpensCarrierMap a
  haveI : CategoryTheory.Limits.PreservesFiniteLimits (Opens.map a) :=
    CategoryTheory.preservesFiniteLimits_of_flat (Opens.map a)
  haveI : CategoryTheory.Limits.PreservesFiniteLimits (Over.post (X := V) (Opens.map a)) :=
    inferInstance
  haveI : CategoryTheory.RepresentablyFlat (Over.post (X := V) (Opens.map a)) :=
    CategoryTheory.flat_of_preservesFiniteLimits _
  haveI : (Over.post (X := V) (Opens.map a)).IsContinuous
      ((Opens.grothendieckTopology Y.left).over V)
      ((Opens.grothendieckTopology (ComplexPoint Y)).over U) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreservingOfFlat _ _)
      ((coverPreserving_opens_map a).overPost V)
  haveI : (PresheafOfModules.pushforward ψ_V.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  haveI : (SheafOfModules.pushforward ψ_V).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward ψ_V
  letI : (SheafOfModules.pullback ψ_V).OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal ψ_V
  letI : (SheafOfModules.pushforward ψ_V).LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal ψ_V
  letI : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
  letI : (SheafOfModules.pushforward φ).LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal φ
  -- restriction to `U` and to `V` as left adjoints
  let adjU : @Adjunction (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf O)) _
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (O.over U))) _
      (SheafOfModules.pushforward (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf O).over U)))
      (SheafOfModules.pushforward
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf O) U)) :=
    SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf O) U
  let adjV : @Adjunction (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) _
      (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))) _
      (SheafOfModules.pushforward (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).over V)))
      (SheafOfModules.pushforward
        (SheafOfModules.pushforwardOver
          (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V)) :=
    SheafOfModules.overPushforwardOverAdj (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V
  letI lU := SheafOfModules.pushforwardLaxMonoidal (S := O) (R := O.over U)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf O) U)
  letI lV := SheafOfModules.pushforwardLaxMonoidal (S := Y.left.sheaf) (R := Y.left.sheaf.over V)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V)
  letI oU := adjU.leftAdjointOplaxMonoidal
  letI oV := adjV.leftAdjointOplaxMonoidal
  haveI : adjU.IsMonoidal := inferInstanceAs (letI := adjU.leftAdjointOplaxMonoidal; adjU.IsMonoidal)
  haveI : adjV.IsMonoidal := inferInstanceAs (letI := adjV.leftAdjointOplaxMonoidal; adjV.IsMonoidal)
  let adjF := SheafOfModules.pullbackPushforwardAdjunction φ
  let adjψ := SheafOfModules.pullbackPushforwardAdjunction ψ_V
  let adj₁ := adjF.comp adjU
  let adj₂ := adjV.comp adjψ
  -- the right adjoints agree, monoidally
  have hδU : IsIso (Functor.OplaxMonoidal.δ (self := oU) _ (F.obj A) (F.obj B)) :=
    isIso_δ_overPushforwardOverAdj (R := O) U (F.obj A) (F.obj B)
  have hδV : IsIso (Functor.OplaxMonoidal.δ (self := oV) _ A B) :=
    isIso_δ_overPushforwardOverAdj (R := Y.left.sheaf) V A B
  have h₂ := isIso_δ_comp (iF := oV) _ _ A B hδV hV
  -- the two composite right adjoints are pushforwards along isomorphic functors
  haveI : (Opens.map a ⋙ Over.star U).IsContinuous (Opens.grothendieckTopology Y.left)
      ((Opens.grothendieckTopology (ComplexPoint Y)).over U) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology (ComplexPoint Y)) _
  haveI : (Over.star V ⋙ Over.post (Opens.map a)).IsContinuous (Opens.grothendieckTopology Y.left)
      ((Opens.grothendieckTopology (ComplexPoint Y)).over U) :=
    Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology Y.left).over V) _
  have hle : ∀ W : Y.left.Opens,
      ((Over.star V ⋙ Over.post (Opens.map a)).obj W).left = ((Opens.map a ⋙ Over.star U).obj W).left := by
    intro W
    change (Opens.map a).obj (V ⨯ W) = (U ⨯ (Opens.map a).obj W)
    apply le_antisymm
    · exact (Limits.prod.lift ((Opens.map a).map Limits.prod.fst) ((Opens.map a).map Limits.prod.snd) :
        (Opens.map a).obj (V ⨯ W) ⟶ (U ⨯ (Opens.map a).obj W)).le
    · intro x hx
      have h1 : x ∈ U := (Limits.prod.fst : U ⨯ (Opens.map a).obj W ⟶ U).le hx
      have h2 : x ∈ (Opens.map a).obj W :=
        (Limits.prod.snd : U ⨯ (Opens.map a).obj W ⟶ (Opens.map a).obj W).le hx
      exact (Limits.prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right) : V ⊓ W ⟶ V ⨯ W).le
        ⟨h1, h2⟩
  let e : Over.star V ⋙ Over.post (Opens.map a) ≅ Opens.map a ⋙ Over.star U :=
    NatIso.ofComponents (fun W ↦ Over.isoMk (eqToIso (hle W)) (Subsingleton.elim _ _))
      (fun _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _))
  let φ₁ : TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf ⟶
      ((Opens.map a ⋙ Over.star U).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        ((Opens.grothendieckTopology (ComplexPoint Y)).over U)).obj
        (TauCeti.SheafOfModules.ringCatSheaf (O.over U)) :=
    φ ≫ ((Opens.map a).sheafPushforwardContinuous RingCat _ _).map
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf O) U)
  let φ₂ : TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf ⟶
      ((Over.star V ⋙ Over.post (Opens.map a)).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        ((Opens.grothendieckTopology (ComplexPoint Y)).over U)).obj
        (TauCeti.SheafOfModules.ringCatSheaf (O.over U)) :=
    SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V ≫
      ((Over.star V).sheafPushforwardContinuous RingCat _ _).map ψ_V
  have he : φ₁ ≫ (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat _ _).app
      (TauCeti.SheafOfModules.ringCatSheaf (O.over U)) = φ₂ := by
    ext W s
    have hnat := ConcreteCategory.congr_hom
      (φ.hom.naturality (Limits.prod.snd : V ⨯ W.unop ⟶ W.unop).op) s
    dsimp [φ₁, φ₂, ψ_V, SheafOfModules.pushforwardOver] at hnat ⊢
    refine Eq.trans ?_ hnat.symm
    change ((TauCeti.SheafOfModules.ringCatSheaf O).obj.map _ ≫
      (TauCeti.SheafOfModules.ringCatSheaf O).obj.map _) (φ.hom.app W s) =
      (TauCeti.SheafOfModules.ringCatSheaf O).obj.map _ (φ.hom.app W s)
    exact ConcreteCategory.congr_hom
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))) _
  let τ₂a := SheafOfModules.pushforwardNatTrans.{0} φ₁ e.hom
  let τ₂b := (SheafOfModules.pushforwardCongr.{0} he).hom
  let τ₁ := (SheafOfModules.pushforwardComp.{0} (R' := TauCeti.SheafOfModules.ringCatSheaf (O.over U)) φ
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf O) U)).hom
  let τ₃ := (SheafOfModules.pushforwardComp.{0}
        (R := TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))
        (R' := TauCeti.SheafOfModules.ringCatSheaf (O.over U))
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V)
        ψ_V).inv
  haveI : IsIso τ₂a := (SheafOfModules.pushforwardNatIso.{0} φ₁ e).isIso_hom
  haveI : NatTrans.IsMonoidal τ₂a := isMonoidal_pushforwardNatTrans φ₁ e.hom
  haveI : NatTrans.IsMonoidal τ₁ :=
    SheafOfModules.isMonoidal_pushforwardComp_hom (T := O.over U) φ
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf O) U)
  haveI : NatTrans.IsMonoidal τ₂b := inferInstance
  haveI : NatTrans.IsMonoidal (SheafOfModules.pushforwardComp.{0}
        (R := TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))
        (R' := TauCeti.SheafOfModules.ringCatSheaf (O.over U))
        (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V)
        ψ_V).hom :=
    SheafOfModules.isMonoidal_pushforwardComp_hom (R := Y.left.sheaf.over V) (T := O.over U)
      (SheafOfModules.pushforwardOver (R := TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf) V) ψ_V
  haveI : NatTrans.IsMonoidal τ₃ := inferInstance
  haveI : IsIso τ₁ := Iso.isIso_hom _
  haveI : IsIso τ₂b := Iso.isIso_hom _
  haveI : IsIso τ₃ := Iso.isIso_inv _
  have h₁ := isIso_δ_of_conjugate adj₁ adj₂ (τ₁ ≫ τ₂a ≫ τ₂b ≫ τ₃)
    (IsIso.comp_isIso' (by assumption) (IsIso.comp_isIso' (by assumption)
      (IsIso.comp_isIso' (by assumption) (by assumption))))
    (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ τ₁ _ _ _ _ (by assumption)
      (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ τ₂a _ _ _ _ (by assumption)
        (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ τ₂b _ _ _ _ (by assumption) (by assumption))))
      A B h₂
  exact isIso_map_δ_of_comp (iF := SheafOfModules.pullbackOplaxMonoidal φ) (iG := oU) _ _ A B h₁ hδU

end HodgeAtoms
end
