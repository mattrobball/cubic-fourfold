module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Convex.Contractible
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
public import Other.AlgebraicGeometry.Cohomology.GlobalSections

/-!
# The integral constant-sheaf/singular-cochain comparison on complex manifolds

Let `Y` be a Hausdorff, second-countable complex manifold modelled on `ℂⁿ` and `C^•` the
sheafified singular-cochain complex of `Y` with integer coefficients. The map
`σ_Y : H^k_sing(Y; ℤ) → H^k(Y, ℤ_Y)` is the composite of
* the map from ordinary singular cochains to global sections of `C^•`;
* the identification of global sections with morphisms `ℤ_Y[0] → C^•` in the derived category;
* the inverse of the augmentation `ℤ_Y[0] → C^•`, a quasi-isomorphism because chart balls give
  `Y` a basis of contractible open sets.

The map `σ_Y` is bijective, and the comparison `H^k(Y, ℤ_Y) ≃+ H^k_sing(Y; ℤ)` is its inverse.
Pullback along a holomorphic map `f : Y → Z` on constant-sheaf cohomology is `Ext`-functoriality
of the exact inverse-image functor of sheaves, together with `f^* ℤ_Z ≅ ℤ_Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff

/-- The canonical map `σ_Y : H^k_sing(Y; ℤ) → H^k(Y, ℤ_Y)` on a Hausdorff, second-countable complex
manifold `Y` modelled on `ℂⁿ`. A singular cocycle `c` goes to its germ `s` in `Γ(Y, C^k)`; the
morphism `ℤ_Y[0] → C^•[k]` sending `1` to `s` is composed in the derived category with the inverse
of the augmentation `ε : ℤ_Y[0] → C^•`, giving a class in `H^k(Y, ℤ_Y) = Ext^k(ℤ_Y, ℤ_Y)`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf"]
def HodgeAtoms.SheafSingular.singularToConstantSheafCohomology (n : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (k : ℕ) :
    Cohomology ℤ (TopCat.of Y) k →+ (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).H k :=
  let X : TopCat.{0} := TopCat.of Y
  -- Balls in charts form a basis of contractible open sets.
  have hX : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, x ∈ W ∧ ContractibleSpace W ∧ W ≤ V := by
    intro x V hxV
    let c := chartAt (Fin n → ℂ) (x : Y)
    have hx : (x : Y) ∈ c.source := mem_chart_source _ _
    have hU : c.target ∩ c.symm ⁻¹' (V : Set Y) ∈ nhds (c x) := by
      refine Filter.inter_mem (c.open_target.mem_nhds (c.map_source hx)) ?_
      refine c.continuousAt_symm (c.map_source hx) ?_
      rw [c.left_inv hx]
      exact V.isOpen.mem_nhds hxV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Metric.ball (c x) r ⊆ c.target := fun y hy ↦ (hball hy).1
    refine ⟨⟨c.symm '' Metric.ball (c x) r,
      c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub⟩,
      ⟨c x, Metric.mem_ball_self hr, c.left_inv hx⟩, ?_, ?_⟩
    · exact (c.symm.homeomorphOfImageSubsetSource hsub rfl).contractibleSpace_iff.mp
        ((convex_ball (c x) r).contractibleSpace (Metric.nonempty_ball.mpr hr))
    · rintro _ ⟨y, hy, rfl⟩
      exact (hball hy).2
  letI dC : HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (TopCat.Sheaf AddCommGrpCat.{0} X) := dC
  letI : Abelian (TopCat.Sheaf AddCommGrpCat.{0} X) := inferInstance
  letI : Abelian AddCommGrpCat.{0} := inferInstance
  letI : ∀ K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℤ,
      Localization.HasSmallLocalizedShiftedHom.{1}
        (HomologicalComplex.quasiIso (TopCat.Sheaf AddCommGrpCat.{0} X) (ComplexShape.up ℤ))
        ℤ K L := fun _ _ _ _ ↦
    Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
  let A := (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).obj (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))
  -- The augmentation `ε : ℤ_Y[0] → C^•`, a quasi-isomorphism.
  let ε : A ⟶ ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
      HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ X)
        ComplexShape.embeddingUpNat
  haveI hε : QuasiIso ε := by
    have := constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hX
    have : QuasiIso (HomologicalComplex.extendMap
        (constantsToSingularCochainSheafComplex ℤ X) ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr this
    dsimp only [ε]
    infer_instance
  -- Singular cohomology to the cohomology of `Γ(Y, C^•)`.
  let e₁ := ordinarySingularCohomologyEquivGlobalRaw ℤ X k
  let e₂ := (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℤ X) k).hom
  let e₃ := ((globalSingularCochainSheafComplex ℤ X).extendHomologyIso
    ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
  let F := TopCat.Sheaf.forget AddCommGrpCat X
  let E := (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
  letI : F.Additive := (fun (W : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} W).Additive)) X
  letI : E.Additive := by dsimp [E]; infer_instance
  letI : G.Additive := (fun (W : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W).Additive)) X
  let eComp : F ⋙ E ≅ G := Iso.refl _
  let eΓ : TopCat.Sheaf.globalSectionsComplexInt X ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat) ≅
      (globalSingularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ X)
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
          (singularCochainSheafComplex ℤ X)).symm
  let e₄ := (HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
  -- `Γ(Y, C^•) ≅ Hom^•(ℤ_Y[0], C^•)`, and its cohomology classes.
  let e₅ := (HomologicalComplex.homologyMapIso
    (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat))
      (k : ℤ)).symm.addCommGroupIsoToAddEquiv
  let e₆ := CochainComplex.HomComplex.homologyAddEquiv A ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat) (k : ℤ)
  -- A cohomology class of `Hom^•(ℤ_Y[0], C^•)` as a morphism in the derived category.
  let toDerived : CochainComplex.HomComplex.CohomologyClass A ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat) (k : ℤ) →+
      ShiftedHom (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj ((singularCochainSheafComplex ℤ X).extend ComplexShape.embeddingUpNat)) (k : ℤ) :=
    { toFun x := Localization.SmallShiftedHom.equiv _ DerivedCategory.Q x.toSmallShiftedHom
      map_zero' := by
        rw [← CochainComplex.HomComplex.CohomologyClass.mk_zero,
          CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk]
        simp
      map_add' α β := by
        obtain ⟨α, rfl⟩ := α.mk_surjective
        obtain ⟨β, rfl⟩ := β.mk_surjective
        rw [← CochainComplex.HomComplex.CohomologyClass.mk_add]
        simp only [CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk,
          map_add, ShiftedHom.map_add] }
  -- Invert the augmentation and read the result in Mathlib's `Ext`.
  let S := DerivedCategory.singleFunctorIsoCompQ (TopCat.Sheaf AddCommGrpCat.{0} X) 0
  let ι : TopCat.Sheaf.const X (AddCommGrpCat.of (ULift ℤ)) ⟶ (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)) :=
    (TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let pre := (DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).map ι ≫
    (S.app (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))).hom
  let post := inv (DerivedCategory.Q.map ε) ≫ (S.app (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))).inv
  -- Use the small `Ext` of the statement, not the one coming from the local derived category.
  letI : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} X) := inferInstance
  let eExt : (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)).H k ≃+
      ShiftedHom ((DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).obj
          (TopCat.Sheaf.const X (AddCommGrpCat.of (ULift ℤ))))
        ((DerivedCategory.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).obj (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)))
        (k : ℤ) :=
    Abelian.Ext.homAddEquiv
  eExt.symm.toAddMonoidHom.comp <| (Preadditive.leftComp _ pre).comp <|
    (Preadditive.rightComp _ ((shiftFunctor _ (k : ℤ)).map post)).comp <| toDerived.comp <|
      e₆.toAddMonoidHom.comp <| e₅.toAddMonoidHom.comp <| e₄.toAddMonoidHom.comp <|
        e₃.toAddMonoidHom.comp <| e₂.comp e₁.toAddMonoidHom


end
