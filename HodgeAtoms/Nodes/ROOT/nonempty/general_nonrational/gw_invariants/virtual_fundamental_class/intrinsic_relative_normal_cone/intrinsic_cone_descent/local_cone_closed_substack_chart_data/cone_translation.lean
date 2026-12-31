module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_points_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom

public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The chart law of a conormal differential: on every smooth chart of the stack it is the
ordinary conormal differential. -/
private def ConormalChartLaw
    {S : StackInGroupoids.{0}} {P U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (d₀ : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω) : Prop :=
  (∀ (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (Q : Scheme.{0}) [IsAffine Q]
      (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (r : Q ⟶ P) (s : Q ⟶ V)
      (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
      (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
      let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      let D := Q.relativeDifferentials R
      let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
      ∃ (hr : Flat r) (e : (Scheme.Modules.pullback r).obj Ω ≅ D),
        (Scheme.Modules.pullback g).map d₀ ≫
          (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
          (Scheme.Modules.pullback j).map e.hom =
        conormalCartesianMap sq ≫ d')

/-- Package the chosen ambient module and differential of a pair, with all choices abstract. -/
private theorem chartPairData
    {S : StackInGroupoids.{0}} {P U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (i : U ⟶ P) [IsClosedImmersion i] {V : U.Modules} {d : i.conormal.obj ⟶ V}
    {A B : P.Modules → Prop} (hΩ : ∃ Ω : P.Modules, A Ω ∧ B Ω)
    {Q : (i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj hΩ.choose) → Prop}
    (hd : ∃ d₀, Q d₀)
    (heq : (⟨V, d⟩ : Σ M : U.Modules, i.conormal.obj ⟶ M) =
      ⟨(Scheme.Modules.pullback i).obj hΩ.choose, hd.choose⟩)
    (law : ∀ d₀, Q d₀ → ConormalChartLaw p i hΩ.choose d₀)
    (hV : ∀ Ω, A Ω → Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω)) :
    ∃ (Ω : P.Modules)
      (_ : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω))
      (d₀ : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω),
      ConormalChartLaw p i Ω d₀ ∧
        (⟨V, d⟩ : Σ M : U.Modules, i.conormal.obj ⟶ M) =
          ⟨(Scheme.Modules.pullback i).obj Ω, d₀⟩ :=
  ⟨hΩ.choose, hV _ hΩ.choose_spec.1, hd.choose, law _ hd.choose_spec, heq⟩

/-- The pair of a chart cotangent differential is the restriction of a module on the ambient
scheme with a differential satisfying the chart law. -/
private theorem chartDifferentialData
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] (V : c.U.Modules)
    (d : c.i.conormal.obj ⟶ V) (h : IsChartCotangentDifferential hS a c V d) :
    ∃ (Ω : c.P.Modules)
      (_ : Scheme.Modules.isFiniteLocallyFree c.U ((Scheme.Modules.pullback c.i).obj Ω))
      (d₀ : c.i.conormal.obj ⟶ (Scheme.Modules.pullback c.i).obj Ω),
      ConormalChartLaw c.toTarget c.i Ω d₀ ∧
        (⟨V, d⟩ : Σ M : c.U.Modules, c.i.conormal.obj ⟶ M) =
          ⟨(Scheme.Modules.pullback c.i).obj Ω, d₀⟩ := by
  refine chartPairData c.toTarget c.i _ _ h.eq_model ?_ ?_
  · intro d₀ hd₀ R' V' eV v hv Q _ chart hc r s er es
    obtain ⟨e, hr, -, -, heq⟩ := hd₀ R' V' eV v hv Q chart hc r s er es
    exact ⟨hr, e, heq⟩
  · intro Ω hΩ
    have h := ((FiniteLocallyFreeSheaf.pullback c.i).obj ⟨Ω, hΩ⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h

/-- Translated points exist for a pair which restricts a differential with the chart law. -/
private theorem tangentPointsOfPair
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω))
    (d₀ : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (hchart : ConormalChartLaw p i Ω d₀)
    (V : U.Modules) (d : i.conormal.obj ⟶ V)
    (heq : (⟨V, d⟩ : Σ M : U.Modules, i.conormal.obj ⟶ M) =
      ⟨(Scheme.Modules.pullback i).obj Ω, d₀⟩)
    (T : Over U) (ψ : (Scheme.Modules.pullback T.hom).obj V ⟶ 𝟙_ T.left.Modules)
    (z : T ⟶ Over.mk i.normalConeToBase) :
    ∃ z' : T ⟶ Over.mk i.normalConeToBase,
      (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
          (Scheme.Modules.pullback T.hom).obj (𝟙_ U.Modules) from
        (normalConeCanonicalDegreeOne i).app (op T) z') =
        ((Scheme.Modules.pullback T.hom).map d ≫ ψ ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
        (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
            (Scheme.Modules.pullback T.hom).obj (𝟙_ U.Modules) from
          (normalConeCanonicalDegreeOne i).app (op T) z) := by
  cases heq
  obtain ⟨z', hz'⟩ := normalConeTangentPointsExist hS p smooth hp a i Ω hV d₀ hchart T
    ((totalSpaceDualHomEquiv ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ T).symm ψ) z
  rw [Equiv.apply_symm_apply] at hz'
  exact ⟨z', hz'⟩

/-- The module of a chart cotangent differential is finite locally free. -/
theorem isFiniteLocallyFree_of_isChartCotangentDifferential
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] (V : c.U.Modules)
    (d : c.i.conormal.obj ⟶ V) (h : IsChartCotangentDifferential hS a c V d) :
    Scheme.Modules.isFiniteLocallyFree c.U V := by
  obtain ⟨Ω, hV, d₀, -, heq⟩ := chartDifferentialData hS a c V d h
  rw [show V = (Scheme.Modules.pullback c.i).obj Ω from congrArg Sigma.fst heq]
  exact hV

/-- The normal cone of a chart is stable under translation by the image of a chart cotangent
differential `d : I/I² → V`: if a point of the cone has linear form `b` on the conormal sheaf and
`φ` is a linear form on `V`, then `φ ∘ d + b` is again the linear form of a point of the cone. -/
theorem normalCone_translation_stable_of_isChartCotangentDifferential
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (d₀ : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj d₀) :
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, hI⟩
    let d : I ⟶ V := ⟨d₀⟩
    let jc : ∀ T : Over c.U, (T ⟶ Over.mk c.i.normalConeToBase) →
        ((linearFunctionalsPresheaf c.U).obj (op I)).obj (op T) := fun T z =>
      let z' : T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver := z
      relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
        (z' ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
          c.i.normalConeToNormalSheafOver)
    ∀ (T : Over c.U) (φ : ((linearFunctionalsPresheaf c.U).obj (op V)).obj (op T))
      (z : T ⟶ Over.mk c.i.normalConeToBase),
      ∃ z' : T ⟶ Over.mk c.i.normalConeToBase,
        jc T z' =
          (((linearFunctionalsPresheaf c.U).map d.op).app (op T)) φ + jc T z := by
  intro I d jc T φ z
  let adj := Scheme.Modules.pullbackPushforwardAdjunction T.hom
  let φ' : V.obj ⟶ (Scheme.Modules.pushforward T.hom).obj (𝟙_ T.left.Modules) := φ
  let ψ := (adj.homEquiv V.obj (𝟙_ T.left.Modules)).symm φ'
  obtain ⟨Ω, hV, d₁, law, heq⟩ := chartDifferentialData hS a c V.obj d₀ hd
  obtain ⟨z', hz'⟩ := tangentPointsOfPair hS c.toTarget c.smooth
    (hS.diagonal c.P c.toTarget) a c.i Ω hV d₁ law V.obj d₀ heq T ψ z
  refine ⟨z', ?_⟩
  let P : (T ⟶ Over.mk c.i.normalConeToBase) →
      ((Scheme.Modules.pullback T.hom).obj c.i.conormal.obj ⟶ 𝟙_ T.left.Modules) := fun y =>
    relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T
      ((show T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver
          from y) ≫
        (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver)
  have hP : P z' = (Scheme.Modules.pullback T.hom).map d₀ ≫ ψ + P z := by
    rw [normalConeCanonicalDegreeOne_app, normalConeCanonicalDegreeOne_app] at hz'
    apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).1
    rw [Preadditive.add_comp, Category.assoc]
    exact hz'
  have hQ : ∀ y, adj.homEquiv c.i.conormal.obj (𝟙_ T.left.Modules) (P y) =
      relativeSpecSymmetricAlgebraHomEquiv c.i.conormal T
        ((show T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver
            from y) ≫
          (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
            c.i.normalConeToNormalSheafOver) := fun y => by
    simp only [P, relativeSpecSymmetricAlgebraPullbackHomEquiv_apply, adj]
    exact Equiv.apply_symm_apply _ _
  have h := (congrArg (adj.homEquiv c.i.conormal.obj (𝟙_ T.left.Modules)) hP).trans
    (adj.homAddEquiv_add _ _ _ _)
  have hψ : adj.homEquiv V.obj (𝟙_ T.left.Modules) ψ = φ' := Equiv.apply_symm_apply _ _
  rw [adj.homEquiv_naturality_left d₀ ψ, hψ, hQ, hQ] at h
  simp only [jc, relativeSpecSymmetricAlgebraHomAddEquiv_apply]
  exact h

/-- The normal cone of a chart is stable under translation by the image of the tangent directions of
a cotangent model: if a point of the cone has linear form `b` on the conormal sheaf and `φ` is a
linear form on the cotangent model, then `φ ∘ d + b` is again the linear form of a point of the
cone. -/
theorem CotangentNormalSheafCharts.normalCone_translation_stable
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p) :
    letI := c.isClosedImmersion
    let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
    let d : I ⟶ model.cotangent c := ⟨model.differential c⟩
    let jc : ∀ T : Over c.U, (T ⟶ Over.mk c.i.normalConeToBase) →
        ((linearFunctionalsPresheaf c.U).obj (op I)).obj (op T) := fun T z =>
      let z' : T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver := z
      relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
        (z' ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
          c.i.normalConeToNormalSheafOver)
    ∀ (T : Over c.U) (φ : ((linearFunctionalsPresheaf c.U).obj (op (model.cotangent c))).obj (op T))
      (z : T ⟶ Over.mk c.i.normalConeToBase),
      ∃ z' : T ⟶ Over.mk c.i.normalConeToBase,
        jc T z' =
          (((linearFunctionalsPresheaf c.U).map d.op).app (op T)) φ + jc T z := by
  let := c.isClosedImmersion
  exact normalCone_translation_stable_of_isChartCotangentDifferential model.targetAlgebraic
    model.targetAtlas c (model.conormalQC c) (model.cotangent c) (model.differential c)
    (model.cotangentModel c)

end HodgeAtoms.Stack
