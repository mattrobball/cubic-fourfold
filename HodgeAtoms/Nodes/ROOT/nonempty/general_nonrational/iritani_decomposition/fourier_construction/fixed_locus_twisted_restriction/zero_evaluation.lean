module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_component
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_unit
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.descended_action.api
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack HodgeAtoms.BigJAssembly

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] degreeStableMapProperty_isClosed

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "out(" Z ")" => (StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl) : StackOver.Hom Z pt₀)
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

/-- Paste three cells: the square of the centre, the square of the split and the
evaluation of the fixed component. -/
theorem BigJAssembly.zeroCell {B : Type*} [Bicategory B] {U X W M R Z : B}
    (j : U ⟶ X) (e : X ⟶ W) (τ : W ⟶ M) (ψ : X ⟶ R) (t : R ⟶ M) (q : U ⟶ Z) (k : Z ⟶ R)
    (inc : Z ⟶ M) (h1 : Nonempty (e ≫ τ ≅ ψ ≫ t)) (h2 : Nonempty (q ≫ k ≅ j ≫ ψ))
    (h3 : Nonempty (inc ≅ k ≫ t)) : Nonempty ((j ≫ e) ≫ τ ≅ q ≫ inc) := by
  obtain ⟨a⟩ := h1
  obtain ⟨b⟩ := h2
  obtain ⟨c⟩ := h3
  exact ⟨α_ j e τ ≪≫ Bicategory.whiskerLeftIso j a ≪≫ (α_ j ψ t).symm ≪≫
    Bicategory.whiskerRightIso b.symm t ≪≫ α_ q k t ≪≫ Bicategory.whiskerLeftIso q c.symm⟩

/-- The resolution of the obstruction theory of a two-term morphism is the presented object. -/
theorem BigJAssembly.twoTermResolutionIso {X B : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (A : RelativeDmCotangentPresentation f)
    {E : DerivedCategory (DifferentialStackModules X)}
    (P : GlobalTwoTermPresentation X hX E) (φ : E ⟶ A.cotangentObject hX hB)
    [h₁ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [h₂ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)] :
    Nonempty (DerivedCategory.Q.obj
      (relativeObstructionTheoryOfTwoTermMorphism hX hB A P φ).resolution ≅ E) := by
  have h := relativeObstructionTheoryOfTwoTermMorphism_induction hX hB A P φ
    (motive := fun _ M _ => Nonempty (M ≅ E)) (fun _ e => ⟨e⟩)
  exact h

/-- The fixing cell at a unit group point, for any action equal to the extension of the
strict slice action. -/
theorem BigJAssembly.zeroFixUnitAux (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    (hT : IsSplitTorusOver T') (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Fs : FppfSliceStack S)
    (α : (trivialCoherentAction (yonedaGrp.obj T') Fs.val).action ⟶ (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action.action) :
    ∀ (act' : DmStackGroupAction (G := (T').X) (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack).X (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack).toBase)
        (_ : act' = sliceExtensionDmStackGroupAction
          (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
          (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
          (degreeStableMapStrictSliceAction Y T' hT n β))
        (θ' : Cell((groupSchemeActionProduct (T').X (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack)).X, (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack).X;
          (coherentActionMorphism (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action).left, act'.smul)),
        IsStrictCoherentActionComparison (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action
          (degreeStableMapStrictSliceAction Y T' hT n β) act'.smul θ' →
        ∀ (V₁ : Scheme.{0}) (y : (groupSchemeActionProduct (T').X
          (OnBase Fs)).X.toSchPseudofunctor.obj ⟨op V₁⟩),
        y.fst.down.as = y.fst.down.as ≫ (T').X.hom ≫ (MonObj.one (X := (T').X)).left →
          ∃ e, cellAt (coherentFixingCell T' Fs (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action α ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (groupSchemeActionProductMap (T').X (coherentActionUnderlyingMap T' Fs
              (trivialCoherentAction (yonedaGrp.obj T') Fs.val) (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action α)).left θ').hom
            ⟨op V₁⟩ y = eqToHom e := by
  intro act' h
  subst h
  intro θ' hθ' V₁ y hy
  exact bigJFixed_fix_unit T' Fs _ _ α (degreeStableMapStrictSliceAction Y T' hT n β) θ' hθ' V₁ y hy

/-- At a unit group point the fixing cell of a fixed component of the stable maps, followed
by the strict comparison with the descended action, is an equality arrow. -/
theorem BigJAssembly.zeroFixUnit (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    (hT : IsSplitTorusOver T') (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Fs : FppfSliceStack S)
    (α : (trivialCoherentAction (yonedaGrp.obj T') Fs.val).action ⟶ (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action.action) :
    ∀ (θ : Cell((groupSchemeActionProduct (T').X (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack)).X, (OnBase (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack).X;
          (coherentActionMorphism (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action).left,
          (torusStableMapPostcompositionAction Y T' hT n β).descendedAction.smul)),
        IsStrictCoherentActionComparison (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action
          (degreeStableMapStrictSliceAction Y T' hT n β)
          (torusStableMapPostcompositionAction Y T' hT n β).descendedAction.smul θ →
        ∀ (V₁ : Scheme.{0}) (y : (groupSchemeActionProduct (T').X
          (OnBase Fs)).X.toSchPseudofunctor.obj ⟨op V₁⟩),
        y.fst.down.as = y.fst.down.as ≫ (T').X.hom ≫ (MonObj.one (X := (T').X)).left →
          ∃ e, cellAt (coherentFixingCell T' Fs (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action α ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (groupSchemeActionProductMap (T').X (coherentActionUnderlyingMap T' Fs
              (trivialCoherentAction (yonedaGrp.obj T') Fs.val) (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action α)).left θ).hom
            ⟨op V₁⟩ y = eqToHom e := by
  intro θ hθ
  exact BigJAssembly.zeroFixUnitAux Y hT n β Fs α _ (torusStableMapPostcompositionAction_descendedAction Y T' hT n β) θ hθ

/-- The class input of the case of no arm, from the evaluation of the fixed component
and the comparison of the tower with the stable maps to the centre. -/
theorem BigJAssembly.zeroClassOfEvaluation
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    [MulAction ℂˣ (ComplexPoint Y.over)] (hfix : IsTorusFixedComponent Y F i)
    (b : T' ⟶ T') (hb : TauCeti.GroupScheme.IsIsogeny b) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ)
    (hT : IsSplitTorusOver T') {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    [inst : ModObj (T').X Y.over]
    (hinst : inst = CategoryTheory.Mod.scalarRestriction (b ≫ chr ≫ cochr).hom.hom Y.over) :
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let W := stableMapDMRealization F n β₂
    let hW := stableMapDMRealization_dm F n β₂
    ∀ {actS : DmStackGroupAction (G := (T').X) base.X base.toBase}
      {m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS}
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom))
      (_ : IsMarkedNaturalStableMapObstructionTheory Y T' hT (𝟙 T') n β E)
      {u₁ u₀ : ℕ} (_ : E.underlying.HasRanks u₁ u₀)
      {R : StackOver S} {toM : StackOver.Hom R M} {c : ConnectedComponents (StackPoints R.X)}
      (I : FixedComponentLocalizationInclusion X toM c)
      {x : LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1)}
      (hx : CoherentFixedComponentContribution 1 I.stack I.isDM X.stack rfl X.isDM.1 hS
        X.action (degreeStableMapStrictSliceAction Y T' hT n β) act hGX I.equivariant
        E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso
        (trivialEquivariantDMStack I.stack I.isDM 1) x)
      (proper : dmFiniteTypeProperStacks.IsProperStack (OnBase I.stack))
      {U : Over (AlgSpace.ofScheme.obj S)}
      (π : StackOver.Hom (OnBase I.stack) (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack (OnBase I.stack) I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (poly : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj U) ℂ))
      (word : Module.End (Localization (equivariantChowDenominators.{0} 1))
        (LocalizedEquivariantChow (trivialEquivariantDMStack I.stack I.isDM 1)))
      {fixed : Fixed R c}
      (_ : ComponentEvaluation E.sourceDescent hx proper π hc coeff poly word I.component
        I.isComponent fixed)
      {r : Request} {a : Tower r} {ψ : StackOver.Hom (OnBase a.X) R} {p : Part a fixed ψ}
      (endpoint : Split p)
      (A₂ : PrestableTheory F n β₂)
      (ho : ∀ (T₁ : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T₁))),
        A₂.base.str ((A₂.p.app (.mk (op T₁))).toFunctor.obj x) = W.str x)
      {s₁ s₀ : ℕ}
      (J : BehrendFantechiConeWitness (E := A₂.theory.pot) hW A₂.theory.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) A₂.p ho) s₁ s₀)
      (e : StackOver.Hom (OnBase a.X) W) (_ : e.left.IsFiberwiseEquiv)
      (he : IsProperMorphismDMStacks a.hX hW e)
      (hk : a.k = ((n : ℤ) - 3) + s₀ - s₁)
      (_ : chowProperPushforward ℂ _ a.hX hW e he (rationalChowReindex hk a.V) =
        behrendFantechiVirtualClass hW A₂.theory.hB_dim
          (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) A₂.p ho) A₂.theory.pot J)
      (τ : StackInGroupoids.Hom W.X M.X)
      (_ : ∀ B : PrestableTheory Y n β, BigJFixedNocutGeometry i B A₂ τ)
      (_ : Nonempty (Cell((OnBase a.X).X, M.X; e.left.vcomp τ, ψ.left.vcomp toM.left))),
      endpoint.ClassInput := by
  refine fun {actS} {m} E hE {u₁ u₀} ranks {R} {toM} {c} I {x} hx proper {U} π hc coeff poly word
    {fixed} hev {r} {a} {ψ} {p} endpoint A₂ ho {s₁ s₀} J e ee he hk model τ geom hτ => ?_
  have ne : Nonempty (StackPoints fixed.Z.X) := by
    obtain ⟨a₀,ha₀⟩ := ConnectedComponents.surjective_coe c
    have h : a₀ ∈ Set.range (stackPointsMap fixed.ι.left) := by
      rw [isStackConnectedComponentInclusion_range_eq fixed.hi]
      exact ha₀
    exact ⟨h.choose⟩
  have x₀ : Nonempty (GeometricPoint (p.D.toStackOver (OnBase a.X)).X) :=
    haveI := endpoint.ne
    Stack.bigJFixed_split_point endpoint.q endpoint.I endpoint.b endpoint.surj endpoint.rep
      endpoint.triv
  clear ne
  have hχ0 : χ ≠ 0 := bigJFixed_isogeny_nonzero b hb (Finsupp.single_ne_zero.mpr one_ne_zero) hχ
  have hha : (torusStableMapPostcompositionAction Y T' hT n β).descendedAction.smul =
      (torusStableMapPostcompositionAction Y T' hT n β).descendedAction.smul := rfl
  cases hev with
  | mk θ hθ desc hdesc hA cell C Wd P h₀ h₁ r₁ r₀ H d hd q corr v hq hm hv =>
    obtain ⟨x₀⟩ := x₀
    have hu2 := BigJAssembly.zeroFixUnit Y hT n β I.stack I.equivariant θ hθ
    have ct := BigJAssembly.zeroCell (B := SchPseudofunctor.{0})
      (p.D.inclusionOver (OnBase a.X)).left e.left τ ψ.left toM.left endpoint.q.left
      I.component.left
      (coherentActionUnderlyingMap T' I.stack
        (trivialCoherentAction (yonedaGrp.obj T') I.stack.val)
        (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).stack
        (stableMapEquivariantChowStack Y T' hT n β (𝟙 T')).action I.equivariant).left
      hτ endpoint.comm ⟨I.overEvaluation⟩
    obtain ⟨ct⟩ := ct
    have iso := BigJAssembly.twoTermResolutionIso I.isDM.1 hA.1 C P _ (h₁ := h₀) (h₂ := h₁)
    obtain ⟨iso⟩ := iso
    let := endpoint.fin
    refine (Split.classInput_iff endpoint).mpr (Or.inr ?_)
    subst hinst
    exact Stack.bigJFixed_nocut_component a.hX p.hB (p.D.inclusionOver (OnBase a.X)) p.ho a.V hA
      (D := I.stack) I.isDM _ endpoint.q endpoint.I endpoint.b endpoint.et endpoint.surj
      endpoint.rep endpoint.triv _ H endpoint.flat endpoint.pure x₀
      (cmp endpoint.q out(OnBase I.stack)) (Bicategory.rightUnitor _).symm Y F i hw V hV hfix b χ hχ0 hχ hT A₂
      _ E hE hha ranks (stableMapDMRealization_dm F n β₂) ho J e ee he hk model τ geom
      _ ct _ θ hu2 desc hdesc Wd iso

end HodgeAtoms
