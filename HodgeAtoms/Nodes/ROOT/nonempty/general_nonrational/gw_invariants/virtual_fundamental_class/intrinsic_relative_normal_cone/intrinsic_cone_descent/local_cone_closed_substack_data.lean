module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

theorem normalConeFactorsClosedUnderMapObjInstance {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (Hval : Cᵒᵖ ⥤ Type z)
    (jval : ∀ T : C, Hval.obj (op T) → B.obj.obj (op T)) :
    (normalConeObjectProperty J A B d Hval jval).IsClosedUnderMapObj where
  map_obj := by
    intro X Y x hx f
    rw [normalConeObjectProperty_prop] at hx ⊢
    exact NormalConeFactors_pullback J A B d Hval jval f.as.unop x hx

/-- The proposed quotient chart is the normal-cone quotient substack and maps by a
closed immersion to the cotangent-model quotient. The normal cone maps as a closed
subscheme to the additive relative spectrum of the conormal sheaf's symmetric
algebra, compatibly with its degree-one embedding. The chosen atlases send each
ambient point to the trivial torsor at its represented linear functional and each
normal-cone point to the trivial torsor at its degree-one image. Their square with
the two quotient presentations is equipped with a coherent 2-cartesian comparison. -/
@[no_expose] def chartClosedImmersionData
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {Base : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (chartQ : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) (Q : StackOver c.U)
    (eQ : Q.X.toSchPseudofunctor.CoGrothendieck ≌ chartQ.CoGrothendieck)
    (ι : Q.X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor) : Prop :=
  letI := c.isClosedImmersion
  let C := (Over.mk c.i.normalConeToBase)
  let Ic : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let Vc := model.cotangent c
  let dQ : Ic ⟶ Vc := ⟨model.differential c⟩
  let J := Scheme.fppfTopology.over c.U
  let Aval := (linearFunctionalsPresheaf c.U).obj (op Vc)
  let Bval := (linearFunctionalsPresheaf c.U).obj (op Ic)
  ∃ (hA : Presheaf.IsSheaf J Aval) (hB : Presheaf.IsSheaf J Bval),
    let A : Sheaf J AddCommGrpCat.{0} := ⟨Aval, hA⟩
    let B : Sheaf J AddCommGrpCat.{0} := ⟨Bval, hB⟩
    let δ : A ⟶ B := ⟨(linearFunctionalsPresheaf c.U).map (Quiver.Hom.op dQ)⟩
    let j : ∀ (T : Over c.U), (T ⟶ C) → B.obj.obj (op T) := fun T z =>
      let z' : T ⟶ (MorphismProperty.Over.forget _ _ c.U).obj c.i.normalConeOver := z
      relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T
        (z' ≫ (MorphismProperty.Over.forget _ _ c.U).map c.i.normalConeToNormalSheafOver)
    ∃ hQ : chartQ = normalConeQuotientSubstack J A B δ (yoneda.obj C) j,
      letI := normalConeFactorsClosedUnderMapObjInstance J A B δ (yoneda.obj C) j
      let incl : chartQ ⟶ abelianQuotientStack J A B δ :=
        eqToHom hQ ≫ (normalConeObjectProperty J A B δ (yoneda.obj C) j).ι
      let Bscheme := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op Ic)).X
      ∃ (eG : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck ≌
          (abelianQuotientStack J A B δ).CoGrothendieck)
        (iCone : C ⟶ Bscheme),
        (∀ x, (eQ.functor.obj x).base =
          Over.mk (((Q.toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
        (∀ x, (eG.functor.obj x).base =
          Over.mk ((((model.quotient c).toBase.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
        (∀ {x y : Q.X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
          Functor.IsHomLift (Over.forget c.U) m.base (eQ.functor.map m).base) ∧
        (∀ {x y : (model.quotient c).X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
          Functor.IsHomLift (Over.forget c.U) m.base (eG.functor.map m).base) ∧
        AlgebraicGeometry.IsClosedImmersion iCone.left ∧
        (∀ (T : Over c.U) (z : T ⟶ C),
          relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T (z ≫ iCone) =
            ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              (Scheme.Hom.conormal c.i).obj (𝟙_ T.left.Modules)).symm (j T z)) ∧
        (∃ inc : Pseudofunctor.CoGrothendieck.map ι ⋙ eG.functor ≅
            eQ.functor ⋙ Pseudofunctor.CoGrothendieck.map incl,
          ∀ x, Functor.IsHomLift (Over.forget c.U) (𝟙 x.base) (inc.hom.app x).base) ∧
        IsClosedImmersion (X := Q.X) (Y := (model.quotient c).X) ι ∧
        ∃ aC : (schemeStack C.left).toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor,
          let aN := model.atlas c
          (∀ (T : Over c.U) (t : T ⟶ Bscheme),
            let x := (aN.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk t.left))
            let tVal := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              Ic.1 (𝟙_ T.left.Modules) (relativeSpecSymmetricAlgebraPullbackHomEquiv Ic T t)
            ∃ (q : sliceQuotientObjects J A B δ T)
              (e : eG.functor.obj ⟨T.left, x⟩ ≅
                (⟨T, q⟩ : (abelianQuotientStack J A B δ).CoGrothendieck)),
              Nonempty (QuotientObject.Trivialization J A B δ T q tVal) ∧
              Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e.hom.base) ∧
          (∀ (T : Over c.U) (z : T ⟶ C),
            let x := (aC.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk z.left))
            ∃ (q : chartQ.obj ⟨op T⟩)
              (e : eQ.functor.obj ⟨T.left, x⟩ ≅ (⟨T, q⟩ : chartQ.CoGrothendieck)),
              Nonempty (QuotientObject.Trivialization J A B δ T
                ((incl.app ⟨op T⟩).toFunctor.obj q) (j T z)) ∧
              Functor.IsHomLift (Over.forget c.U) (𝟙 T.left) e.hom.base) ∧
          let topMap : (schemeStack C.left).toSchPseudofunctor ⟶
              (schemeStack Bscheme.left).toSchPseudofunctor := schemeStackMap iCone.left
          ∃ (square : (topMap ≫ aN) ≅ (aC ≫ ι))
            (cart : Bicategory.Equivalence (schemeStack C.left).toSchPseudofunctor
              (TauCeti.Stack.twoFiberProduct.{1, 0} aN ι))
            (top : cart.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} aN ι ≅ topMap)
            (left : cart.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} aN ι ≅ aC),
            top.hom ▷ aN ≫ square.hom =
              (associator cart.hom (TauCeti.Stack.twoFiberProduct.fst.{1, 0} aN ι) aN).hom ≫
              cart.hom ◁ (twoFibreProductComm aN ι).hom ≫
              (associator cart.hom (TauCeti.Stack.twoFiberProduct.snd.{1, 0} aN ι) ι).inv ≫ left.hom ▷ ι

/-- The map of normal-sheaf fibres induced by a map of test schemes over the source. -/
noncomputable def normalFibreRestriction
    {X N : StackInGroupoids.{0}} {U W : Scheme.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor) (f : W ⟶ U)
    (cell : (schemeStackMap f : (schemeStack W).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor) ≫ u ≅ w) :
    (twoFibreProductStack π w).toSchPseudofunctor ⟶
      (twoFibreProductStack π u).toSchPseudofunctor :=
  let fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} π w
  let snd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w
  let pasted := twoFibreProductComm.{0, 1} π w ≪≫ whiskerLeftIso snd cell.symm ≪≫
    (associator snd (schemeStackMap f) u).symm
  twoFibreProductLift.{0, 1} π u fst (snd ≫ schemeStackMap f) pasted

abbrev coneNormalOver {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) :=
  normalFibreRestriction π b.chart.toSource w b.map b.overSource

/-- A single embedding chart gives both smooth-ambient comparisons on each member of
an étale cover. The overlap comparison is identified by the resulting span. -/
@[no_expose] def coneOverlapAmbientData
    {B : Scheme.{0}} (base : StackOver B) (atlas : SmoothAtlas base.X.toSchPseudofunctor)
    {X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X base.X}
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (comparison : ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
      (b₀ b₁ : RelativeConeChartLift (p := p) w),
      coneQuotientOn chartQ b₀ ⟶ coneQuotientOn chartQ b₁)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) w) : Prop :=
  ∃ cover : Scheme.Cover.{0, 0} Scheme.etalePrecoverage W,
    ∀ i : cover.I₀,
      let r := cover.f i
      ∃ hr : Etale r,
        let b₀' := restrictConeChartLift b₀ r hr
        let b₁' := restrictConeChartLift b₁ r hr
        ∃ (common : RelativeConeChartLift (p := p) (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w))
          (ambient : RelativeConeAmbientQuotientComparisonData B b₀' b₁' (chartQ b₀'.chart)
            (chartQ b₁'.chart) (coneQuotientOn chartQ common)),
          ambient.refinementLift = common ∧ ambient.baseStack = base ∧ HEq ambient.atlas atlas ∧
          Nonempty (comparison b₀' common ≅ ambient.equivalence₀.hom) ∧
          Nonempty (comparison b₁' common ≅ ambient.equivalence₁.hom) ∧
          Nonempty (comparison b₀' b₁' ≫ comparison b₁' common ≅ comparison b₀' common)

/-- A comparison on total categories induces the fixed chart presentation after
postcomposing the test map with the chart lift. -/
@[no_expose] def coneRestrictsPresentation
    {U W : Scheme.{0}} {A C : StackInGroupoids.{0}} (f : W ⟶ U)
    (H : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (γ : StackInGroupoids.Hom A C)
    (e : A.toSchPseudofunctor.CoGrothendieck ≌
      ((Over.map f).op.toPseudofunctor.comp H).CoGrothendieck)
    (eChart : C.toSchPseudofunctor.CoGrothendieck ≌ H.CoGrothendieck) : Prop :=
  ∃ compare : Pseudofunctor.CoGrothendieck.map γ ⋙ eChart.functor ≅
      e.functor ⋙ coGrothendieckPrecomp (Over.map f) H,
    ∀ x, Functor.IsHomLift (Over.forget U) (𝟙 x.base) (compare.hom.app x).base

/-- Given a relative normal-sheaf model, chart stacks with supplied slice pseudofunctor
presentations and equivariant morphisms to the chart normal fibres, two lifts of
`w : W → X`, and a comparison of the restricted presentations, this predicate
asks for compatibility on the two base changes
`Rᵢ = Qᵢ ×_{Nᵢ} N_W`. Here `N_W` is the 2-fibre product defined by the normal-sheaf
projection and `w`. For a lift to a chart with scheme `Uᵢ`, the chart normal fibre is
`Nᵢ = N ×_X Uᵢ`. The defining maps of `Rᵢ` are the equivariant chart inclusion
`Qᵢ → Nᵢ` and the restriction `ρᵢ : N_W → Nᵢ` induced by the lift and the projections.
The specified equivalences
identify these base changes with the restricted presentations and commute with
the chart restrictions. The maps from the two actions to the pulled-back normal-sheaf
action are equivariant morphisms whose underlying maps are the inclusions. The comparison
is equivariant, commutes with projection, zero sections and actions, and induces the given
comparison of restricted presentations. The inclusions are closed immersions with equal
saturated full closed images. The local cone closed-substack theorem separately
identifies the supplied chart presentations with the chosen relative cone quotients. -/
@[no_expose] def coneOverlapData
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {B : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack B)}
    (model : CotangentNormalSheafCharts p pX)
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (eChart : ∀ c, (Q c).X.toSchPseudofunctor.CoGrothendieck ≌ (chartQ c).CoGrothendieck)
    (coneAction : ∀ c : RelativeConeEmbeddingChart p, PointedContractingA1Action (schemeStack c.U) (Q c).X (Q c).toBase
      (schemeStackMap (model.ground c)))
    (j : ∀ c : RelativeConeEmbeddingChart p, EquivariantMorphism (coneAction c)
      (model.action.pullback c.toSource (schemeStackMap (model.ground c)) (model.baseOver c)))
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) w)
    (comparison : coneQuotientOn chartQ b₀ ⟶ coneQuotientOn chartQ b₁) : Prop :=
  let π := model.projection
  let F₀ := coneQuotientOn chartQ b₀
  let F₁ := coneQuotientOn chartQ b₁
  let NW := twoFibreProductStack π w
  let ρ₀ : StackInGroupoids.Hom NW (twoFibreProductStack π b₀.chart.toSource) :=
    coneNormalOver π b₀
  let ρ₁ : StackInGroupoids.Hom NW (twoFibreProductStack π b₁.chart.toSource) :=
    coneNormalOver π b₁
  let j₀ := (j b₀.chart).φ
  let j₁ := (j b₁.chart).φ
  let R₀ := twoFibreProductStack j₀ ρ₀
  let R₁ := twoFibreProductStack j₁ ρ₁
  let i₀ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} j₀ ρ₀
  let i₁ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} j₁ ρ₁
  let toW := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w
  ∃ (g : W ⟶ B) (wOver : (w ≫ pX :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ schemeStackMap g)
    (A₀ : PointedContractingA1Action (schemeStack W) R₀ (i₀ ≫ toW) (schemeStackMap g))
    (A₁ : PointedContractingA1Action (schemeStack W) R₁ (i₁ ≫ toW) (schemeStackMap g))
    (equiv₀ : EquivariantMorphism A₀ (model.action.pullback w (schemeStackMap g) wOver))
    (equiv₁ : EquivariantMorphism A₁ (model.action.pullback w (schemeStackMap g) wOver))
    (βW : EquivariantMorphism A₀ A₁)
    (square : βW.φ ≫ i₁ ≅ i₀)
    (e₀ : R₀.toSchPseudofunctor.CoGrothendieck ≌ F₀.CoGrothendieck)
    (e₁ : R₁.toSchPseudofunctor.CoGrothendieck ≌ F₁.CoGrothendieck),
    ∃ (h₀ : equiv₀.φ = i₀) (h₁ : equiv₁.φ = i₁),
    let η := whiskerLeftIso βW.φ (eqToIso h₁) ≪≫ square ≪≫ eqToIso h₀.symm
    let m := βW.comp equiv₁
    ∃ (e : EquivariantIso m equiv₀),
      e.iso = η ∧
      whiskerRightIso e.iso toW ≪≫ equiv₀.overX = m.overX ∧
    (∀ x, (e₀.functor.obj x).base =
      Over.mk ((((i₀ ≫ toW).app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
    (∀ x, (e₁.functor.obj x).base =
      Over.mk ((((i₁ ≫ toW).app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
    coneRestrictsPresentation b₀.map (chartQ b₀.chart)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} j₀ ρ₀) e₀ (eChart b₀.chart) ∧
    coneRestrictsPresentation b₁.map (chartQ b₁.chart)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} j₁ ρ₁) e₁ (eChart b₁.chart) ∧
    (∃ transport : Pseudofunctor.CoGrothendieck.map βW.φ ⋙ e₁.functor ≅
        e₀.functor ⋙ Pseudofunctor.CoGrothendieck.map comparison,
      ∀ x, Functor.IsHomLift (Over.forget W) (𝟙 x.base) (transport.hom.app x).base) ∧
    (∀ T, (βW.φ.app T).toFunctor.IsEquivalence) ∧
    IsClosedImmersion (X := R₀) (Y := NW) i₀ ∧
    IsClosedImmersion (X := R₁) (Y := NW) i₁ ∧
    ∃ (D₀ D₁ : ClosedSubstack NW),
      D₀.objects.prop = (saturatedImage i₀).prop ∧ D₁.objects.prop = (saturatedImage i₁).prop ∧ D₀ = D₁

/-- Unfolding equation for `coneOverlapData`. -/
theorem coneOverlapData_iff
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {B : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack B)}
    (model : CotangentNormalSheafCharts p pX)
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (eChart : ∀ c, (Q c).X.toSchPseudofunctor.CoGrothendieck ≌ (chartQ c).CoGrothendieck)
    (coneAction : ∀ c : RelativeConeEmbeddingChart p, PointedContractingA1Action (schemeStack c.U) (Q c).X (Q c).toBase
      (schemeStackMap (model.ground c)))
    (j : ∀ c : RelativeConeEmbeddingChart p, EquivariantMorphism (coneAction c)
      (model.action.pullback c.toSource (schemeStackMap (model.ground c)) (model.baseOver c)))
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₀ b₁ : RelativeConeChartLift (p := p) w)
    (comparison : coneQuotientOn chartQ b₀ ⟶ coneQuotientOn chartQ b₁) :
    coneOverlapData model chartQ Q eChart coneAction j b₀ b₁ comparison ↔
  let π := model.projection
  let F₀ := coneQuotientOn chartQ b₀
  let F₁ := coneQuotientOn chartQ b₁
  let NW := twoFibreProductStack π w
  let ρ₀ : StackInGroupoids.Hom NW (twoFibreProductStack π b₀.chart.toSource) :=
    coneNormalOver π b₀
  let ρ₁ : StackInGroupoids.Hom NW (twoFibreProductStack π b₁.chart.toSource) :=
    coneNormalOver π b₁
  let j₀ := (j b₀.chart).φ
  let j₁ := (j b₁.chart).φ
  let R₀ := twoFibreProductStack j₀ ρ₀
  let R₁ := twoFibreProductStack j₁ ρ₁
  let i₀ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} j₀ ρ₀
  let i₁ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} j₁ ρ₁
  let toW := TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w
  ∃ (g : W ⟶ B) (wOver : (w ≫ pX :
      (schemeStack W).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ schemeStackMap g)
    (A₀ : PointedContractingA1Action (schemeStack W) R₀ (i₀ ≫ toW) (schemeStackMap g))
    (A₁ : PointedContractingA1Action (schemeStack W) R₁ (i₁ ≫ toW) (schemeStackMap g))
    (equiv₀ : EquivariantMorphism A₀ (model.action.pullback w (schemeStackMap g) wOver))
    (equiv₁ : EquivariantMorphism A₁ (model.action.pullback w (schemeStackMap g) wOver))
    (βW : EquivariantMorphism A₀ A₁)
    (square : βW.φ ≫ i₁ ≅ i₀)
    (e₀ : R₀.toSchPseudofunctor.CoGrothendieck ≌ F₀.CoGrothendieck)
    (e₁ : R₁.toSchPseudofunctor.CoGrothendieck ≌ F₁.CoGrothendieck),
    ∃ (h₀ : equiv₀.φ = i₀) (h₁ : equiv₁.φ = i₁),
    let η := whiskerLeftIso βW.φ (eqToIso h₁) ≪≫ square ≪≫ eqToIso h₀.symm
    let m := βW.comp equiv₁
    ∃ (e : EquivariantIso m equiv₀),
      e.iso = η ∧
      whiskerRightIso e.iso toW ≪≫ equiv₀.overX = m.overX ∧
    (∀ x, (e₀.functor.obj x).base =
      Over.mk ((((i₀ ≫ toW).app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
    (∀ x, (e₁.functor.obj x).base =
      Over.mk ((((i₁ ≫ toW).app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) ∧
    coneRestrictsPresentation b₀.map (chartQ b₀.chart)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} j₀ ρ₀) e₀ (eChart b₀.chart) ∧
    coneRestrictsPresentation b₁.map (chartQ b₁.chart)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} j₁ ρ₁) e₁ (eChart b₁.chart) ∧
    (∃ transport : Pseudofunctor.CoGrothendieck.map βW.φ ⋙ e₁.functor ≅
        e₀.functor ⋙ Pseudofunctor.CoGrothendieck.map comparison,
      ∀ x, Functor.IsHomLift (Over.forget W) (𝟙 x.base) (transport.hom.app x).base) ∧
    (∀ T, (βW.φ.app T).toFunctor.IsEquivalence) ∧
    IsClosedImmersion (X := R₀) (Y := NW) i₀ ∧
    IsClosedImmersion (X := R₁) (Y := NW) i₁ ∧
    ∃ (D₀ D₁ : ClosedSubstack NW),
      D₀.objects.prop = (saturatedImage i₀).prop ∧ D₁.objects.prop = (saturatedImage i₁).prop ∧ D₀ = D₁ := by
  rfl

/-- The chart overlap after an étale refinement agrees with the two-stage overlap, and
the saturated overlap image pulls back along the normal-fibre restriction. -/
@[no_expose] def coneRefinementData
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (j : ∀ c, StackInGroupoids.Hom (Q c).X (twoFibreProductStack π c.toSource))
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) : Prop :=
  let w' : (schemeStack W').toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let ρ := normalFibreRestriction π w w' r (Iso.refl w')
  let b' := restrictConeChartLift b r hr
  let jChart := j b.chart
  let α := coneNormalOver π b
  let α' := coneNormalOver π b'
  let q := TauCeti.Stack.twoFiberProduct.fst.{1, 0} jChart α
  let q' := TauCeti.Stack.twoFiberProduct.fst.{1, 0} jChart α'
  let i := TauCeti.Stack.twoFiberProduct.snd.{1, 0} jChart α
  let i' := TauCeti.Stack.twoFiberProduct.snd.{1, 0} jChart α'
  let R' := twoFibreProductStack jChart α'
  let first := TauCeti.Stack.twoFiberProduct.fst.{1, 0} i ρ
  let second := TauCeti.Stack.twoFiberProduct.snd.{1, 0} i ρ
  (∃ (e : Bicategory.Equivalence R'.toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{1, 0} i ρ))
    (chartProj : (e.hom ≫ first) ≫ q ≅ q')
    (normalProj : e.hom ≫ second ≅ i')
    (pasting : ρ ≫ α ≅ α'),
    whiskerRightIso chartProj jChart ≪≫ twoFibreProductComm jChart α' =
      associator (e.hom ≫ first) q jChart ≪≫
        whiskerLeftIso (e.hom ≫ first) (twoFibreProductComm jChart α) ≪≫
        (associator (e.hom ≫ first) i α).symm ≪≫
        whiskerRightIso (associator e.hom first i) α ≪≫
        whiskerRightIso (whiskerLeftIso e.hom (twoFibreProductComm i ρ)) α ≪≫
        whiskerRightIso (associator e.hom second ρ).symm α ≪≫
        associator (e.hom ≫ second) ρ α ≪≫
        whiskerLeftIso (e.hom ≫ second) pasting ≪≫
        whiskerRightIso normalProj α') ∧
  inverseImage ρ (saturatedImage i) = saturatedImage i'

/-- Expose the constructor form of `coneRefinementData` to proofs that assemble its
two-fibre-product and saturated-image clauses. -/
theorem coneRefinementData_iff
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (j : ∀ c, StackInGroupoids.Hom (Q c).X (twoFibreProductStack π c.toSource))
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    coneRefinementData π Q j b r hr ↔
      let w' : (schemeStack W').toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
        Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
      let ρ := normalFibreRestriction π w w' r (Iso.refl w')
      let b' := restrictConeChartLift b r hr
      let jChart := j b.chart
      let α := coneNormalOver π b
      let α' := coneNormalOver π b'
      let q := TauCeti.Stack.twoFiberProduct.fst.{1, 0} jChart α
      let q' := TauCeti.Stack.twoFiberProduct.fst.{1, 0} jChart α'
      let i := TauCeti.Stack.twoFiberProduct.snd.{1, 0} jChart α
      let i' := TauCeti.Stack.twoFiberProduct.snd.{1, 0} jChart α'
      let R' := twoFibreProductStack jChart α'
      let first := TauCeti.Stack.twoFiberProduct.fst.{1, 0} i ρ
      let second := TauCeti.Stack.twoFiberProduct.snd.{1, 0} i ρ
      (∃ (e : Bicategory.Equivalence R'.toSchPseudofunctor
          (TauCeti.Stack.twoFiberProduct.{1, 0} i ρ))
        (chartProj : (e.hom ≫ first) ≫ q ≅ q')
        (normalProj : e.hom ≫ second ≅ i')
        (pasting : ρ ≫ α ≅ α'),
        whiskerRightIso chartProj jChart ≪≫ twoFibreProductComm jChart α' =
          associator (e.hom ≫ first) q jChart ≪≫
            whiskerLeftIso (e.hom ≫ first) (twoFibreProductComm jChart α) ≪≫
            (associator (e.hom ≫ first) i α).symm ≪≫
            whiskerRightIso (associator e.hom first i) α ≪≫
            whiskerRightIso (whiskerLeftIso e.hom (twoFibreProductComm i ρ)) α ≪≫
            whiskerRightIso (associator e.hom second ρ).symm α ≪≫
            associator (e.hom ≫ second) ρ α ≪≫
            whiskerLeftIso (e.hom ≫ second) pasting ≪≫
            whiskerRightIso normalProj α') ∧
        inverseImage ρ (saturatedImage i) = saturatedImage i' := by
  rfl

set_option cleanup.letToHave false in
/-- The local normal-cone quotient presentations and equivariant closed immersions
into the fixed cotangent chart model. -/
structure RelativeConeLocalInclusions
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)} (model : CotangentNormalSheafCharts p pX) where
  chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}
  Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U
  eQ : ∀ c, (Q c).X.toSchPseudofunctor.CoGrothendieck ≌ (chartQ c).CoGrothendieck
  inclusion : ∀ c, (Q c).X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor
  chartQuotient : ∀ c,
    IsRelativeConeChartQuotient model.targetAlgebraic c model.targetAtlas (chartQ c)
  chartClosedImmersion : ∀ c,
    chartClosedImmersionData model c (chartQ c) (Q c) (eQ c) (inclusion c)
  action : ∀ c : RelativeConeEmbeddingChart p,
    PointedContractingA1Action (schemeStack c.U) (Q c).X (Q c).toBase
      (schemeStackMap (model.ground c))
  equivariantInclusion : ∀ c, EquivariantMorphism (action c) (model.quotientAction c)
  equivariantInclusionMap : ∀ c, (equivariantInclusion c).φ = inclusion c
  j : ∀ c : RelativeConeEmbeddingChart p, EquivariantMorphism (action c)
    (model.action.pullback c.toSource (schemeStackMap (model.ground c)) (model.baseOver c))
  jMap : ∀ c, (j c).φ = (equivariantInclusion c).φ ≫ (model.equivariant c).φ
  jClosedImmersion : ∀ c,
    IsClosedImmersion (X := (Q c).X) (Y := twoFibreProductStack model.projection c.toSource)
      (j c).φ

end HodgeAtoms.Stack
