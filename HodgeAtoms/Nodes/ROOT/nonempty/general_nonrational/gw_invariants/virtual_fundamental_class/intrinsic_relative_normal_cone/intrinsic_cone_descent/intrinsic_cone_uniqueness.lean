module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.lemmaA
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local instance intrinsicConeStrongTransHomCategory {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

universe u₁ u₂

/-- An object equal to a chosen witness has the property it was chosen for. -/
private lemma prop_of_eq_choose {α : Sort*} {P : α → Prop} (h : ∃ a, P a) {x : α}
    (hx : x = h.choose) : P x := by
  rw [hx]
  exact h.choose_spec

/-- An object of `N` lies in `P` exactly when any object of the fibre product over it lies in the
inverse image of `P`. -/
private lemma mem_iff_inverseImage_fst {N X Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (w : StackInGroupoids.Hom Y X)
    (P : N.toSchPseudofunctor.ObjectProperty) (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : N.toSchPseudofunctor.obj T) (y : Y.toSchPseudofunctor.obj T)
    (e : (π.app T).toFunctor.obj z ≅ (w.app T).toFunctor.obj y) :
    P.prop T z ↔ (inverseImage (TauCeti.Stack.twoFiberProduct.fst π w) P).prop T
      (show (twoFibreProductStack π w).toSchPseudofunctor.obj T from ⟨z, y, e⟩) :=
  Iff.rfl

/-- A point of `N` over `T` whose image in `X` classifies `t` restricts along `s ≫ q` to a point
whose image is the point of `X` given by the composite of `s`, `q` and `t`. -/
private lemma restricted_point_iso {N X S : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (p : StackInGroupoids.Hom X S)
    (chart : RelativeConeEmbeddingChart p) {T W Ahat : Scheme.{0}} (q : W ⟶ T)
    (t : StackInGroupoids.Hom (schemeStack T) X) (r : W ⟶ chart.U)
    (compat : (HodgeAtoms.schemeStackMap r).vcomp chart.toSource ≅
      (HodgeAtoms.schemeStackMap q).vcomp t)
    (s : Ahat ⟶ W) (z : N.toSchPseudofunctor.obj ⟨op T⟩)
    (ht : t = Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor T
      ((π.app ⟨op T⟩).toFunctor.obj z)) :
    Nonempty ((π.app ⟨op Ahat⟩).toFunctor.obj
        ((N.toSchPseudofunctor.map (s ≫ q).op.toLoc).toFunctor.obj z) ≅
      (((HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap q).vcomp t)).app
        ⟨op Ahat⟩).toFunctor.obj
          (show (schemeStack Ahat).toSchPseudofunctor.obj ⟨op Ahat⟩ from
            ULift.up (Discrete.mk (𝟙 Ahat)))) := by
  have compat' : (HodgeAtoms.schemeStackMap (s ≫ r)).vcomp chart.toSource ≅
      (HodgeAtoms.schemeStackMap (s ≫ q)).vcomp t := by
    refine (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_comp_eq s r)) chart.toSource).trans ?_
    refine (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).trans ?_
    refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ compat).trans ?_
    refine (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm.trans ?_
    exact eqToIso (congrArg (fun u => u.vcomp t) (schemeStackMap_comp_eq s q)).symm
  exact ⟨chartPoint_iso π z (s ≫ q) p chart (s ≫ r) t ht compat' ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp compat' ⟨op Ahat⟩)).app
      (show (schemeStack Ahat).toSchPseudofunctor.obj ⟨op Ahat⟩ from
        ULift.up (Discrete.mk (𝟙 Ahat)))⟩

set_option cleanup.letToHave false in
/-- Chosen local cone images agree on chart lifts. -/
private lemma intrinsicConeUniqueness_comparison {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hLocalData : localData = (localConeClosedSubstack F hF hStk site hX S hS smoothS
      finiteS p finiteX pOver relativeDM A (fun c => c) joint a).choose) :
    ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X}
      (b c : RelativeConeChartLift (p := p) w),
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.2.j b.chart).φ
        (coneNormalOver localData.1.projection b)) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localData.2.j c.chart).φ
        (coneNormalOver localData.1.projection c)) := by
  exact (prop_of_eq_choose _ hLocalData).2.2.2.1

/-- The local cones of two chart lifts of the same test scheme have the same image in the normal
sheaf, when the overlap condition holds. -/
private lemma saturatedImage_eq_of_coneOverlapData
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (localIncl : RelativeConeLocalInclusions model)
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₁ b₂ : RelativeConeChartLift (p := p) w)
    (comparison : coneQuotientOn localIncl.chartQ b₁ ⟶ coneQuotientOn localIncl.chartQ b₂)
    (hcomp : coneOverlapData model localIncl.chartQ localIncl.Q localIncl.eQ localIncl.action
      localIncl.j b₁ b₂ comparison) :
    saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (localIncl.j b₁.chart).φ (coneNormalOver model.projection b₁)) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (localIncl.j b₂.chart).φ (coneNormalOver model.projection b₂)) := by
  obtain ⟨g, wOver, A₀, A₁, equiv₀, equiv₁, βW, square, e₀, e₁, h₀, h₁, e, he, hrest⟩ :=
    (coneOverlapData_iff model localIncl.chartQ localIncl.Q localIncl.eQ
      localIncl.action localIncl.j b₁ b₂ comparison).mp hcomp
  obtain ⟨-, -, -, -, -, -, -, -, -, D₀, D₁, hD₀, hD₁, hEq⟩ := hrest
  subst hEq
  exact congrArg Pseudofunctor.ObjectProperty.mk (hD₀.symm.trans hD₁)

set_option cleanup.letToHave false in
/-- The two closed subcones have the same point membership after pullback to a common
ambient chart atlas refinement of a test scheme. -/
private lemma intrinsicConeUniqueness_key
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (localIncl : RelativeConeLocalInclusions model)
    (hcomp :
      ∀ {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
        (b c : RelativeConeChartLift (p := p) w),
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localIncl.j b.chart).φ
          (coneNormalOver model.projection b)) =
        saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (localIncl.j c.chart).φ
          (coneNormalOver model.projection c)))
    {C₁ C₂ : StackInGroupoids.{0}}
    (incl₁ : StackInGroupoids.Hom C₁ model.normal) (incl₂ : StackInGroupoids.Hom C₂ model.normal)
    (chart₁ chart₂ : RelativeConeEmbeddingChart p)
    (hA₁ : inverseImage (TauCeti.Stack.twoFiberProduct.fst model.projection chart₁.toSource)
        (saturatedImage incl₁) = saturatedImage (localIncl.j chart₁).φ)
    (hA₂ : inverseImage (TauCeti.Stack.twoFiberProduct.fst model.projection chart₂.toSource)
        (saturatedImage incl₂) = saturatedImage (localIncl.j chart₂).φ)
    {T W Ah Ahat : Scheme.{0}} (q : W ⟶ T) (t : StackInGroupoids.Hom (schemeStack T) X)
    (r₁ : W ⟶ chart₁.U) (r₂ : W ⟶ chart₂.U)
    (compat₁ : (HodgeAtoms.schemeStackMap r₁).vcomp chart₁.toSource ≅
      (HodgeAtoms.schemeStackMap q).vcomp t)
    (s : Ahat ⟶ W) (atilde : Ahat ⟶ Ah) (a₁ : Ah ⟶ chart₁.U) (a₂ : Ah ⟶ chart₂.U)
    (wA : (schemeStack Ah).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ha₁ : Etale a₁) (ha₂ : Etale a₂)
    (over₁ : (HodgeAtoms.schemeStackMap a₁).vcomp chart₁.toSource ≅ wA)
    (over₂ : (HodgeAtoms.schemeStackMap a₂).vcomp chart₂.toSource ≅ wA)
    (cellA : (HodgeAtoms.schemeStackMap atilde).vcomp wA ≅
      (HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap q).vcomp t))
    (z : model.normal.toSchPseudofunctor.obj ⟨op T⟩)
    (ht : t = Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor T
      ((model.projection.app ⟨op T⟩).toFunctor.obj z)) :
    (saturatedImage incl₁).prop ⟨op Ahat⟩
        ((model.normal.toSchPseudofunctor.map (s ≫ q).op.toLoc).toFunctor.obj z) ↔
      (saturatedImage incl₂).prop ⟨op Ahat⟩
        ((model.normal.toSchPseudofunctor.map (s ≫ q).op.toLoc).toFunctor.obj z) := by
  let wA' : (schemeStack Ahat).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap q).vcomp t)
  let b₁ : RelativeConeChartLift (p := p) wA := ⟨chart₁, a₁, ha₁, over₁⟩
  let b₂ : RelativeConeChartLift (p := p) wA := ⟨chart₂, a₂, ha₂, over₂⟩
  have hNW : inverseImage (TauCeti.Stack.twoFiberProduct.fst model.projection wA')
        (saturatedImage incl₁) =
      inverseImage (TauCeti.Stack.twoFiberProduct.fst model.projection wA')
        (saturatedImage incl₂) :=
    (inverseImage_fst_saturatedImage_eq_ambient model.projection b₁ (localIncl.j b₁.chart).φ
      atilde cellA hA₁).trans ((congrArg (inverseImage
        (normalFibreRestriction model.projection wA wA' atilde cellA))
        (hcomp b₁ b₂)).trans
      (inverseImage_fst_saturatedImage_eq_ambient model.projection b₂ (localIncl.j b₂.chart).φ
        atilde cellA hA₂).symm)
  obtain ⟨e⟩ := restricted_point_iso model.projection p chart₁ q t r₁ compat₁ s z ht
  rw [mem_iff_inverseImage_fst model.projection wA' (saturatedImage incl₁) _ _ _ e,
    mem_iff_inverseImage_fst model.projection wA' (saturatedImage incl₂) _ _ _ e, hNW]

set_option cleanup.letToHave false in
/-- Uniqueness of a closed subcone of the normal-sheaf stack `N` with prescribed equivariant
chart restrictions: two closed equivariant subcones of `N` whose restrictions along two jointly
surjective families of embedding charts are the local inclusions of `localConeClosedSubstack`
are equivalent over `N`, and any two such equivalences over `N` are related by a unique
compatible 2-isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_uniqueness"]
theorem intrinsicConeUniqueness {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hLocalData : localData = (localConeClosedSubstack F hF hStk site hX S hS smoothS
      finiteS p finiteX pOver relativeDM A (fun c => c) joint a).choose)
    {I₁ : Type u₁} {I₂ : Type u₂}
    (charts₁ : I₁ → RelativeConeEmbeddingChart p)
    (charts₂ : I₂ → RelativeConeEmbeddingChart p)
    (joint₁ : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (j : I₁) (R : SpaceRep (charts₁ j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (joint₂ : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (j : I₂) (R : SpaceRep (charts₂ j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (C₁ C₂ : StackInGroupoids.{0})
    (proj₁ : StackInGroupoids.Hom C₁ (StackOver.ofSlice F hF hStk).X)
    (proj₂ : StackInGroupoids.Hom C₂ (StackOver.ofSlice F hF hStk).X)
    (incl₁ : StackInGroupoids.Hom C₁ localData.1.normal)
    (incl₂ : StackInGroupoids.Hom C₂ localData.1.normal)
    (act₁ : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X C₁ proj₁
      (StackOver.ofSlice F hF hStk).toBase)
    (act₂ : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X C₂ proj₂
      (StackOver.ofSlice F hF hStk).toBase)
    (eq₁ : HodgeAtoms.Cones.EquivariantMorphism act₁ localData.1.action)
    (eq₂ : HodgeAtoms.Cones.EquivariantMorphism act₂ localData.1.action)
    (h₁ : IsClosedImmersion incl₁) (h₂ : IsClosedImmersion incl₂)
    (heq₁ : eq₁.φ = incl₁) (heq₂ : eq₂.φ = incl₂)
    (restrict₁ : ∀ i, EquivariantConeChartRestriction eq₁ (charts₁ i).toSource
      (localData.1.ground (charts₁ i)) (localData.1.baseOver (charts₁ i))
      (localData.2.j (charts₁ i)))
    (restrict₂ : ∀ i, EquivariantConeChartRestriction eq₂ (charts₂ i).toSource
      (localData.1.ground (charts₂ i)) (localData.1.baseOver (charts₂ i))
      (localData.2.j (charts₂ i))) :
    ∃ (e : Bicategory.Equivalence C₁.toSchPseudofunctor C₂.toSchPseudofunctor)
      (overN : e.hom ≫ incl₂ ≅ incl₁),
      ∀ (e₂ : Bicategory.Equivalence C₁.toSchPseudofunctor C₂.toSchPseudofunctor)
        (overN₂ : e₂.hom ≫ incl₂ ≅ incl₁),
        ∃! (θ : e.hom ≅ e₂.hom),
          Bicategory.whiskerRightIso θ incl₂ ≪≫ overN₂ = overN := by
  classical
  have hcomp {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X}
      (b c : RelativeConeChartLift (p := p) w) :=
    intrinsicConeUniqueness_comparison F hF hStk site S hS smoothS
    finiteS p pOver relativeDM finiteX joint a hX A localData hLocalData b c
  haveI : (saturatedImage incl₁).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  haveI : (saturatedImage incl₂).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  obtain ⟨E₁, hE₁⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      incl₁ h₁
  obtain ⟨E₂, hE₂⟩ :=
    HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
      incl₂ h₂
  have hsat : saturatedImage incl₁ = saturatedImage incl₂ := by
    have hprop : ∀ (T : Scheme.{0})
        (z : localData.1.normal.toSchPseudofunctor.obj ⟨op T⟩),
        (saturatedImage incl₁).prop ⟨op T⟩ z ↔ (saturatedImage incl₂).prop ⟨op T⟩ z := by
      intro T z
      let t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X :=
        Pseudofunctor.yonedaPullbackObj (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor T
          ((localData.1.projection.app ⟨op T⟩).toFunctor.obj z)
      obtain ⟨W, q, c₁, c₂, r₁, r₂, hq, hsurj, -, hcompat₁, hcompat₂⟩ :=
        exists_common_etale_cover p charts₁ charts₂ joint₁ joint₂ T t
      have hexists : ∀ x : T, ∃ (Ah Ahat : Scheme.{0}) (s : Ahat ⟶ W x) (atilde : Ahat ⟶ Ah)
          (a₁ : Ah ⟶ (charts₁ (c₁ x)).U) (a₂ : Ah ⟶ (charts₂ (c₂ x)).U)
          (wA : (schemeStack Ah).toSchPseudofunctor ⟶
            (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor),
          Etale a₁ ∧ Etale a₂ ∧ Etale s ∧ (∃ w' : Ahat, s w' = (hsurj x).choose) ∧
          Nonempty ((HodgeAtoms.schemeStackMap a₁).vcomp (charts₁ (c₁ x)).toSource ≅ wA) ∧
          Nonempty ((HodgeAtoms.schemeStackMap a₂).vcomp (charts₂ (c₂ x)).toSource ≅ wA) ∧
          Nonempty ((HodgeAtoms.schemeStackMap atilde).vcomp wA ≅
            (HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap (q x)).vcomp t)) :=
        fun x => exists_common_chart_atlas_refinement p (charts₁ (c₁ x)) (charts₂ (c₂ x))
          (q x) t (r₁ x) (r₂ x) (hcompat₁ x).some (hcompat₂ x).some (hsurj x).choose
      choose Ah Ahat s atilde a₁ a₂ wA ha₁ ha₂ hs hsurjAhat over₁ over₂ cellA using hexists
      let R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T :=
        Scheme.Cover.mkOfCovers (↥T) (fun x : T => Ahat x) (fun x => s x ≫ q x)
          (fun x => (hsurjAhat x).elim fun w' hw' => ⟨x, w', by
            simp only [Scheme.Hom.comp_apply]
            rw [hw']
            exact (hsurj x).choose_spec⟩)
          (fun x => by
            haveI := hs x
            haveI := hq x
            infer_instance)
      have key : ∀ x : T, E₁.objects.prop ⟨op (Ahat x)⟩
            ((localData.1.normal.toSchPseudofunctor.map (s x ≫ q x).op.toLoc).toFunctor.obj z) ↔
          E₂.objects.prop ⟨op (Ahat x)⟩
            ((localData.1.normal.toSchPseudofunctor.map (s x ≫ q x).op.toLoc).toFunctor.obj z) := by
        intro x
        rw [hE₁, hE₂]
        have hA₁ : inverseImage (TauCeti.Stack.twoFiberProduct.fst localData.1.projection
              (charts₁ (c₁ x)).toSource) (saturatedImage incl₁) =
            saturatedImage (localData.2.j (charts₁ (c₁ x))).φ := by
          have hA := inverseImage_fst_saturatedImage_eq eq₁ (charts₁ (c₁ x)).toSource
            (localData.1.ground (charts₁ (c₁ x))) (localData.1.baseOver (charts₁ (c₁ x)))
            (localData.2.j (charts₁ (c₁ x))) (restrict₁ (c₁ x))
          rwa [heq₁] at hA
        have hA₂ : inverseImage (TauCeti.Stack.twoFiberProduct.fst localData.1.projection
              (charts₂ (c₂ x)).toSource) (saturatedImage incl₂) =
            saturatedImage (localData.2.j (charts₂ (c₂ x))).φ := by
          have hA := inverseImage_fst_saturatedImage_eq eq₂ (charts₂ (c₂ x)).toSource
            (localData.1.ground (charts₂ (c₂ x))) (localData.1.baseOver (charts₂ (c₂ x)))
            (localData.2.j (charts₂ (c₂ x))) (restrict₂ (c₂ x))
          rwa [heq₂] at hA
        exact intrinsicConeUniqueness_key localData.1 localData.2 hcomp incl₁ incl₂
          (charts₁ (c₁ x)) (charts₂ (c₂ x)) hA₁ hA₂ (q x) t (r₁ x) (r₂ x) (hcompat₁ x).some
          (s x) (atilde x) (a₁ x) (a₂ x) (wA x) (ha₁ x) (ha₂ x) (over₁ x).some (over₂ x).some
          (cellA x).some z rfl
      have h1 := HodgeAtoms.IntrinsicConeDescent.ClosedSubstack.prop_iff_of_etaleCover E₁ R z
      have h2 := HodgeAtoms.IntrinsicConeDescent.ClosedSubstack.prop_iff_of_etaleCover E₂ R z
      rw [← hE₁, ← hE₂]
      exact h1.trans ((forall_congr' key).trans h2.symm)
    have hprop' : (saturatedImage incl₁).prop = (saturatedImage incl₂).prop := by
      funext T z
      exact propext (hprop T.as.unop z)
    exact congrArg Pseudofunctor.ObjectProperty.mk hprop'
  have hinv_id : ∀ P : localData.1.normal.toSchPseudofunctor.ObjectProperty,
      inverseImage (𝟙 localData.1.normal.toSchPseudofunctor) P = P := by
    intro P
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T y
    apply propext
    exact Iff.rfl
  have hmi₁ := HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_morphism_identifies
    incl₁ h₁ E₂ (𝟙 localData.1.normal.toSchPseudofunctor)
    (by rw [hinv_id E₂.objects, hE₂]; exact hsat)
  rw [HodgeAtoms.IntrinsicConeDescent.morphismIdentifies_iff] at hmi₁
  obtain ⟨⟨e₁, ⟨θ₁⟩⟩, -⟩ := hmi₁
  have hmi₂ := HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_morphism_identifies
    incl₂ h₂ E₂ (𝟙 localData.1.normal.toSchPseudofunctor)
    (by rw [hinv_id E₂.objects, hE₂])
  rw [HodgeAtoms.IntrinsicConeDescent.morphismIdentifies_iff] at hmi₂
  obtain ⟨⟨e₂, ⟨θ₂⟩⟩, -⟩ := hmi₂
  have overN : (e₁.trans e₂.symm).hom ≫ incl₂ ≅ incl₁ :=
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso e₁.hom
      (Bicategory.whiskerLeftIso e₂.symm.hom θ₂.symm ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso e₂.counit _ ≪≫
        Bicategory.leftUnitor _) ≪≫
    θ₁
  exact ⟨e₁.trans e₂.symm, overN, fun e₂' overN₂ =>
    test_unique_iso incl₁ incl₂ h₂ _ e₂' overN overN₂⟩

end HodgeAtoms.Stack
