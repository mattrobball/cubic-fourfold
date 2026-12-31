module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.over_pullback_good_truncation_iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_cochain_complex.api
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_restriction_triangle
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe w v u

set_option linter.style.haveILetI false

/-- The restriction triangle for two truncation comparisons already known
to be the normalized `goodTruncationNatIso` comparisons: after substituting
the identifications of the truncation functors and of the degreewise
functors, the transports in the normalized comparisons are identities by
proof irrelevance and the conclusion is the generic restriction triangle. -/
@[blueprint "good_truncation_restriction_triangle_of_normalized"]
theorem goodTruncationRestrictionTriangle_of_normalized
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
    [HasKernels A] [HasCokernels A] [HasKernels B] [HasCokernels B]
    [HasKernels C] [HasCokernels C]
    (G : A ⥤ B) (S : B ⥤ C) (D : A ⥤ C)
    [G.PreservesZeroMorphisms] [S.PreservesZeroMorphisms] [D.PreservesZeroMorphisms]
    [PreservesFiniteLimits G] [PreservesFiniteLimits S] [PreservesFiniteLimits D]
    [PreservesFiniteColimits G] [PreservesFiniteColimits S] [PreservesFiniteColimits D]
    (RU : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (R : CochainComplex B ℤ ⥤ CochainComplex C ℤ)
    (RV : CochainComplex A ℤ ⥤ CochainComplex C ℤ)
    (T : CochainComplex A ℤ ⥤ Arrow A)
    (TU : CochainComplex B ℤ ⥤ Arrow B)
    (TV : CochainComplex C ℤ ⥤ Arrow C)
    (eU : T ⋙ G.mapArrow ≅ RU ⋙ TU) (eV : T ⋙ D.mapArrow ≅ RV ⋙ TV)
    (hD : D = G ⋙ S)
    (hRU : RU = G.mapHomologicalComplex (ComplexShape.up ℤ))
    (hR : R = S.mapHomologicalComplex (ComplexShape.up ℤ))
    (hRV : RV = D.mapHomologicalComplex (ComplexShape.up ℤ))
    (hT : T = goodTruncationArrow A) (hTU : TU = goodTruncationArrow B)
    (hTV : TV = goodTruncationArrow C)
    (h1U : T ⋙ G.mapArrow = goodTruncationArrow A ⋙ G.mapArrow)
    (h2U : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ goodTruncationArrow B = RU ⋙ TU)
    (heU : eU = eqToIso h1U ≪≫ goodTruncationNatIso G ≪≫ eqToIso h2U)
    (h1V : T ⋙ D.mapArrow = goodTruncationArrow A ⋙ D.mapArrow)
    (h2V : D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ goodTruncationArrow C = RV ⋙ TV)
    (heV : eV = eqToIso h1V ≪≫ goodTruncationNatIso D ≪≫ eqToIso h2V) :
    ∃ (a : RU ⋙ R ≅ RV) (e : TU ⋙ S.mapArrow ≅ R ⋙ TV),
      ∀ K : CochainComplex A ℤ,
        S.mapArrow.map (eU.app K).hom ≫ (e.app (RU.obj K)).hom ≫ TV.map (a.hom.app K) =
          (eqToIso (congrArg Functor.mapArrow hD.symm)).hom.app (T.obj K) ≫ (eV.app K).hom := by
  subst hT
  subst hTU
  subst hTV
  subst hRU
  subst hR
  subst hRV
  subst heU
  subst heV
  have e1U : eqToIso h1U = Iso.refl _ :=
    (congrArg eqToIso (Subsingleton.elim h1U rfl)).trans (eqToIso_refl _)
  have e1V : eqToIso h1V = Iso.refl _ :=
    (congrArg eqToIso (Subsingleton.elim h1V rfl)).trans (eqToIso_refl _)
  have e2U : eqToIso h2U =
      eqToIso (congrArg (fun F => F ⋙ goodTruncationArrow B) rfl.symm) := by
    congr 1
  have e2V : eqToIso h2V =
      eqToIso (congrArg (fun F => F ⋙ goodTruncationArrow C) rfl.symm) := by
    congr 1
  rw [e1U, e2U, e1V, e2V]
  simp only [Iso.refl_trans]
  exact goodTruncationRestrictionTriangle G S D hD _ _ _ rfl rfl rfl

/-- Good truncation at `U` and at `V` satisfies the restriction triangle along
`f : V ⟶ U`, at arbitrary auxiliary zero-morphism structures on the three
sheaf categories. The functor `R` is the one of `HasChainCoherence` at those
structures: transport from the abelian zeros to the auxiliary zeros, apply
`S` degreewise, transport back to the abelian zeros. When the auxiliary
structures are the ambient instances, `T`, `TU`, `TV` and `R` are the actual
functors of `HasChainCoherence`. -/
@[blueprint "over_pullback_good_truncation_restriction_triangle"]
theorem overPullbackGoodTruncationRestrictionTriangle
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
    [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
    [hV : Abelian (Sheaf (J.over V) AddCommGrpCat.{w})]
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)] :
    let G := J.overPullback AddCommGrpCat.{w} U
    let S := J.overMapPullback AddCommGrpCat.{w} f
    let D := J.overPullback AddCommGrpCat.{w} V
    let zJ : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    let zU : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    let zV : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hV.toPreadditive
    ∀ [_hG0 : @Functor.PreservesZeroMorphisms _ _ _ _ zJ zU G]
      [_hS0 : @Functor.PreservesZeroMorphisms _ _ _ _ zU zV S]
      [_hD0 : @Functor.PreservesZeroMorphisms _ _ _ _ zJ zV D]
      [PreservesFiniteLimits G] [PreservesFiniteLimits S] [PreservesFiniteLimits D]
      [PreservesFiniteColimits G] [PreservesFiniteColimits S] [PreservesFiniteColimits D]
      {z'J : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})}
      [hKJ' : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      [hCJ' : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      {z'U : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})}
      [hKU' : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      [hCU' : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      {z'V : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w})}
      [hKV' : @HasKernels (Sheaf (J.over V) AddCommGrpCat.{w}) _ z'V]
      [hCV' : @HasCokernels (Sheaf (J.over V) AddCommGrpCat.{w}) _ z'V]
      [_hG0' : @Functor.PreservesZeroMorphisms _ _ _ _ z'J z'U G]
      [hS0' : @Functor.PreservesZeroMorphisms _ _ _ _ z'U z'V S]
      [_hD0' : @Functor.PreservesZeroMorphisms _ _ _ _ z'J z'V D],
    let RU := overPullbackCochainComplex J U AddCommGrpCat.{w}
    let RV := overPullbackCochainComplex J V AddCommGrpCat.{w}
    let R := transportComplexZero zU z'U ⋙
      @Functor.mapHomologicalComplex ℤ _ _ _ _ z'U z'V S hS0' (ComplexShape.up ℤ) ⋙
        transportComplexZero z'V zV
    let T := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
      zJ z'J hKJ' hCJ'
    let TU := @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
      zU z'U hKU' hCU'
    let TV := @transportedGoodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _
      zV z'V hKV' hCV'
    let eU : T ⋙ G.mapArrow ≅ RU ⋙ TU :=
      @overPullbackGoodTruncationIso _ _ J U hA hU _ _ z'J hKJ' hCJ' z'U hKU' hCU'
    let eV : T ⋙ D.mapArrow ≅ RV ⋙ TV :=
      @overPullbackGoodTruncationIso _ _ J V hA hV _ _ z'J hKJ' hCJ' z'V hKV' hCV'
    let c := eqToIso (congrArg Functor.mapArrow
      (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
    ∃ (a : RU ⋙ R ≅ RV) (e : TU ⋙ S.mapArrow ≅ R ⋙ TV),
      ∀ K : @HomologicalComplex ℤ (Sheaf J AddCommGrpCat.{w}) _ zJ (ComplexShape.up ℤ),
        S.mapArrow.map (eU.app K).hom ≫ (e.app (RU.obj K)).hom ≫ TV.map (a.hom.app K) =
          c.hom.app (T.obj K) ≫ (eV.app K).hom := by
  intro G S D zJ zU zV hG0 hS0 hD0 _ _ _ _ _ _ z'J
    hKJ' hCJ' z'U hKU' hCU' z'V hKV' hCV' hG0' hS0' hD0'
    RU RV R T TU TV eU eV c
  obtain rfl : z'J = zJ := Subsingleton.elim _ _
  obtain rfl : z'U = zU := Subsingleton.elim _ _
  obtain rfl : z'V = zV := Subsingleton.elim _ _
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) := zJ
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) := zU
  letI : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w}) := zV
  letI : HasKernels (Sheaf J AddCommGrpCat.{w}) := hKJ'
  letI : HasCokernels (Sheaf J AddCommGrpCat.{w}) := hCJ'
  letI : HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) := hKU'
  letI : HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) := hCU'
  letI : HasKernels (Sheaf (J.over V) AddCommGrpCat.{w}) := hKV'
  letI : HasCokernels (Sheaf (J.over V) AddCommGrpCat.{w}) := hCV'
  letI : G.PreservesZeroMorphisms := hG0
  letI : S.PreservesZeroMorphisms := hS0
  letI : D.PreservesZeroMorphisms := hD0
  have hD : D = G ⋙ S :=
    Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f
  have hRU : RU = G.mapHomologicalComplex (ComplexShape.up ℤ) :=
    overPullbackCochainComplex_eq_mapHomologicalComplex J U AddCommGrpCat.{w} hG0
  have hRV : RV = D.mapHomologicalComplex (ComplexShape.up ℤ) :=
    overPullbackCochainComplex_eq_mapHomologicalComplex J V AddCommGrpCat.{w} hD0
  have hR : R = S.mapHomologicalComplex (ComplexShape.up ℤ) := by
    show transportComplexZero zU zU ⋙ S.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        transportComplexZero zV zV = _
    rw [show transportComplexZero zU zU = 𝟭 _ from rfl,
      show transportComplexZero zV zV = 𝟭 _ from rfl, Functor.id_comp, Functor.comp_id]
  have hT : T = @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ' hCJ' := by
    show transportComplexZero zJ zJ ⋙
        @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ' hCJ' = _
    rw [show transportComplexZero zJ zJ = 𝟭 _ from rfl, Functor.id_comp]
  have hTU : TU = @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU' hCU' := by
    show transportComplexZero zU zU ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU' hCU' = _
    rw [show transportComplexZero zU zU = 𝟭 _ from rfl, Functor.id_comp]
  have hTV : TV = @goodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _ zV hKV' hCV' := by
    show transportComplexZero zV zV ⋙
        @goodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _ zV hKV' hCV' = _
    rw [show transportComplexZero zV zV = 𝟭 _ from rfl, Functor.id_comp]
  have h1U : T ⋙ G.mapArrow =
      @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ' hCJ' ⋙ G.mapArrow :=
    congrArg (fun F => F ⋙ G.mapArrow) hT
  have h1V : T ⋙ D.mapArrow =
      @goodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _ zJ hKJ' hCJ' ⋙ D.mapArrow :=
    congrArg (fun F => F ⋙ D.mapArrow) hT
  have h2U : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU' hCU' =
      RU ⋙ TU := by
    show G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU' hCU' =
      RU ⋙ (transportComplexZero zU zU ⋙
        @goodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _ zU hKU' hCU')
    rw [show transportComplexZero zU zU = 𝟭 _ from rfl, Functor.id_comp, hRU]
  have h2V : D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _ zV hKV' hCV' =
      RV ⋙ TV := by
    show D.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        @goodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _ zV hKV' hCV' =
      RV ⋙ (transportComplexZero zV zV ⋙
        @goodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _ zV hKV' hCV')
    rw [show transportComplexZero zV zV = 𝟭 _ from rfl, Functor.id_comp, hRV]
  have heU : eU = eqToIso h1U ≪≫
      @goodTruncationNatIso _ _ _ _ zJ zU hKJ' hCJ' hKU' hCU' G hG0 _ _ ≪≫ eqToIso h2U :=
    overPullbackGoodTruncationIso_normalized (hA := hA) (hU := hU) J U
  have heV : eV = eqToIso h1V ≪≫
      @goodTruncationNatIso _ _ _ _ zJ zV hKJ' hCJ' hKV' hCV' D hD0 _ _ ≪≫ eqToIso h2V :=
    overPullbackGoodTruncationIso_normalized (hA := hA) (hU := hV) J V
  exact @goodTruncationRestrictionTriangle_of_normalized _ _ _ _ _ _ zJ zU zV
    hKJ' hCJ' hKU' hCU' hKV' hCV' G S D hG0 hS0 hD0 _ _ _ _ _ _
    RU R RV T TU TV eU eV hD hRU hR hRV hT hTU hTV h1U h2U heU h1V h2V heV

end HodgeAtoms.Stack
