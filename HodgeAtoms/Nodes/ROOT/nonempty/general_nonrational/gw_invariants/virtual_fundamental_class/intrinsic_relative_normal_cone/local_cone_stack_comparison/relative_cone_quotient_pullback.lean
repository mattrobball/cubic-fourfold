module

public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.quotient_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- The additive comparison of linear-form sheaves carries a section to the same
linear form using the module pullback compositor and the pulled-back unit. -/
@[no_expose] def IsPulledBackLinearForms
    {U W : Scheme.{u}} (h : W ⟶ U) (M : U.Modules)
    {A : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u}}
    {A' : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{u}}
    (forms : A.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (𝟙_ (Scheme.Modules U)))
    (forms' : A'.obj ⋙ forget AddCommGrpCat ≅
      LinearForms ((Scheme.Modules.pullback h).obj M) (𝟙_ (Scheme.Modules W)))
    (c : (Over.map h).op ⋙ A.obj ≅ A'.obj) : Prop :=
  ∀ (T : Over W) (x : A.obj.obj (op ((Over.map h).obj T))),
    let comp := Scheme.Modules.pullbackComp T.hom h
    let pull := Scheme.Modules.pullback T.hom
    forms'.hom.app (op T) (c.hom.app (op T) x) =
      comp.hom.app M ≫ forms.hom.app (op ((Over.map h).obj T)) x ≫
        comp.inv.app (𝟙_ (Scheme.Modules U)) ≫ pull.map (Scheme.Modules.pullbackObjUnitIso h).hom

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

/-- For every object of the source quotient stack over a scheme over `W`, an
isomorphism on that scheme's fppf site between the restricted torsor sheaf of
its image and the torsor sheaf of its image under the comparison. -/
def ConeQuotientPullbackTransport
    {U W : Scheme.{u}} (h : W ⟶ U)
    {A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u}}
    {A' B' : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{u}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    {Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u+1, u+1}}
    {Q' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{u+1, u+1}}
    (i : Q ⟶ abelianQuotientStack (Scheme.fppfTopology.over U) A B d)
    (i' : Q' ⟶ abelianQuotientStack (Scheme.fppfTopology.over W) A' B' d')
    (e : (OverMap h).comp Q ⟶ Q') : Type (u + 1) :=
  let K := Over.map h
  ∀ (V : Over W) (x : Q.obj ⟨op (K.obj V)⟩),
    let src := (i.app ⟨op (K.obj V)⟩).toFunctor.obj x
    let tgt := (i'.app ⟨op V⟩).toFunctor.obj ((e.app ⟨op V⟩).toFunctor.obj x)
    (Over.post K).op ⋙ src.torsor.sheaf.obj ≅ tgt.torsor.sheaf.obj

set_option backward.isDefEq.respectTransparency false in
/-- The specified torsor transport agrees with quotient restriction followed by
the torsor map induced by the fibrewise comparison isomorphism, which commutes with base restriction. For a scheme
`V` over `W`, the source fibre is over the composite `V ⟶ W ⟶ U`. -/
@[no_expose] def IsConeQuotientPullbackWith
    {U W : Scheme.{u}} (h : W ⟶ U)
    {A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u}}
    {A' B' : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{u}}
    (d : A ⟶ B) (d' : A' ⟶ B')
    (c₀ : (Over.map h).op ⋙ A.obj ≅ A'.obj) (c₁ : (Over.map h).op ⋙ B.obj ≅ B'.obj)
    {Q : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{u+1, u+1}}
    {Q' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{u+1, u+1}}
    (i : Q ⟶ abelianQuotientStack (Scheme.fppfTopology.over U) A B d)
    (i' : Q' ⟶ abelianQuotientStack (Scheme.fppfTopology.over W) A' B' d')
    (equivalence : Bicategory.Equivalence ((OverMap h).comp Q) Q')
    (transport : ConeQuotientPullbackTransport h i i' equivalence.hom) : Prop :=
  let K := Over.map h
  let sourceIndex (V : Over W) : LocallyDiscrete (Over U)ᵒᵖ := ⟨op (K.obj V)⟩
  let P := abelianQuotientStack (Scheme.fppfTopology.over U) A B d
  let P' := abelianQuotientStack (Scheme.fppfTopology.over W) A' B' d'
  ∃ (small : ∀ V, LocallySmall.{u} (P.obj V)) (small' : ∀ V, LocallySmall.{u} (P'.obj V)),
    letI := small
    letI := small'
    ∃ compare : (OverMap h).comp (Pseudofunctor.shrinkHoms P) ⟶ Pseudofunctor.shrinkHoms P',
      ∃ r, VectorBundleQuotientRestrictionWith K d d' c₀ c₁ small small' compare r ∧
      let F (V : Over W) : P.obj (sourceIndex V) ⥤ P'.obj ⟨op V⟩ :=
        ShrinkHoms.functor (P.obj (sourceIndex V)) ⋙
          (compare.app ⟨op V⟩).toFunctor ⋙ ShrinkHoms.inverse (P'.obj ⟨op V⟩)
      ∃ factor : ∀ V : Over W,
        (i.app (sourceIndex V)).toFunctor ⋙ F V ≅
          (equivalence.hom.app ⟨op V⟩).toFunctor ⋙ (i'.app ⟨op V⟩).toFunctor,
      (∀ {V V' : Over W} (a : V' ⟶ V) (x : Q.obj (sourceIndex V)),
        let x' := (Q.map (K.map a).op.toLoc).toFunctor.obj x
        let y := (i.app (sourceIndex V)).toFunctor.obj x
        (F V').map ((i.naturality (K.map a).op.toLoc).hom.toNatTrans.app x) ≫
          (ShrinkHoms.inverse (P'.obj ⟨op V'⟩)).map
            ((compare.naturality a.op.toLoc).hom.toNatTrans.app
              ((ShrinkHoms.functor (P.obj (sourceIndex V))).obj y)) ≫ (P'.map a.op.toLoc).toFunctor.map ((factor V).hom.app x) =
        (factor V').hom.app x' ≫
          (i'.app ⟨op V'⟩).toFunctor.map ((equivalence.hom.naturality a.op.toLoc).hom.toNatTrans.app x) ≫
          (i'.naturality a.op.toLoc).hom.toNatTrans.app ((equivalence.hom.app ⟨op V⟩).toFunctor.obj x)) ∧
      ∀ (V : Over W) (x : Q.obj (sourceIndex V)) (Z : Over V),
        let y := (i.app (sourceIndex V)).toFunctor.obj x
        let z := (i'.app ⟨op V⟩).toFunctor.obj ((equivalence.hom.app ⟨op V⟩).toFunctor.obj x)
        let quotientArrow : (F V).obj y ⟶ z := (factor V).hom.app x
        let carrier := quotientArrow.toIso.hom.hom.hom
        ∀ u : y.torsor.sheaf.obj.obj (op ((Over.post K).obj Z)),
          (transport V x).hom.app (op Z) u = carrier.app (op Z) ((r V y).hom.app (op Z) u)

open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

/-- A presentation of the exact linear-functionals sheaf through the adjunction
between module pullback and pushforward. -/
@[no_expose] def IsChartLinearForms {U : Scheme.{u}} (M : QuasicoherentSheaf U)
    (forms : (linearFunctionalsPresheaf U).obj (op M) ⋙ forget AddCommGrpCat ≅
      Pseudofunctor.presheafHom
        (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M.obj
        (𝟙_ (Scheme.Modules U))) : Prop :=
  ∀ (T : Over U) (x : ((linearFunctionalsPresheaf U).obj (op M)).obj (op T)),
    forms.hom.app (op T) x =
      ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _).symm x ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv

/-- A predicate on supplied pullback data: it holds when there are chart linear-form
identifications and quotient comparison witnesses satisfying the stated compatibilities,
including compatibility with the supplied cone-point map and torsor transport. -/
@[no_expose] def RelativeConeChartQuotientPresentation.IsPullbackWith
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)
    {W : Scheme.{0}} (h : W ⟶ c.U)
    {A' B' : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0}}
    (d' : A' ⟶ B')
    (formsA' : A'.obj ⋙ forget AddCommGrpCat ≅
      LinearForms ((Scheme.Modules.pullback h).obj P.tangentDual.obj) (𝟙_ (Scheme.Modules W)))
    (formsB' : B'.obj ⋙ forget AddCommGrpCat ≅
      LinearForms ((Scheme.Modules.pullback h).obj ((@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj))
        (𝟙_ (Scheme.Modules W)))
    {cone' : Over W}
    (identifyCone : (Over.pullback h).obj (letI := c.isClosedImmersion; Over.mk c.i.normalConeToBase) ≅ cone')
    (conePoint' : ∀ T : Over W, (T ⟶ cone') → B'.obj.obj (op T))
    {Q' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (i' : Q' ⟶ abelianQuotientStack (Scheme.fppfTopology.over W) A' B' d')
    (equivalence : Bicategory.Equivalence ((OverMap h).comp P.quotient) Q')
    (transport : ConeQuotientPullbackTransport h P.inclusion i' equivalence.hom) : Prop :=
  let I : QuasicoherentSheaf c.U := ⟨_, P.conormalQuasicoherent⟩
  ∃ (formsA : P.tangent.obj ⋙ forget AddCommGrpCat ≅
        LinearForms P.tangentDual.obj (𝟙_ (Scheme.Modules c.U)))
    (formsB : P.degreeOne.obj ⋙ forget AddCommGrpCat ≅ LinearForms I.obj (𝟙_ (Scheme.Modules c.U)))
    (c₀ : (Over.map h).op ⋙ P.tangent.obj ≅ A'.obj)
    (c₁ : (Over.map h).op ⋙ P.degreeOne.obj ≅ B'.obj),
    IsChartLinearForms P.tangentDual formsA ∧ IsChartLinearForms I formsB ∧
    IsPulledBackLinearForms h P.tangentDual.obj formsA formsA' c₀ ∧
    IsPulledBackLinearForms h I.obj formsB formsB' c₁ ∧
    Functor.whiskerLeft (Over.map h).op P.translation.hom ≫ c₁.hom = c₀.hom ≫ d'.hom ∧
    (∀ (T : Over W) (z : T ⟶ (Over.pullback h).obj (letI := c.isClosedImmersion; Over.mk c.i.normalConeToBase)),
      c₁.hom.app (op T) (P.conePoint ((Over.map h).obj T)
        (((Over.mapPullbackAdj h).homEquiv T _).symm z)) = conePoint' T (z ≫ identifyCone.hom)) ∧
    IsConeQuotientPullbackWith h P.translation d' c₀ c₁ P.inclusion i' equivalence transport

/-- A presentation of the pullback of the actual chart quotient. The sheaf
isomorphisms transport the conormal differential and the degree-one cone map,
and the quotient equivalence transports the torsor through those isomorphisms. -/
@[no_expose] def RelativeConeChartQuotientPresentation.IsPullback
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)
    {W : Scheme.{0}} (h : W ⟶ c.U)
    {A' B' : Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0}}
    (d' : A' ⟶ B')
    (formsA' : A'.obj ⋙ forget AddCommGrpCat ≅
      LinearForms ((Scheme.Modules.pullback h).obj P.tangentDual.obj) (𝟙_ (Scheme.Modules W)))
    (formsB' : B'.obj ⋙ forget AddCommGrpCat ≅
      LinearForms ((Scheme.Modules.pullback h).obj ((@Scheme.Hom.conormal _ _ c.i (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj))
        (𝟙_ (Scheme.Modules W)))
    {cone' : Over W}
    (identifyCone : (Over.pullback h).obj (letI := c.isClosedImmersion; Over.mk c.i.normalConeToBase) ≅ cone')
    (conePoint' : ∀ T : Over W, (T ⟶ cone') → B'.obj.obj (op T))
    {Q' : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (i' : Q' ⟶ abelianQuotientStack (Scheme.fppfTopology.over W) A' B' d')
    (equivalence : Bicategory.Equivalence ((OverMap h).comp P.quotient) Q')
    : Prop :=
  ∃ transport, P.IsPullbackWith h d' formsA' formsB' identifyCone conePoint' i' equivalence transport

end HodgeAtoms.Stack
