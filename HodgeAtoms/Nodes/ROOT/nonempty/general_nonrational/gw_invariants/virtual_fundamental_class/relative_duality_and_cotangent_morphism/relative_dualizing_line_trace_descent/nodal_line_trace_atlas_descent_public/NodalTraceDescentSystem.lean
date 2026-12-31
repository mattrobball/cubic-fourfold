module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g








-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)





























/-- Making the family a scheme étale locally on the base is stable under base change. -/
structure NodalTraceDescentSystem (tr : SchemeNodalTraceFamily.{u}) where
  descent : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S), hasAffineNodalSchemeCharts f →
    NodalTraceDescent f hX hS tr
  closed : ∀ {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (a : StackInGroupoids.Hom T S) (_hX : IsDeligneMumford X) (_hS : IsDeligneMumford S)
    (_hT : IsDeligneMumford T), hasAffineNodalSchemeCharts f →
    IsDeligneMumford (twoFibreProductStack f a) ∧
      hasAffineNodalSchemeCharts (X := twoFibreProductStack f a) (S := T)
        (TauCeti.Stack.twoFiberProduct.snd.{u+1, u} f a)
  lineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}, Square[Y.toSchPseudofunctor; k, p; f, a] →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      (P(E[k,hX,hY])).obj (descent f hX hS hf).data.line ≅ (descent p hY hT hp).data.line
  traceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    IsIso traceMap ∧ traceMap ≫ D'.trace =
      (L(E[a,hS,hT])).map D.trace ≫ etaleStructureSheafPullback a hS hT

  normalizedLineBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]),
    (descent f hX hS hf).lineBaseChangeOnChart (descent p hY hT hp) sq
      (lineBaseChange sq hX hS hY hT hf hp) V outer
  /-- For representable étale-locally flat base change, the comparison from the degree-zero
  cohomology of the derived pullback to the ordinary pullback of degree-zero cohomology is
  an isomorphism. It precomposes the pulled-back sheaf trace and the unit comparison. -/
  sheafTraceBaseChange : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, p; f, a])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
    IsRepresentableWith (HoldsViaSome @Flat) a →
    let D := (descent f hX hS hf).data
    let D' := (descent p hY hT hp).data
    let traceMap := nodalCartesianTraceBaseChange sq D.line D'.line
      (lineBaseChange sq hX hS hY hT hf hp).hom
    let sheafComparison := D.sheafPullbackComparison a hT
    let aE := E[a,hS,hT]
    let F := modulePullback (Oet[S]) (Oet[T]) aE
    letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) aE
    IsIso sheafComparison ∧
      sheafComparison ≫ F.map D.sheafTrace ≫ Functor.OplaxMonoidal.η F =
        (H₀[T]).map traceMap ≫ D'.sheafTrace
  lineIdentity : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f),
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∀ (sq : Square[X.toSchPseudofunctor; idX, f; f, idS]),
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm →
      let D := (descent f hX hS hf).data
      (lineBaseChange sq hX hS hX hS hf hf).hom = (etaleModuleIdIso X hX).hom.app D.line
  traceIdentity : ∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f),
    let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
    let idS := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
    ∀ (sq : Square[X.toSchPseudofunctor; idX, f; f, idS]),
      cartesianSquareCell sq = Pseudofunctor.StrongTrans.leftUnitor f ≪≫
        (Pseudofunctor.StrongTrans.rightUnitor f).symm →
      let D := (descent f hX hS hf).data
      nodalCartesianTraceBaseChange sq D.line D.line
        (lineBaseChange sq hX hS hX hS hf hf).hom =
        (dmDerivedPullbackIdentityIso S hS).hom.app (nodalLineImage f hX hS D.line)
  pasting : ∀ {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g]),
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom
    cartesianSquareCell sq = (@asIso _ _ _ _ pasted
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
      (hq : hasAffineNodalSchemeCharts q),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let D'' := (descent q hZ hV hq).data
      let b₁ := lineBaseChange sq₁ hX hS hY hT hf hp
      let b₂ := lineBaseChange sq₂ hY hT hZ hV hp hq
      let b := lineBaseChange sq hX hS hZ hV hf hq
      (etaleModuleCompIso k l hX hY hZ).hom.app D.line ≫
        (P(E[l,hY,hZ])).map b₁.hom ≫ b₂.hom = b.hom ∧
      (dmDerivedPullbackCompIso g h hS hT hV).hom.app (nodalLineImage f hX hS D.line) ≫
          (L(E[h,hT,hV])).map
            (nodalCartesianTraceBaseChange sq₁ D.line D'.line b₁.hom) ≫
          nodalCartesianTraceBaseChange sq₂ D'.line D''.line b₂.hom =
        nodalCartesianTraceBaseChange sq D.line D''.line b.hom
  twoCell : ∀ {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g g' : StackInGroupoids.Hom T S} {k k' : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, p; f, g]) (sq' : Square[Y.toSchPseudofunctor; k', p; f, g'])
    (α : Cell(T,S;g,g')) (κ : Cell(Y,X;k,k')),
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ f ≪≫ cartesianSquareCell sq' =
      (cartesianSquareCell sq) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p α →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let b := lineBaseChange sq hX hS hY hT hf hp
      let b' := lineBaseChange sq' hX hS hY hT hf hp
      (etaleModuleTwoIso κ hX hY).hom.app D.line ≫ b'.hom = b.hom ∧
      (dmEtaleDerivedTwoMorphism hS hT α).hom.app (nodalLineImage f hX hS D.line) ≫
          nodalCartesianTraceBaseChange sq' D.line D'.line b'.hom =
            nodalCartesianTraceBaseChange sq D.line D'.line b.hom
  /-- The ordinary module transitions for the sheaf trace compose on flat refinements,
  with the same pullback compositor on the structure sheaf. -/
  sheafTracePasting : ∀ {X S Y T Z V : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T} {h : StackInGroupoids.Hom V T}
    {l : StackInGroupoids.Hom Z Y} {q : StackInGroupoids.Hom Z V}
    (sq₁ : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; l, q; p, h])
    (sq : Square[Z.toSchPseudofunctor; l.vcomp k, q; f, h.vcomp g]),
    let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom
    cartesianSquareCell sq = (@asIso _ _ _ _ pasted
      (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) →
    ∀ (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
      (hZ : IsDeligneMumford Z) (hV : IsDeligneMumford V)
      (hf : hasAffineNodalSchemeCharts f) (hp : hasAffineNodalSchemeCharts p)
      (hq : hasAffineNodalSchemeCharts q)
      (hg : IsRepresentableWith (HoldsViaSome @Flat) g)
      (hh : IsRepresentableWith (HoldsViaSome @Flat) h)
      (hhg : IsRepresentableWith (HoldsViaSome @Flat) (h.vcomp g)),
      let D := (descent f hX hS hf).data
      let D' := (descent p hY hT hp).data
      let D'' := (descent q hZ hV hq).data
      let c₁ := D.sheafPullbackComparison g hT
      let c₂ := D'.sheafPullbackComparison h hV
      let c := D.sheafPullbackComparison (h.vcomp g) hV
      letI : IsIso c₁ := (sheafTraceBaseChange sq₁ hX hS hY hT hf hp hg).1
      letI : IsIso c₂ := (sheafTraceBaseChange sq₂ hY hT hZ hV hp hq hh).1
      letI : IsIso c := (sheafTraceBaseChange sq hX hS hZ hV hf hq hhg).1
      let F₁ := modulePullback (Oet[S]) (Oet[T]) E[g,hS,hT]
      let F₂ := modulePullback (Oet[T]) (Oet[V]) E[h,hT,hV]
      let F := modulePullback (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]
      let M := (H₀[S]).obj (nodalLineImage f hX hS D.line)
      let N := (H₀[T]).obj (nodalLineImage p hY hT D'.line)
      let Q := (H₀[V]).obj (nodalLineImage q hZ hV D''.line)
      let τ₁ : F₁.obj M ⟶ N := inv c₁ ≫ (H₀[T]).map (nodalCartesianTraceBaseChange sq₁ D.line D'.line
        (lineBaseChange sq₁ hX hS hY hT hf hp).hom)
      let τ₂ : F₂.obj N ⟶ Q := inv c₂ ≫ (H₀[V]).map (nodalCartesianTraceBaseChange sq₂ D'.line D''.line
        (lineBaseChange sq₂ hY hT hZ hV hp hq).hom)
      let τ : F.obj M ⟶ Q := inv c ≫ (H₀[V]).map (nodalCartesianTraceBaseChange sq D.line D''.line
        (lineBaseChange sq hX hS hZ hV hf hq).hom)
      letI := modulePullbackMonoidal (Oet[S]) (Oet[T]) E[g,hS,hT]
      letI := modulePullbackMonoidal (Oet[T]) (Oet[V]) E[h,hT,hV]
      letI := modulePullbackMonoidal (Oet[S]) (Oet[V]) E[h.vcomp g,hS,hV]
      let comp : F ⟶ F₁ ⋙ F₂ := (etaleModuleCompIso g h hS hT hV).hom
      comp.app M ≫ F₂.map τ₁ ≫ τ₂ = τ ∧
      comp.app (SheafOfModules.unit (ringCatSheaf (Oet[S]))) ≫
        F₂.map (Functor.OplaxMonoidal.η F₁) ≫ Functor.OplaxMonoidal.η F₂ =
          Functor.OplaxMonoidal.η F





end HodgeAtoms
