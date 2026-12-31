module
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_postcomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_pullback_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_equivariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.linearized_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false


open scoped MonObj
open TauCeti.SheafOfModules
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "pr[" T "," M "]" => groupSchemeActionProjectionPseudofunctor T M

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- Postcomposition with a fixed target identifies the central relative resolution
with the summand selected by the same group point as the absolute projection. -/
theorem bigJFixed_marked_relative (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (G : Grp (Over S)) (ρ : G ⟶ T₀) (t : 𝟙_ (Over S) ⟶ G.X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv (t ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1)

    [AlgebraicGeometry.Flat G.X.hom]
    (dim₁ dim₂ : ℤ) (M W : StackOver S)
    {B C B₂ C₂ Z : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : Cell(M.X,B;g,p)} {a : DmStackGroupAction (G := G.X) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[G.X,M]).vcomp p}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p q ψ a hi) :
    let X := twoFibreProductStack g q
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let r : StackInGroupoids.Hom X C := TauCeti.Stack.twoFiberProduct.snd g q
    let U : StackOver S := ⟨X, π.vcomp M.toBase⟩
    letI : ModObj G.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let act := (schemeTargetAction G Y.over).choose
    ∀ (p₂ : StackInGroupoids.Hom W.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom Z W.X) (ρ₂ : StackInGroupoids.Hom Z C₂)
    (e₂ : Cell(Z, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom X (schemeStack Y.scheme) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
      StackInGroupoids.Hom Z (schemeStack F.scheme) → Prop}
    (D₁ : StableMapRelativePOTData (U := X) Y.structureMap dim₁ M g q π r (twoFibreProductComm g q) isTarget₁)
    (D₂ : StableMapRelativePOTData (U := Z) F.structureMap dim₂ W p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom W.X M.X)
    (θ : StackInGroupoids.Hom Z X)
    (baseMap : StackInGroupoids.Hom B₂ B)
    (iC : StackInGroupoids.Hom C₂ C)
    (sq : TwoCartesianSquareAt (Y := St Z) π τ θ π₂)
    (c : Cell(W.X, B; τ ≫ g, p₂ ≫ baseMap)) (eC : Cell(C₂, B; iC ≫ q, q₂ ≫ baseMap))
    (eρ : Cell(Z, C; θ ≫ r, ρ₂ ≫ iC))
    (_hpt : ∀ T x,
      (g.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (baseMap.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (_hZcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology Z))
    (_hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology W.X))
    (_hZdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal Z)
    (_hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal W.X)
    (_hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) W.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (_hfibres₂ : HasPrestableGeometricFibres π₂)

    (hGM : IsDeligneMumford (groupSchemeActionProduct G.X M).X)
    (hW : IsDeligneMumford (tripDom (G := G.X) M.toBase))
    (mF : EquivariantDmStackMorphism X (schemeStack Y.scheme) U.toBase
      (schemeStackMap Y.structureMap) D₁.F K.action act)
    (dE : EquivariantActionGroupoidDescent S G.X D₁.hM a (DerivedCategory.Q.obj D₁.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (_src : IsMarkedPostcompositionSource G hGM hW D₁ K.projection mF dE)
    {N : D[M.X]} (dN : EquivariantActionGroupoidDescent S G.X D₁.hM a N
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (y : N ⟶ DerivedCategory.Q.obj D₁.pot.resolution)
    (_hy : IsEquivariantDerivedHom D₁.hM a dN dE y)
    (j : StackInGroupoids.Hom W.X (groupSchemeActionProduct G.X M).X)
    (ep : Cell(W.X,M.X;j.vcomp pr[G.X,M],τ)) (ea : Cell(W.X,M.X;j.vcomp a.smul,τ))
    (_hj : j.vcomp (actFst (G := G.X) M.toBase) = (τ.vcomp M.toBase).vcomp (schemeStackMap t.left)),
    let path : Cell((groupSchemeActionProduct G.X M).X,B;(pr[G.X,M]).vcomp g,a.smul.vcomp g) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pr[G.X,M]) ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
    (Pseudofunctor.StrongTrans.associator j (pr[G.X,M]) g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g).hom =
        j ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator j a.smul g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ea g).hom →
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let iT := schemeStackMap i.left
    ∀ (_cT : Cell(schemeStack F.scheme,schemeStack S;iT.vcomp (schemeStackMap Y.structureMap),(schemeStackMap F.structureMap).vcomp b))
      (_hh : Cell(C₂,schemeStack S;iC.vcomp D₁.h,D₂.h.vcomp b))
      (_cell : Cell(Z,schemeStack Y.scheme;θ.vcomp D₁.F,D₂.F.vcomp iT)),
    let H := dmStackDerivedPullback τ D₁.hM D₂.hM
    let l := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X M).X)
      («S» := M.X) (T := W.X) (pr[G.X,M]) j τ ep hGM D₁.hM D₂.hM
    let l' := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X M).X)
      («S» := M.X) (T := W.X) a.smul j τ ea hGM D₁.hM D₂.hM
    let op := (l.inv.app N ≫ (dmStackDerivedPullback j hGM D₂.hM).map dN.descentIso.hom ≫ l'.hom.app N) - 𝟙 (H.obj N)
    let V₁ := H.obj (DerivedCategory.Q.obj D₁.pot.resolution)
    ∃ (Q : Retract (DerivedCategory.Q.obj D₂.pot.resolution) V₁) (d' : V₁ ⟶ V₁),
      H.map D₁.pot.morphism ≫
        (RelativeDmCotangentDescent D₁.hM D₂.hM D₁.hB D₂.hB g p₂ τ baseMap c D₁.pot.presentation D₂.pot.presentation).val =
        Q.r ≫ D₂.pot.morphism ∧
      Q.i ≫ d' = 0 ∧ d' ≫ Q.r = 0 ∧ IsIso (d' + Q.r ≫ Q.i) ∧ op ≫ H.map y = H.map y ≫ d' := by
  intro X π r U act p₂ q₂ π₂ ρ₂ e₂ isTarget₁ isTarget₂ D₁ D₂ τ θ baseMap iC sq c eC eρ hpt
    hUc hMc hUd hMd hsch hfib hGM hW mF dE src N dN y hy j ep ea hj path hc b iT cT hh cell H l l' op V₁
  obtain ⟨A,hGU,hGY,hGS,hZ,sY,hsY,pY,A',dA,squares,d,φ,eE,hA,heE,hφ,hmE⟩ := src
  obtain ⟨f,dP,hf,hp,hi'⟩ := hA
  obtain ⟨u,v,bt,e₀,f₀,hu,he,hrel⟩ := bigJFixed_marked_postcomposition Y.over F.over dim₁ dim₂ M W W.toBase
    g q π r (twoFibreProductComm g q) p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ baseMap iC sq c eC eρ hpt hUc hMc hUd hMd
    hsch hfib iT b cT hh cell A d φ eE heE hφ f hf
  obtain ⟨k,sq₂,e,t',_,_,_,tr⟩ := bigJFixed_marked_trace (M := M) (B := B) (C := C) (g := g)
    (p := p) (q := q) (ψ := ψ) (a := a) (hi := hi) K squares D₁.hU D₁.hM hGU hGM hZ hW
    D₁.system D₁.hc A dA eE dE hmE (Z := Z) (W := W.X) D₂.hU D₂.hM j π₂ D₂.hc θ τ sq ep ea hc
  let hY := schemeStack_isDeligneMumford Y.scheme
  let hF := schemeStack_isDeligneMumford F.scheme
  let hS := schemeStack_isDeligneMumford S
  let AX := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap)
    hY hS.isAlgebraicStack D₁.aS
  let AF := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap F.structureMap)
    hF hS.isAlgebraicStack D₂.aS
  let φX := (differentials_iso_dmEtaleCotangentComplex Y.structureMap).some ≪≫
    (cotangentObject_iso_of_smooth Y.structureMap AX).some.symm
  let φF := (differentials_iso_dmEtaleCotangentComplex F.structureMap).some ≪≫
    (cotangentObject_iso_of_smooth F.structureMap AF).some.symm
  let : ModObj G.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  obtain ⟨w,ew,hw,β,ew',hs⟩ := bigJFixed_linearized_separation Y F i hWt V hV G ρ t ht AX AF
    (etaleNodalTargetDifferentials_isFiniteLocallyFree Y.structureMap hY hS)
    (etaleNodalTargetDifferentials_isFiniteLocallyFree F.structureMap hF hS)
    cT φX φF act (schemeTargetAction G Y.over).choose_spec pY hGY hGS A' inferInstance
  let lin := dmCotangentTorusLinearization
    (X := (⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩ : StackOver S))
    (Y := (⟨schemeStack S,b⟩ : StackOver S)) pY hY hS.isAlgebraicStack hGY hGS AX A' inferInstance
  let δ := (RelativeDmCotangentDescent hY hF hS.isAlgebraicStack hS.isAlgebraicStack
    (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) iT b cT AX AF).val
  obtain ⟨s,hs₀,hs₁,hs₂,hs₃⟩ := bigJFixed_target_pullback_separation U M Y.over π D₁.F
    K.projection mF t k j θ π₂ τ D₂.F iT w (cartesianSquareCell sq₂) (cartesianSquareCell sq)
    e cell hj hw ew (t' ≪≫ e) hY hF D₂.hU D₁.hU hGU hGY β ew'
    (AX.cotangentObject hY hS.isAlgebraicStack) lin δ hs f dP dA hp hi' u v hu
  let L := dmStackDerivedPullback D₂.F hF D₂.hU
  let ℓ := shiftedLinePullback (inducedEtaleRingedToposMorphism θ D₁.hU D₂.hU)
    (D₁.system.descent π D₁.hU D₁.hM D₁.hc).data.line
    (D₁.system.descent π₂ D₂.hU D₂.hM D₂.hc).data.line
    (D₁.system.lineBaseChange sq D₁.hU D₁.hM D₂.hU D₂.hM D₁.hc D₂.hc).hom
  obtain ⟨Q,d₀,_,heq,hcomm⟩ := bigJFixed_central_equivariant (X := X) (M := M.X)
    (Y := (groupSchemeActionProduct G.X U).X) (Z := Z) (W := W.X)
    (f := π) (k := pr[G.X,U]) (k₂ := K.action.smul) (i := k) (j := j)
    (r := π₂) (kOuter := θ) (gOuter := τ) a sq e ep (t' ≪≫ e) ea D₁.hU D₁.hM hGU hGM
    D₂.hU D₂.hM (A := A) eE dA.descentIso.hom dN dE y hy tr
    (u.hom ≫ L.map δ ≫ v.inv) s hs₀ hs₁ hs₂ hs₃ e₀ f₀ ℓ bt.hom he _ D₂.pot.morphism hrel
  exact ⟨Q,d₀,heq,hcomm⟩
end HodgeAtoms.Stack
