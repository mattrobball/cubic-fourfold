module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.trace_face
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.mark_transport.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])


open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (Mod[X])


local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison

/-- A coefficient comparison compatible with the action marks the corresponding
resolved direct image, using the trace normalization on the common curve. -/
theorem resolvedCotangentMarking
    {Y V : StackInGroupoids.{0}} {C : StackOver S}
    {f : StackInGroupoids.Hom Y Z} {g : StackInGroupoids.Hom C.X X.X}
    {u : StackInGroupoids.Hom V P}
    {k : StackInGroupoids.Hom V Y} {l : StackInGroupoids.Hom V C.X}
    {actC : DmStackGroupAction (G := G) C.X C.toBase}
    (m : EquivariantDmStackMorphism C.X X.X C.toBase X.toBase g actC action)
    (hY : IsDeligneMumford Y) (hC : IsDeligneMumford C.X)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford (groupSchemeActionProduct G C).X)
    (hT : IsDeligneMumford (tripDom (G := G) C.toBase))
    (sqY : Square[V.toSchPseudofunctor; k, u; f, q])
    (sqC : Square[V.toSchPseudofunctor; l, u; g, p])
    (sq : DmActionCartesianSquares (C := C) (M := X) m)
    {tr tr' : SchemeNodalTraceFamily.{0}}
    (σ : NodalTraceDescentSystem tr) (τ : NodalTraceDescentSystem tr')
    (hf : hasAffineNodalSchemeCharts f) (hg : hasAffineNodalSchemeCharts g)
    (hu : hasAffineNodalSchemeCharts u) :
  let H := (Shift[Y]).obj (σ.descent f hY hZ hf).data.line
  let L := (Shift[C.X]).obj (τ.descent g hC hX hg).data.line
  let I := (σ.descent u hV hP hu).data
  let J := (τ.descent u hV hP hu).data
  let z := shiftedLinePullback E[k,hY,hV] _ _ (σ.lineBaseChange sqY hY hZ hV hP hf hu).hom
  let y := shiftedLinePullback E[l,hC,hV] _ _ (τ.lineBaseChange sqC hC hX hV hP hg hu).hom
  ∀ {E : Der[Y]} {A : Der[C.X]} {B : Der[X.X]}
    (dA : EquivariantActionGroupoidDescent S G hC actC A hW
      (smallEtaleHasDerivedCategory _) hT (smallEtaleHasDerivedCategory _))
    (e : B ≅ (F[g,hX,hC]).obj (A ⊗ L))
    (dB : EquivariantActionGroupoidDescent S G hX action B hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)),
    IsResolvedCotangentImage (U := C.X) (M := X.X) (π := g) (actU := actC) (actM := action)
      m hC hX hW hGX sq hT hTriple τ hg A dA e dB →
  ∀ (α : (K[k,hY,hV]).obj E ≅ (K[l,hC,hV]).obj A)
    (β : (Shift[V]).obj I.line ≅ (Shift[V]).obj J.line)
    (w : (K[k,hY,hV]).obj (E ⊗ H) ≅ (K[l,hC,hV]).obj (A ⊗ L))
    (j : (K[q,hZ,hP]).obj ((F[f,hZ,hY]).obj (E ⊗ H)) ≅
      (K[p,hX,hP]).obj ((F[g,hX,hC]).obj (A ⊗ L))),
    (F[u,hP,hV]).map β.hom ≫ (J.trace ≫ (etaleDerivedTensorUnitIso P).inv) =
      I.trace ≫ (etaleDerivedTensorUnitIso P).inv →
    w.hom ≫ Functor.OplaxMonoidal.δ (K[l,hC,hV]) A L ≫ ((K[l,hC,hV]).obj A ◁ y) =
      (Functor.OplaxMonoidal.δ (K[k,hY,hV]) E H ≫ ((K[k,hY,hV]).obj E ◁ z)) ≫ (α.hom ⊗ₘ β.hom) →
    j.hom ≫ nodalCartesianDerivedComparison sqC hC hX hV hP (A ⊗ L) =
      nodalCartesianDerivedComparison sqY hY hZ hV hP (E ⊗ H) ≫ (F[u,hP,hV]).map w.hom →
  let W := (groupSchemeActionProduct G C).X
  let pr : StackInGroupoids.Hom W C.X := groupSchemeActionProjectionPseudofunctor G C
  let sm : StackInGroupoids.Hom W C.X := actC.smul
  let sqPr := sq.projection
  let sqSm := sq.action
  let v : StackInGroupoids.Hom W (groupSchemeActionProduct G X).X := m.onProduct
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let d := O.transition

  ∀ {D : StackInGroupoids.{0}} {r : StackInGroupoids.Hom D R}
    {i i' : StackInGroupoids.Hom D V} {t : StackInGroupoids.Hom D W}
    (hD : IsDeligneMumford D)
    (sa : Square[D.toSchPseudofunctor; i, r; u, a])
    (sb : Square[D.toSchPseudofunctor; i', r; u, b])
    (st : Square[D.toSchPseudofunctor; t, r; v, d])
    (U : Square[D.toSchPseudofunctor; i'.vcomp k, r; f, b.vcomp q])
    (M : Square[D.toSchPseudofunctor; t.vcomp pr, r; g, d.vcomp s])
    (N : Square[D.toSchPseudofunctor; t.vcomp sm, r; g, d.vcomp action.smul])
    (c : Cell[D,Y;i.vcomp k,i'.vcomp k])
    (b₀ : Cell[D,C.X;i.vcomp l,t.vcomp pr]) (b₁ : Cell[D,C.X;i'.vcomp l,t.vcomp sm]),
    IsNodalPasting sqY sa U c (twoFibreProductComm q q) →
    IsNodalPasting sqY sb U (Iso.refl _) (Iso.refl _) →
    IsNodalPasting sqC sa M b₀ O.before →
    IsNodalPasting sqC sb N b₁ O.afterAction →
    IsNodalPasting sqPr st M (Iso.refl _) (Iso.refl _) →
    IsNodalPasting sqSm st N (Iso.refl _) (Iso.refl _) →
    ∀ [_hm : Mono (nodalCartesianDerivedComparison N hC hX hD hR (A ⊗ L))],
    ∀ (hr : hasAffineNodalSchemeCharts r),
    let I' := (σ.descent r hD hR hr).data
    let J' := (τ.descent r hD hR hr).data
    (∃! γ : (Shift[D]).obj I'.line ≅ (Shift[D]).obj J'.line,
      (F[r,hR,hD]).map γ.hom ≫ (J'.trace ≫ (etaleDerivedTensorUnitIso R).inv) =
        I'.trace ≫ (etaleDerivedTensorUnitIso R).inv) →
    let l₀ := dmEtaleDerivedTriangleComparison k i (i'.vcomp k) c hV hY hD
    let l₁ := dmEtaleDerivedTriangleComparison k i' (i'.vcomp k) (Iso.refl _) hV hY hD
    let r₀ := dmEtaleDerivedTriangleComparison l i (t.vcomp pr) b₀ hV hC hD
    let r₁ := dmEtaleDerivedTriangleComparison l i' (t.vcomp sm) b₁ hV hC hD
    let s₀ := dmEtaleDerivedTriangleComparison (X := W) (T := D) (S := C.X) pr t (t.vcomp pr) (Iso.refl _) hW hC hD
    let s₁ := dmEtaleDerivedTriangleComparison (X := W) (T := D) (S := C.X) sm t (t.vcomp sm) (Iso.refl _) hW hC hD
    (l₀.inv.app E ≫ (K[i,hV,hD]).map α.hom ≫ r₀.hom.app A) ≫
      (s₀.inv.app A ≫ (K[t,hW,hD]).map dA.descentIso.hom ≫ s₁.hom.app A) =
        l₁.inv.app E ≫ (K[i',hV,hD]).map α.hom ≫ r₁.hom.app A →
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple
      (j ≪≫ (K[p,hX,hP]).mapIso e.symm) dB := by
  intro H L I J z y E A B dA e dB he α β w j hβ hw hj W pr sm sqPr sqSm v
    R hR a b product s d D r i i' t hD sa sb st U M N c b₀ b₁
    ha hb h₀ h₁ hp hs hm hr I' J' hγ l₀ l₁ r₀ r₁ s₀ s₁ eq
  obtain ⟨γ, -, huniq⟩ := hγ
  have hβa := normalizedTraceIso_pullback sa hV hP hD hR hu hr σ τ β γ hβ huniq
  have hβb := normalizedTraceIso_pullback sb hV hP hD hR hu hr σ τ β γ hβ huniq
  obtain ⟨dE,hdE,hv,η,ω,hη,hω,hδ⟩ := he
  refine dmTorsorObjectMarking_postcomp q p hP hZ O j (dU := dE) ?_ e.symm hdE
  refine nodalDirectImageOverlap q p action O hX hP hZ hGX hTriple hY hC hV hW
    sqY sqC sqPr sqSm (E ⊗ H) (A ⊗ L) w.hom ω.hom j dE hj hδ
    (D := D) hD sa sb st U M N c b₀ b₁ ha hb h₀ h₁ hp hs ?_
  exact nodalTraceTensorOverlap (P := V) (Z := Y) (X := C.X) (R := D) (W := W)
    k l i i' t pr sm c b₀ b₁ hV hY hC hD hW
    (P₀ := P) (Z₀ := Z) (X₀ := X.X) (R₀ := R) (W₀ := product)
    hP hZ hX hR hGX sqY sqC sqPr sqSm sa sb st U M N ha hb h₀ h₁ hp hs
    σ τ hf hg hu hv hr α w dA.descentIso η ω β γ hβa hβb hη hw hω eq

end HodgeAtoms
