module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.trace_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_roof
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.trace_mate
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.mark_transport.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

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

/-- The two normalized traces identify the obstruction arrows over a common
curve and its overlap when the coefficient comparison respects the action. -/
theorem mixedMarkedTraceRoof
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
    {B₁ C₁ : StackInGroupoids.{0}} (p₁ : StackInGroupoids.Hom Z B₁)
    (q₁ : StackInGroupoids.Hom C₁ B₁) (pρ₁ : StackInGroupoids.Hom Y C₁)
    (eρ₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := B₁.toSchPseudofunctor)) (f.vcomp p₁) (pρ₁.vcomp q₁))
    (hB₁ : IsAlgebraicStack B₁) (hC₁ : IsAlgebraicStack C₁)
    (P₁ : RelativeDmCotangentPresentation p₁) (Pρ₁ : RelativeDmCotangentPresentation pρ₁)
    {tr₁ : SchemeNodalTraceFamily.{0}} (system₁ : NodalTraceDescentSystem tr₁)
    (hc₁ : hasAffineNodalSchemeCharts f)
    (E : Der[Y]) (d₁ : E ⟶ Pρ₁.cotangentObject hY hC₁)
    (c₁ : (dmStackDerivedPullback f hZ hY).obj (P₁.cotangentObject hZ hB₁) ⟶
      Pρ₁.cotangentObject hY hC₁)
    (φ₁ : (unboundedTotalDirectImage E[f,hZ,hY]).obj
      (E ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules Y) (-1)).obj
        (system₁.descent f hY hZ hc₁).data.line) ⟶ P₁.cotangentObject hZ hB₁)
    (hφ₁ : UniversalCotangentMorphismBaseChange f hY hZ p₁ q₁ pρ₁ eρ₁ hB₁ hC₁ P₁ Pρ₁ system₁ hc₁ E d₁ c₁ φ₁)
    {B₂ C₂ : StackInGroupoids.{0}} (p₂ : StackInGroupoids.Hom X.X B₂)
    (q₂ : StackInGroupoids.Hom C₂ B₂) (pρ₂ : StackInGroupoids.Hom C.X C₂)
    (eρ₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C.X.toSchPseudofunctor) (G := B₂.toSchPseudofunctor)) (g.vcomp p₂) (pρ₂.vcomp q₂))
    (hB₂ : IsAlgebraicStack B₂) (hC₂ : IsAlgebraicStack C₂)
    (P₂ : RelativeDmCotangentPresentation p₂) (Pρ₂ : RelativeDmCotangentPresentation pρ₂)
    {tr₂ : SchemeNodalTraceFamily.{0}} (system₂ : NodalTraceDescentSystem tr₂)
    (hc₂ : hasAffineNodalSchemeCharts g)
    (A : Der[C.X]) (d₂ : A ⟶ Pρ₂.cotangentObject hC hC₂)
    (c₂ : (dmStackDerivedPullback g hX hC).obj (P₂.cotangentObject hX hB₂) ⟶
      Pρ₂.cotangentObject hC hC₂)
    (φ₂ : (unboundedTotalDirectImage E[g,hX,hC]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules C.X) (-1)).obj
        (system₂.descent g hC hX hc₂).data.line) ⟶ P₂.cotangentObject hX hB₂)
    (hφ₂ : UniversalCotangentMorphismBaseChange g hC hX p₂ q₂ pρ₂ eρ₂ hB₂ hC₂ P₂ Pρ₂ system₂ hc₂ A d₂ c₂ φ₂)

    (hs : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X.X),
      ∃ (R : SpaceRep g t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hn₁ : IsNormalizedSchemeTraceFamily tr₁) (hn₂ : IsNormalizedSchemeTraceFamily tr₂)
    (pB : StackInGroupoids.Hom P (schemeStack (Spec (.of ℂ))))
    (hpB : IsSeparatedDMFiniteType ⟨P,pB⟩) :
    let L := dmStackDerivedPullback u hP hV
    let F₁ := dmStackDerivedPullback q hZ hP
    let J₁ := dmStackDerivedPullback k hY hV
    letI : J₁.Braided := pullback_symmetric_monoidal _ _ E[k,hY,hV]
    let K₁ := P₁.cotangentObject hZ hB₁
    let H₁ := (DerivedCategory.singleFunctor (DifferentialStackModules Y) (-1)).obj
      (system₁.descent f hY hZ hc₁).data.line
    let face₁ : L.obj (F₁.obj K₁) ⟶ J₁.obj (Pρ₁.cotangentObject hY hC₁) :=
      ((dmDerivedPullbackCompIso q u hZ hP hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hZ hV (cartesianSquareCell sqY)).symm ≪≫
      dmDerivedPullbackCompIso f k hZ hY hV).hom.app K₁ ≫ J₁.map c₁
    let F₂ := dmStackDerivedPullback p hX hP
    let J₂ := dmStackDerivedPullback l hC hV
    letI : J₂.Braided := pullback_symmetric_monoidal _ _ E[l,hC,hV]
    let K₂ := P₂.cotangentObject hX hB₂
    let H₂ := (DerivedCategory.singleFunctor (DifferentialStackModules C.X) (-1)).obj
      (system₂.descent g hC hX hc₂).data.line
    let face₂ : L.obj (F₂.obj K₂) ⟶ J₂.obj (Pρ₂.cotangentObject hC hC₂) :=
      ((dmDerivedPullbackCompIso p u hX hP hV).symm ≪≫
      (dmEtaleDerivedTwoMorphism hX hV (cartesianSquareCell sqC)).symm ≪≫
      dmDerivedPullbackCompIso g l hX hC hV).hom.app K₂ ≫ J₂.map c₂
    ∀ (α : J₁.obj E ≅ J₂.obj A)
      {K : Der[P]} {W₀ : Der[V]} {B : Der[X.X]}
      (m₁ : F₁.obj K₁ ⟶ K) (m₂ : F₂.obj K₂ ⟶ K) [IsIso m₁] [IsIso m₂]
      (l₁ : J₁.obj (Pρ₁.cotangentObject hY hC₁) ⟶ W₀)
      (l₂ : J₂.obj (Pρ₂.cotangentObject hC hC₂) ⟶ W₀) [IsIso l₁] [IsIso l₂]
      (c : L.obj K ⟶ W₀)
      (e : B ≅ (unboundedTotalDirectImage E[g,hX,hC]).obj (A ⊗ H₂))
      (φ : B ⟶ K₂) (_he : e.hom ≫ φ₂ = φ),
    ∀ (dA : EquivariantActionGroupoidDescent S G hC actC A hW
      (smallEtaleHasDerivedCategory _) hT (smallEtaleHasDerivedCategory _))
    (dB : EquivariantActionGroupoidDescent S G hX action B hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)),
    IsResolvedCotangentImage (U := C.X) (M := X.X) (π := g) (actU := actC) (actM := action)
      m hC hX hW hGX sq hT hTriple system₂ hc₂ A dA e dB →
      L.map m₁ ≫ c = face₁ ≫ l₁ →
      L.map m₂ ≫ c = face₂ ≫ l₂ →
      α.hom ≫ J₂.map d₂ = J₁.map d₁ ≫ (asIso l₁ ≪≫ (asIso l₂).symm).hom →
  let W := (groupSchemeActionProduct G C).X
  let pr : StackInGroupoids.Hom W C.X := groupSchemeActionProjectionPseudofunctor G C
  let sm : StackInGroupoids.Hom W C.X := actC.smul
  let sqPr := sq.projection
  let sqSm := sq.action
  let v : StackInGroupoids.Hom W (groupSchemeActionProduct G X).X := m.onProduct
  let R := twoFibreProductStack q q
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
    ∀ (rB : StackInGroupoids.Hom R (schemeStack (Spec (.of ℂ)))),
    IsSeparatedDMFiniteType ⟨R,rB⟩ →
    let l₀ := dmEtaleDerivedTriangleComparison k i (i'.vcomp k) c hV hY hD
    let l₁ := dmEtaleDerivedTriangleComparison k i' (i'.vcomp k) (Iso.refl _) hV hY hD
    let r₀ := dmEtaleDerivedTriangleComparison l i (t.vcomp pr) b₀ hV hC hD
    let r₁ := dmEtaleDerivedTriangleComparison l i' (t.vcomp sm) b₁ hV hC hD
    let s₀ := dmEtaleDerivedTriangleComparison (X := W) (T := D) (S := C.X) pr t (t.vcomp pr) (Iso.refl _) hW hC hD
    let s₁ := dmEtaleDerivedTriangleComparison (X := W) (T := D) (S := C.X) sm t (t.vcomp sm) (Iso.refl _) hW hC hD
    (l₀.inv.app E ≫ (K[i,hV,hD]).map α.hom ≫ r₀.hom.app A) ≫
      (s₀.inv.app A ≫ (K[t,hW,hD]).map dA.descentIso.hom ≫ s₁.hom.app A) =
        l₁.inv.app E ≫ (K[i',hV,hD]).map α.hom ≫ r₁.hom.app A →
    ∃ j : F₁.obj ((F[f,hZ,hY]).obj (E ⊗ H₁)) ≅ F₂.obj B,
      DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j dB ∧
      F₁.map φ₁ ≫ m₁ = j.hom ≫ F₂.map φ ≫ m₂ := by
  intro L F₁ J₁ K₁ H₁ face₁ F₂ J₂ K₂ H₂ face₂ α K₀ W₀ B m₁ m₂ hm₁ hm₂
    l₁ l₂ hl₁ hl₂ c e φ he dA dB him h₁ h₂ hd W pr sm sqPr sqSm v R a b product s d
    D r i i' t hD sa sb st U M N c₀ b₀ b₁ hsa hsb hma hnb hpr hsm rB hrB _ _ _ _ _ _ hact
  obtain ⟨hu, _, β, ht, _⟩ := nodalTraceBaseMate g hC hX p₂ q₂ pρ₂ eρ₂ hB₂ hC₂
    P₂ Pρ₂ system₂ hc₂ A d₂ c₂ φ₂ hφ₂ hs hn₂ hn₁ system₁
    (T := ⟨P,pB⟩) p l u sqC hpB hV
  obtain ⟨hr, hmono, huniq⟩ := nodalTraceBaseMate g hC hX p₂ q₂ pρ₂ eρ₂ hB₂ hC₂
    P₂ Pρ₂ system₂ hc₂ A d₂ c₂ φ₂ hφ₂ hs hn₂ hn₁ system₁
    (T := ⟨R,rB⟩) (d.vcomp action.smul) (t.vcomp sm) r N hrB hD
  refine mixedMarkedArrowOfRoof f hY hZ p₁ q₁ pρ₁ eρ₁ hB₁ hC₁ P₁ Pρ₁ system₁ hc₁ E d₁ c₁ φ₁ hφ₁
    g hC hX p₂ q₂ pρ₂ eρ₂ hB₂ hC₂ P₂ Pρ₂ system₂ hc₂ A d₂ c₂ φ₂ hφ₂ q p k l u sqY sqC hP hV hu
    α β m₁ m₂ l₁ l₂ c e φ he (fun j => DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j dB)
    h₁ h₂ hd ht ?_
  intro w j hw hj
  exact resolvedCotangentMarking q p action O hX hP hZ hGX hTriple m hY hC hV hW hT sqY sqC sq
    system₁ system₂ hc₁ hc₂ hu dA e dB him α β w j ht hw hj hD sa sb st U M N c₀ b₀ b₁
    hsa hsb hma hnb hpr hsm (_hm := @IsIso.mono_of_iso _ _ _ _ _ hmono) hr huniq hact

end HodgeAtoms
