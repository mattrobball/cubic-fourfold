module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_mark
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_curve
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_triangle
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Pseudofunctor.StrongTrans MonObj
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
namespace HodgeAtoms
open CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance high] smallEtaleHasDerivedCategory
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Cell[" x "," y "]" => @Iso _ Pseudofunctor.StrongTrans.homCategory x y

set_option quotPrecheck false in
local notation "pt[" f "," V "," x "]" => (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)).obj x

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

seal groupSchemeActionProjectionPseudofunctor TauCeti.Stack.twoFiberProduct.snd
  dmStackDerivedPullback dmCotangentTorusLinearization in
/-- The cotangent marking along the common curve is compatible with the action
by restricting the associated bundle marking and transporting its coefficient. -/
theorem associatedTargetMarkAction {S : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {U X B : Over S} [ModObj T.X U] [ModObj T.X X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[T.X,U] γ[T.X,X] π Y cover)
    (hπ : γ[T.X,U] ≫ π = snd T.X U ≫ π) :
    let M : StackOver S := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let D : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let act := (schemeTargetAction T X).choose
    let P := U ⊗ X
    let V := T.X ⊗ U
    let R := T.X ⊗ P
    let W := (groupSchemeActionProduct T.X M).X
    let H := (groupSchemeActionProduct T.X D).X
    let a := schemeStackMap (snd T.X P).left
    let a' := schemeStackMap (lift (MonoidalCategory.whiskerLeft T.X (fst U X) ≫ γ[T.X,U])
        (MonoidalCategory.whiskerLeft T.X (snd U X) ≫ γ[T.X,X])).left
    let w := schemeStackMap (MonoidalCategory.whiskerLeft T.X (fst U X)).left
    let u := schemeStackMap (fst U X).left
    let p := schemeStackMap (snd U X).left
    let q := schemeStackMap cover.left
    let s := groupSchemeActionProjectionPseudofunctor T.X M
    let s₀ := groupSchemeActionProjectionPseudofunctor T.X D
    let f := schemeStackMap Y.hom
    let e := schemeStackMap U.hom
    let b := schemeStackMap π.left
    ∀ {b₂ : DmStackGroupAction (G := T.X) D.X D.toBase}
      (pY : EquivariantDmStackMorphism M.X D.X M.toBase D.toBase M.toBase act b₂),
    b₂.smul = s₀ →
    ∀ (hY : IsDeligneMumford (schemeStack Y.left)) (hX : IsDeligneMumford M.X)
      (hP : IsDeligneMumford (schemeStack P.left)) (hR : IsDeligneMumford (schemeStack R.left))
      (hW : IsDeligneMumford W) (hB : IsAlgebraicStack (schemeStack B.left))
      (hS : IsAlgebraicStack D.X) (hU : IsAlgebraicStack (schemeStack U.left))
      (_hV : IsAlgebraicStack (schemeStack V.left)) (hH : IsAlgebraicStack H)
      (eq : Cell[q ≫ₛ f,u ≫ₛ b]) (ep : Cell[p ≫ₛ M.toBase,u ≫ₛ e])
      (c : Cell[a ≫ₛ q,a' ≫ₛ q])
      (A : RelativeDmCotangentPresentation f) (L : RelativeDmCotangentPresentation M.toBase)
      (C : RelativeDmCotangentPresentation u) (_Q : RelativeDmCotangentPresentation w)
      (P' : RelativeDmCotangentPresentation pY.onProduct),
    let z := (RelativeDmCotangentDescent hY hP hB hU f u q b eq A C).val
    let y := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p e ep L C).val
    let K := L.cotangentObject hX hS
    let δ := dmCotangentTorusLinearization (G := T.X) (X := M) (Y := D)
      (f := M.toBase) (actX := act) (actY := b₂) pY hX hS hW hH L P' inferInstance
    ∀ [IsIso z] [IsIso y],
    let J := asIso z ≪≫ (asIso y).symm
    ∀ {D₁ V₁ Z H₁ Q₁ : StackInGroupoids.{0}} {C₁ N : StackOver S}
    {actC : DmStackGroupAction (G := T.X) C₁.X C₁.toBase}
    {actN : DmStackGroupAction (G := T.X) N.X N.toBase}
    {p₁ : StackInGroupoids.Hom C₁.X N.X} {F : StackInGroupoids.Hom C₁.X (schemeStack X.left)}
    (m : EquivariantDmStackMorphism C₁.X N.X C₁.toBase N.toBase p₁ actC actN)
    (n : EquivariantDmStackMorphism C₁.X (schemeStack X.left) C₁.toBase (schemeStackMap X.hom) F actC act)
    (i j : StackInGroupoids.Hom D₁ V₁) (z₁ : StackInGroupoids.Hom D₁ (groupSchemeActionProduct T.X C₁).X)
    (k : StackInGroupoids.Hom V₁ Z) (l : StackInGroupoids.Hom V₁ C₁.X)
    (u₁ : StackInGroupoids.Hom V₁ Q₁) (r : StackInGroupoids.Hom D₁ H₁)
    (a₀ b₀ : StackInGroupoids.Hom H₁ Q₁)
    (d : StackInGroupoids.Hom H₁ (groupSchemeActionProduct T.X N).X)
    (w₁ : StackInGroupoids.Hom Q₁ (schemeStack U.left))
    (ν : StackInGroupoids.Hom Z (schemeStack Y.left))
    (κ : StackInGroupoids.Hom V₁ (schemeStack (U ⊗ X).left))
    (cq : Cell(V₁,schemeStack Y.left;k.vcomp ν,κ.vcomp (schemeStackMap cover.left)))
    (cp : Cell(V₁,schemeStack X.left;κ.vcomp (schemeStackMap (snd U X).left),l.vcomp F))
    (cu : Cell(V₁,schemeStack U.left;κ.vcomp (schemeStackMap (fst U X).left),u₁.vcomp w₁))
    (c₁ : Cell(D₁,Z;i.vcomp k,j.vcomp k))
    (ci : Cell(D₁,Q₁;i.vcomp u₁,r.vcomp a₀)) (cj : Cell(D₁,Q₁;j.vcomp u₁,r.vcomp b₀))
    (ct : Cell(D₁,(groupSchemeActionProduct T.X N).X;z₁.vcomp m.onProduct,r.vcomp d))
    (c₀ : Cell(D₁,C₁.X;i.vcomp l,z₁.vcomp (groupSchemeActionProjectionPseudofunctor T.X C₁)))
    (coord : ∀ T₁ (o : H₁.toSchPseudofunctor.obj T₁),
      ∃ (b : T₁.as.unop ⟶ S) (g : Over.mk b ⟶ T.X) (y : Over.mk b ⟶ U),
        (pt[d,T₁,o]).fst.down.as = g.left ∧
        (pt[a₀.vcomp w₁,T₁,o]).down.as = y.left ∧
        (pt[b₀.vcomp w₁,T₁,o]).down.as = (g • y).left) 
    (after' : Cell[j ≫ₛ l,z₁ ≫ₛ actC.smul])
    (hD : IsDeligneMumford D₁) (hV₁ : IsDeligneMumford V₁) (hZ : IsDeligneMumford Z)
    (hC : IsDeligneMumford C₁.X) (hWC : IsDeligneMumford (groupSchemeActionProduct T.X C₁).X)
    {E' : DerivedCategory (DifferentialStackModules Z)}
    (ε : E' ≅ (dmStackDerivedPullback ν hY hZ).obj (A.cotangentObject hY hB))
    {K' : DerivedCategory (DifferentialStackModules C₁.X)}
    (i₀ : (dmStackDerivedPullback F hX hC).obj K ≅ K')
    (δ' : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor T.X C₁) hC hWC).obj K' ≅
      (dmStackDerivedPullback actC.smul hC hWC).obj K'),
    let s' := groupSchemeActionProjectionPseudofunctor T.X C₁
    (dmStackDerivedPullback s' hC hWC).map i₀.hom ≫ δ'.hom =
      (fixedObstructionDescentIso F n.onProduct s act.smul s' actC.smul
        (eqc n.onProduct_snd.symm) (eqc n.smul_hom) hX hC hW hWC K δ).hom ≫
        (dmStackDerivedPullback actC.smul hC hWC).map i₀.hom →
    let j₀ := (dmStackDerivedPullback k hZ hV₁).mapIso ε ≪≫
      (dmDerivedPullbackSquareOfTwoCell ν k q κ cq hY hZ hP hV₁).app (A.cotangentObject hY hB) ≪≫
      (dmStackDerivedPullback κ hP hV₁).mapIso J ≪≫
      (dmDerivedPullbackSquareOfTwoCell p κ F l cp hX hP hC hV₁).app K
    let j' := j₀ ≪≫ (dmStackDerivedPullback l hC hV₁).mapIso i₀
    let l₀ := dmEtaleDerivedTriangleComparison k i (j.vcomp k) c₁ hV₁ hZ hD
    let l₁ := dmEtaleDerivedTriangleComparison k j (j.vcomp k) (Iso.refl _) hV₁ hZ hD
    let r₀ := dmEtaleDerivedTriangleComparison l i (z₁.vcomp s') c₀ hV₁ hC hD
    let r₁ := dmEtaleDerivedTriangleComparison l j (z₁.vcomp actC.smul) after' hV₁ hC hD
    let s₀ := dmEtaleDerivedTriangleComparison s' z₁ (z₁.vcomp s') (Iso.refl _) hWC hC hD
    let s₁ := dmEtaleDerivedTriangleComparison actC.smul z₁ (z₁.vcomp actC.smul) (Iso.refl _) hWC hC hD
    (l₀.inv.app E' ≫ (dmStackDerivedPullback i hV₁ hD).map j'.hom ≫ r₀.hom.app K') ≫
      (s₀.inv.app K' ≫ (dmStackDerivedPullback z₁ hWC hD).map δ'.hom ≫ s₁.hom.app K') =
      l₁.inv.app E' ≫ (dmStackDerivedPullback j hV₁ hD).map j'.hom ≫ r₁.hom.app K' := by
  intro M D act P V R W H a a' w u p q s s₀ f e b b₂ pY hs
    hY hX hP hR hW hB hS hU hV hH eq ep c A L C Q P' z y K δ hz hy J
    D₁ V₁ Z H₁ Q₁ C₁ N actC actN p₁ F m n i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ
    cq cp cu c₁ ci cj ct c₀ coord after' hD hV₁ hZ hC hWC E' ε K' i₀ δ' s' hδ
  obtain ⟨t,hg,before,after,mark⟩ := associatedTargetMarkOfBundle T h hπ pY hs
    hY hX hP hR hW hB hS hU hV hH eq ep c A L C Q P'
  obtain ⟨r',hi,hj,ht⟩ := associatedTargetOverlapOfCurves (C := C₁) (N := N) h m n
    i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ cq cp cu c₁ ci cj ct c₀ coord t hg before
  exact markedTargetCoefficientTriangle c c₁ cq cp (eqc hi) (eqc hj) (eqc ht)
    (eqc n.onProduct_snd.symm) (eqc n.smul_hom) before after c₀ after'
    (fun _ x y _ _ => Discrete.hom_eq (X := x.down) (Y := y.down))
    (fun _ x y _ _ => Discrete.hom_eq (X := x.down) (Y := y.down))
    hR hP hY hD hV₁ hZ hC hX hW hWC J ε δ mark i₀ δ' hδ

end HodgeAtoms
