module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_mark_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_face
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.differential_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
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
/-- A single marking on the common curve intertwines the two linearizations
and carries the mixed universal differential to the original one. -/
theorem associatedTargetMarkRoof {S : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {U X B : Over S} [ModObj T.X U] [ModObj T.X X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    [Flat π.left] [Flat U.hom] [Smooth Y.hom]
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
      (hW : IsDeligneMumford W) (hB : IsDeligneMumford (schemeStack B.left))
      (hS : IsAlgebraicStack D.X) (hU : IsAlgebraicStack (schemeStack U.left))
      (_hV : IsAlgebraicStack (schemeStack V.left)) (hH : IsAlgebraicStack H)
      (eq : Cell[q ≫ₛ f,u ≫ₛ b]) (ep : Cell[p ≫ₛ M.toBase,u ≫ₛ e])
      (c : Cell[a ≫ₛ q,a' ≫ₛ q])
      (base : SmoothAtlas (schemeStack B.left).toSchPseudofunctor)
      (L : RelativeDmCotangentPresentation M.toBase)
      (C : RelativeDmCotangentPresentation u) (Q : RelativeDmCotangentPresentation w)
      (P' : RelativeDmCotangentPresentation pY.onProduct),
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hY hB.isAlgebraicStack base
    let K := L.cotangentObject hX hS
    let δ := dmCotangentTorusLinearization (G := T.X) (X := M) (Y := D)
      (f := M.toBase) (actX := act) (actY := b₂) pY hX hS hW hH L P' inferInstance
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

    {B₁ B₂ B₃ : StackInGroupoids.{0}} (h₁ : IsAlgebraicStack B₁)
    (h₂ : IsAlgebraicStack B₂) (h₃ : IsAlgebraicStack B₃)
    (ρ₁ : StackInGroupoids.Hom Z B₁) (ρ₂ : StackInGroupoids.Hom C₁.X B₂)
    (ρ₃ : StackInGroupoids.Hom V₁ B₃)
    (g₁ : StackInGroupoids.Hom B₁ (schemeStack B.left))
    (g₂ : StackInGroupoids.Hom B₂ D.X) (g₃ : StackInGroupoids.Hom B₃ (schemeStack U.left))
    (t₁ : StackInGroupoids.Hom B₃ B₁) (t₂ : StackInGroupoids.Hom B₃ B₂)
    (e₁ : Cell[ν ≫ₛ f,ρ₁ ≫ₛ g₁]) (e₂ : Cell[F ≫ₛ M.toBase,ρ₂ ≫ₛ g₂])
    (e₃ : Cell[κ ≫ₛ u,ρ₃ ≫ₛ g₃])
    (f₁ : Cell[t₁ ≫ₛ g₁,g₃ ≫ₛ b]) (f₂ : Cell[t₂ ≫ₛ g₂,g₃ ≫ₛ e])
    (r₁ : Cell[k ≫ₛ ρ₁,ρ₃ ≫ₛ t₁]) (r₂ : Cell[l ≫ₛ ρ₂,ρ₃ ≫ₛ t₂])
    (hr : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (atlas : SmoothAtlas B₁.toSchPseudofunctor)
    (R₂ : RelativeDmCotangentPresentation ρ₂) (R₃ : RelativeDmCotangentPresentation ρ₃),
    let R₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hZ h₁ atlas
    let m₁ := (RelativeDmCotangentDescent hZ hV₁ h₁ h₃ ρ₁ ρ₃ k t₁ r₁ R₁ R₃).val
    let m₂ := (RelativeDmCotangentDescent hC hV₁ h₂ h₃ ρ₂ ρ₃ l t₂ r₂ R₂ R₃).val
    let d₁ := (smoothTargetRelativeDifferential Y.hom hY hB base hZ h₁ ρ₁ hr atlas g₁ ν e₁).val
    ∀ [IsIso m₁] [IsIso m₂] {K' : DerivedCategory (DifferentialStackModules C₁.X)}
    (d₂ : K' ⟶ R₂.cotangentObject hC h₂)
    (i₀ : K' ≅ (dmStackDerivedPullback F hX hC).obj K),
    i₀.hom ≫ (RelativeDmCotangentDescent hX hC hS h₂ M.toBase ρ₂ F g₂ e₂ L R₂).val = d₂ →
    ∀ (δ' : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor T.X C₁) hC hWC).obj K' ≅
      (dmStackDerivedPullback actC.smul hC hWC).obj K'),
    let s' := groupSchemeActionProjectionPseudofunctor T.X C₁
    (dmStackDerivedPullback s' hC hWC).map i₀.inv ≫ δ'.hom =
      (fixedObstructionDescentIso F n.onProduct s act.smul s' actC.smul
        (eqc n.onProduct_snd.symm) (eqc n.smul_hom) hX hC hW hWC K δ).hom ≫
        (dmStackDerivedPullback actC.smul hC hWC).map i₀.inv →
    let E' := (DerivedCategory.singleFunctor _ 0).obj
      ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism ν hY hZ)).obj
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hB hY).structureMap).1)
    ∃ j' : (dmStackDerivedPullback k hZ hV₁).obj E' ≅ (dmStackDerivedPullback l hC hV₁).obj K',
    j'.hom ≫ (dmStackDerivedPullback l hC hV₁).map d₂ =
      (dmStackDerivedPullback k hZ hV₁).map d₁ ≫ (asIso m₁ ≪≫ (asIso m₂).symm).hom ∧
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
    hY hX hP hR hW hB hS hU hV hH eq ep c base L C Q P' A K δ
    D₁ V₁ Z H₁ Q₁ C₁ N actC actN p₁ F m n i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ
    cq cp cu c₁ ci cj ct c₀ coord after' hD hV₁ hZ hC hWC
    B₁ B₂ B₃ h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ g₁ g₂ g₃ t₁ t₂ e₁ e₂ e₃ f₁ f₂ r₁ r₂ hr atlas R₂ R₃
    R₁ m₁ m₂ d₁ hm₁ hm₂ K' d₂ i₀ hi₀ δ' s' hδ E'
  have hp := ((isAlgebraicAssociatedBundle_iff ..).mp h).1
  have hq := (Stacks.CategoryTheory.Over.isPullback_iff_left _ _ _ _ hp.w).mp hp
  let z := (RelativeDmCotangentDescent hY hP hB.isAlgebraicStack hU f u q b eq A C).val
  let y := (RelativeDmCotangentDescent hX hP hS hU M.toBase u p e ep L C).val
  have hz : IsIso z := isIso_cotangentDescent_of_schemePullback hq hY hP hB.isAlgebraicStack hU eq A C
  have hy : IsIso y := isIso_cotangentDescent_of_schemePullback
    (IsPullback.of_hasPullback U.hom X.hom).flip hX hP hS hU ep L C
  obtain ⟨ε,hε⟩ := smoothTargetRelativeDifferential_factor Y.hom hY hB base hZ h₁ ρ₁ hr atlas g₁ ν e₁
  have hact := associatedTargetMarkAction T h hπ pY hs hY hX hP hR hW hB.isAlgebraicStack hS hU hV hH
    eq ep c A L C Q P' (C₁ := C₁) (N := N) m n i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ
    cq cp cu c₁ ci cj ct c₀ coord after' hD hV₁ hZ hC hWC ε i₀.symm δ' hδ
  let d₃ := (RelativeDmCotangentDescent hP hV₁ hU h₃ u ρ₃ κ g₃ e₃ C R₃).val
  have hdiff := markedTargetDifferentialRoof hP hY hX hV₁ hZ hC q p k l κ ν F cq cp z y ε i₀
    d₁ d₂ d₃ m₁ m₂
    (markedTargetDifferentialFace hY hP hZ hV₁ hB.isAlgebraicStack hU h₁ h₃
      f u g₁ g₃ ν ρ₁ κ ρ₃ e₁ e₃ q b t₁ k eq f₁ cq r₁
      (fun _ x y _ _ => Discrete.hom_eq (X := x.down) (Y := y.down)) A C R₁ R₃ ε d₁ hε)
    (markedTargetDifferentialFace hX hP hC hV₁ hS hU h₂ h₃
      M.toBase u g₂ g₃ F ρ₂ κ ρ₃ e₂ e₃ p e t₂ l ep f₂ cp.symm r₂
      (fun _ x y _ _ => Discrete.hom_eq (X := x.down) (Y := y.down)) L C R₂ R₃ i₀ d₂ hi₀)
  exact ⟨_,hdiff,hact⟩

end HodgeAtoms
