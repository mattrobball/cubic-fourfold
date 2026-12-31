module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_mark_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_face
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.differential_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_post
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_mark_roof
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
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
/-- The marked source on the original target induces a comparison of the
differentials on the common curve compatible with the overlap action. -/
theorem associatedTargetMarkedSource {S : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {U X B : Over S} [ModObj T.X U] [ModObj T.X X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    [Flat π.left] [Flat U.hom] [Smooth Y.hom]
    (h : IsAlgebraicAssociatedBundle γ[T.X,U] γ[T.X,X] π Y cover)
    (hπ : γ[T.X,U] ≫ π = snd T.X U ≫ π) :
    let M : StackOver S := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    let D : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let act := (schemeTargetAction T X).choose
    let u := schemeStackMap (fst U X).left
    let W := (groupSchemeActionProduct T.X M).X
    let H := (groupSchemeActionProduct T.X D).X
    let s₀ := groupSchemeActionProjectionPseudofunctor T.X D
    let f := schemeStackMap Y.hom
    let e := schemeStackMap U.hom
    let b := schemeStackMap π.left
    ∀ {b₂ : DmStackGroupAction (G := T.X) D.X D.toBase}
      (pY : EquivariantDmStackMorphism M.X D.X M.toBase D.toBase M.toBase act b₂),
    b₂.smul = s₀ →
    ∀ (hY : IsDeligneMumford (schemeStack Y.left)) (hX : IsDeligneMumford M.X)
      (hW : IsDeligneMumford W) (hB : IsDeligneMumford (schemeStack B.left))
      (hS : IsAlgebraicStack D.X) (hH : IsAlgebraicStack H)
      (base : SmoothAtlas (schemeStack B.left).toSchPseudofunctor)
      (L : RelativeDmCotangentPresentation M.toBase)
      (P' : RelativeDmCotangentPresentation pY.onProduct),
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
    (_cq : Cell(V₁,schemeStack Y.left;k.vcomp ν,κ.vcomp (schemeStackMap cover.left)))
    (_cp : Cell(V₁,schemeStack X.left;κ.vcomp (schemeStackMap (snd U X).left),l.vcomp F))
    (_cu : Cell(V₁,schemeStack U.left;κ.vcomp (schemeStackMap (fst U X).left),u₁.vcomp w₁))
    (c₁ : Cell(D₁,Z;i.vcomp k,j.vcomp k))
    (_ci : Cell(D₁,Q₁;i.vcomp u₁,r.vcomp a₀)) (_cj : Cell(D₁,Q₁;j.vcomp u₁,r.vcomp b₀))
    (_ct : Cell(D₁,(groupSchemeActionProduct T.X N).X;z₁.vcomp m.onProduct,r.vcomp d))
    (c₀ : Cell(D₁,C₁.X;i.vcomp l,z₁.vcomp (groupSchemeActionProjectionPseudofunctor T.X C₁)))
    (_coord : ∀ T₁ (o : H₁.toSchPseudofunctor.obj T₁),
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
    (_e₃ : Cell[κ ≫ₛ u,ρ₃ ≫ₛ g₃])
    (_f₁ : Cell[t₁ ≫ₛ g₁,g₃ ≫ₛ b]) (_f₂ : Cell[t₂ ≫ₛ g₂,g₃ ≫ₛ e])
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
    (hTrip : IsDeligneMumford (tripDom (G := T.X) C₁.toBase))
    (dA : EquivariantActionGroupoidDescent S T.X hC actC K' hWC
      (smallEtaleHasDerivedCategory _) hTrip (smallEtaleHasDerivedCategory _)),
    IsTargetPullbackAction (A := K') (i := ρ₂) (F := F) (b₀ := actC) (b₁ := act) (b₂ := b₂)
      (W := C₁) (Z := M) (L := ⟨B₂,g₂⟩) T n pY P' hC hX h₂ hS hWC hW hH hTrip e₂ L R₂ d₂ dA →
    let s' := groupSchemeActionProjectionPseudofunctor T.X C₁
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
      (s₀.inv.app K' ≫ (dmStackDerivedPullback z₁ hWC hD).map dA.descentIso.hom ≫ s₁.hom.app K') =
      l₁.inv.app E' ≫ (dmStackDerivedPullback j hV₁ hD).map j'.hom ≫ r₁.hom.app K' := by
  intro M D act u W H s₀ f e b b₂ pY hs hY hX hW hB hS hH base L P'
    D₁ V₁ Z H₁ Q₁ C₁ N actC actN p₁ F m n i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ
    cq cp cu c₁ ci cj ct c₀ coord after' hD hV₁ hZ hC hWC
    B₁ B₂ B₃ h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ g₁ g₂ g₃ t₁ t₂ e₁ e₂ e₃ f₁ f₂ r₁ r₂ hr atlas R₂ R₃
    R₁ m₁ m₂ d₁ hm₁ hm₂ K' d₂ hTrip dA hmark
  unfold IsTargetPullbackAction at hmark
  obtain ⟨i₀,dP,hi₀,hdP,hδ⟩ := hmark
  have he := (isEquivariantDerivedHom_iff hC actC dP dA i₀.inv).mp hδ
  rw [hdP] at he
  let P := U ⊗ X
  let V := T.X ⊗ U
  let R := T.X ⊗ P
  let a := schemeStackMap (snd T.X P).left
  let a' := schemeStackMap (lift (MonoidalCategory.whiskerLeft T.X (fst U X) ≫ γ[T.X,U])
        (MonoidalCategory.whiskerLeft T.X (snd U X) ≫ γ[T.X,X])).left
  let w := schemeStackMap (MonoidalCategory.whiskerLeft T.X (fst U X)).left
  let p := schemeStackMap (snd U X).left
  let q := schemeStackMap cover.left
  have hP := schemeStack_isDeligneMumford P.left
  have hR := schemeStack_isDeligneMumford R.left
  have hU := (schemeStack_isDeligneMumford U.left).isAlgebraicStack
  have hV := (schemeStack_isDeligneMumford V.left).isAlgebraicStack
  obtain ⟨au⟩ := hU.nonempty_smoothAtlas
  obtain ⟨av⟩ := hV.nonempty_smoothAtlas
  let C := RelativeDmCotangentPresentation.ofSmoothAtlas (f := u) hP hU au
  let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := w) hR hV av
  have hq : q ≫ₛ f = u ≫ₛ b := by
    dsimp only [q,f,u,b]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap (congrArg Over.Hom.left ((isAlgebraicAssociatedBundle_iff ..).mp h).1.w)
  have hp : p ≫ₛ M.toBase = u ≫ₛ e := by
    dsimp only [p,M,u,e]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, Over.w, Over.w]
  have hc : a ≫ₛ q = a' ≫ₛ q := by
    dsimp only [a,q,a']
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Over.comp_left,
      ← Over.comp_left, ((isAlgebraicAssociatedBundle_iff ..).mp h).2]
  exact associatedTargetMarkRoof T h hπ pY hs hY hX hP hR hW hB hS hU hV hH
    (eqc hq) (eqc hp) (eqc hc) base L C Q P' (C₁ := C₁) (N := N)
    m n i j z₁ k l u₁ r a₀ b₀ d w₁ ν κ cq cp cu c₁ ci cj ct c₀ coord after'
    hD hV₁ hZ hC hWC h₁ h₂ h₃ ρ₁ ρ₂ ρ₃ g₁ g₂ g₃ t₁ t₂ e₁ e₂ e₃ f₁ f₂ r₁ r₂ hr atlas R₂ R₃
    d₂ i₀ hi₀ dA.descentIso he

end HodgeAtoms
