module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_faces
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_target_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_overlap
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.target_scheme
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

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

/-- The two maps from the overlap give a compatible family of action faces
and a cartesian translation square over the base of the trivialization. -/
theorem associatedTargetOverlapData {S : Scheme.{0}} (T : Grp (Over S))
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
    let e := schemeStackMap U.hom
    let b := schemeStackMap π.left
    ∀ {b₂ : DmStackGroupAction (G := T.X) D.X D.toBase}
      (pY : EquivariantDmStackMorphism M.X D.X M.toBase D.toBase M.toBase act b₂),
    b₂.smul = s₀ →
    let g := schemeStackMap (snd T.X U).left
    let d := schemeStackMap γ[T.X,U].left
    ∃ (t : StackInGroupoids.Hom (schemeStack R.left) W)
      (v : StackInGroupoids.Hom (schemeStack V.left) H),
      t ≫ₛ actFst (G := T.X) M.toBase = schemeStackMap (fst T.X P).left ∧
      (a ≫ₛ u = w ≫ₛ g) ∧ (a' ≫ₛ u = w ≫ₛ d)
      ∧ (a ≫ₛ q = a' ≫ₛ q) ∧ (g ≫ₛ b = d ≫ₛ b)
      ∧ (t ≫ₛ pY.onProduct = w ≫ₛ v)
      ∧ (a ≫ₛ p = t ≫ₛ s) ∧ (a' ≫ₛ p = t ≫ₛ act.smul)
      ∧ (g ≫ₛ e = v ≫ₛ s₀) ∧ (d ≫ₛ e = v ≫ₛ b₂.smul) ∧
      IsPullback (lift (MonoidalCategory.whiskerLeft T.X (fst U X) ≫ γ[T.X,U])
        (MonoidalCategory.whiskerLeft T.X (snd U X) ≫ γ[T.X,X])).left
        (MonoidalCategory.whiskerLeft T.X (fst U X)).left (fst U X).left γ[T.X,U].left := by
  intro M D act P V R W H a a' w u p q s s₀ e b b₂ pY hs g d
  obtain ⟨t,v,hf,ht,ht',het,hv⟩ := associatedTargetActionFaces T U X pY
  have hl : a ≫ₛ u = w ≫ₛ g := by
    dsimp only [a,u,w,g]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Over.comp_left,
      ← Over.comp_left, whiskerLeft_snd]
  have hn : a' ≫ₛ u = w ≫ₛ d := by
    dsimp only [a',u,w,d]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Over.comp_left,
      ← Over.comp_left, lift_fst]
  have hb : g ≫ₛ b = d ≫ₛ b := by
    dsimp only [g,d,b]
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Over.comp_left, ← Over.comp_left, hπ]
  have hg : g ≫ₛ e = v ≫ₛ s₀ := by
    rw [hv]
    dsimp only [g,e]
    rw [← schemeStackMap_comp_eq, Over.w]
  have hd : d ≫ₛ e = v ≫ₛ b₂.smul := by
    rw [hs,hv]
    dsimp only [d,e]
    rw [← schemeStackMap_comp_eq, Over.w]
    rfl
  have hc : a ≫ₛ q = a' ≫ₛ q := by
    dsimp only [a,q,a']
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, ← Over.comp_left,
      ← Over.comp_left, ((isAlgebraicAssociatedBundle_iff ..).mp h).2]
  exact ⟨t,v,hf,hl,hn,hc,hb,het,ht.symm,ht'.symm,
    hg,hd,associatedTargetDiagonal h hπ⟩

attribute [local instance high] smallEtaleHasDerivedCategory
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Cell[" x "," y "]" => @Iso _ Pseudofunctor.StrongTrans.homCategory x y

local notation "sm[" f "]" => schemeStackMap f
local notation "st[" X "]" => schemeStack X

seal groupSchemeActionProjectionPseudofunctor TauCeti.Stack.twoFiberProduct.snd
  dmStackDerivedPullback dmCotangentTorusLinearization in
/-- Over a diagram of scheme maps, the target linearization gives the
coefficient marking once the translation square is cartesian.
The comparison cells may be the ones chosen for the restricted marking. -/
theorem associatedTargetMark {S : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {Y X P R U V B : Scheme.{0}}
    {x : X ⟶ S} {f : Y ⟶ B} {u : P ⟶ U} {w : R ⟶ V}
    {q : P ⟶ Y} {p : P ⟶ X} {b : U ⟶ B} {e : U ⟶ S}
    {a a' : R ⟶ P} {g d : V ⟶ U} [Flat d]
    (hcart : IsPullback a' w u d) :
    let M : StackOver S := ⟨schemeStack X, schemeStackMap x⟩
    let D : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let W := (groupSchemeActionProduct T.X M).X
    let H := (groupSchemeActionProduct T.X D).X
    let s := groupSchemeActionProjectionPseudofunctor T.X M
    let s₀ := groupSchemeActionProjectionPseudofunctor T.X D
    ∀ {act : DmStackGroupAction (G := T.X) M.X M.toBase}
      {b₂ : DmStackGroupAction (G := T.X) D.X D.toBase}
      (pY : EquivariantDmStackMorphism M.X D.X M.toBase D.toBase M.toBase act b₂)
      (t : StackInGroupoids.Hom (schemeStack R) W)
      (v : StackInGroupoids.Hom (schemeStack V) H)
      (_hl : sm[a] ≫ₛ sm[u] = sm[w] ≫ₛ sm[g])
      (_hn : sm[a'] ≫ₛ sm[u] = sm[w] ≫ₛ sm[d])
      (_hb : sm[g] ≫ₛ sm[b] = sm[d] ≫ₛ sm[b])
      (_het : t ≫ₛ pY.onProduct = sm[w] ≫ₛ v)
      (ht : Cell[sm[a] ≫ₛ sm[p], t ≫ₛ s])
      (ht' : Cell[sm[a'] ≫ₛ sm[p], t ≫ₛ act.smul])
      (_hg : sm[g] ≫ₛ sm[e] = v ≫ₛ s₀)
      (_hd : sm[d] ≫ₛ sm[e] = v ≫ₛ b₂.smul)
      (hY : IsDeligneMumford st[Y]) (hX : IsDeligneMumford M.X)
      (hP : IsDeligneMumford st[P]) (hR : IsDeligneMumford st[R])
      (hW : IsDeligneMumford W) (hB : IsAlgebraicStack st[B])
      (hS : IsAlgebraicStack D.X) (hU : IsAlgebraicStack st[U])
      (_hV : IsAlgebraicStack st[V]) (hH : IsAlgebraicStack H)
      (eq : Cell[sm[q] ≫ₛ sm[f],sm[u] ≫ₛ sm[b]])
      (ep : Cell[sm[p] ≫ₛ M.toBase,sm[u] ≫ₛ sm[e]])
      (c : Cell[sm[a] ≫ₛ sm[q],sm[a'] ≫ₛ sm[q]])
      (A : RelativeDmCotangentPresentation sm[f]) (L : RelativeDmCotangentPresentation M.toBase)
      (C : RelativeDmCotangentPresentation sm[u]) (_Q : RelativeDmCotangentPresentation sm[w])
      (P' : RelativeDmCotangentPresentation pY.onProduct),
    let z := (RelativeDmCotangentDescent hY hP hB hU sm[f] sm[u] sm[q] sm[b] eq A C).val
    let y := (RelativeDmCotangentDescent hX hP hS hU M.toBase sm[u] sm[p] sm[e] ep L C).val
    let K := L.cotangentObject hX hS
    let δ := dmCotangentTorusLinearization (G := T.X) (X := M) (Y := D)
      (f := M.toBase) (actX := act) (actY := b₂) pY hX hS hW hH L P' inferInstance
    ∀ [IsIso z] [IsIso y],
    let J := asIso z ≪≫ (asIso y).symm
    ((dmStackDerivedPullback sm[a] hP hR).mapIso J ≪≫
      (dmDerivedPullbackSquareOfTwoCell sm[p] sm[a] s t ht hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback t hW hR).map δ.hom =
    (dmDerivedPullbackSquareOfTwoCell sm[q] sm[a] sm[q] sm[a'] c hY hP hP hR).hom.app
      (A.cotangentObject hY hB) ≫
      ((dmStackDerivedPullback sm[a'] hP hR).mapIso J ≪≫
        (dmDerivedPullbackSquareOfTwoCell sm[p] sm[a'] act.smul t ht' hX hP hW hR).app K).hom := by
  intro M D W H s s₀ act b₂ pY t v hl hn hb het ht ht' hg hd
    hY hX hP hR hW hB hS hU hV hH eq ep c A L C Q P' z y K δ hz hy J
  have hj := isIso_cotangentDescent_of_schemePullback hcart hP hR hU hV (eqc hn) C Q
  exact markedTargetOverlap hY hX hP hR hW hB hS hU hV hH sm[f] M.toBase sm[u] sm[w] pY.onProduct
    sm[q] sm[p] sm[b] sm[e] eq ep sm[a] sm[a'] sm[g] sm[d] (eqc hl) (eqc hn) c (eqc hb)
    s act.smul s₀ b₂.smul (eqc pY.onProduct_snd.symm) (eqc pY.smul_hom)
    t v (eqc het) ht ht' (eqc hg) (eqc hd) (fun _ _ _ _ _ => hom_schemeFibre_eq _ _)
    A L C Q P' δ
    (dmCotangentTorusLinearization_hom_comp (G := T.X) (X := M) (Y := D) (f := M.toBase)
      (actX := act) (actY := b₂) pY hX hS hW hH L P' inferInstance)

seal groupSchemeActionProjectionPseudofunctor TauCeti.Stack.twoFiberProduct.snd
  dmStackDerivedPullback dmCotangentTorusLinearization in
/-- The cotangent comparison over a trivialization of an associated bundle
respects the projection and translation faces of the target action. -/
theorem associatedTargetMarkOfBundle {S : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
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
    ∃ t : StackInGroupoids.Hom (schemeStack R.left) W,
      t ≫ₛ actFst (G := T.X) M.toBase = schemeStackMap (fst T.X P).left ∧
      ∃ (before : Cell[a ≫ₛ p,t ≫ₛ s]) (after : Cell[a' ≫ₛ p,t ≫ₛ act.smul]),
      ((dmStackDerivedPullback a hP hR).mapIso J ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR).app K).hom ≫
        (dmStackDerivedPullback (X := W) (X' := schemeStack R.left) t hW hR).map δ.hom =
      (dmDerivedPullbackSquareOfTwoCell q a q a' c hY hP hP hR).hom.app (A.cotangentObject hY hB) ≫
        ((dmStackDerivedPullback a' hP hR).mapIso J ≪≫
          (dmDerivedPullbackSquareOfTwoCell p a' act.smul t after hX hP hW hR).app K).hom := by
  intro M D act P V R W H a a' w u p q s s₀ f e b b₂ pY hs
    hY hX hP hR hW hB hS hU hV hH eq ep c A L C Q P' z y K δ hz hy J
  obtain ⟨t,v,hf,hl,hn,_,hb,het,ht,ht',hg,hd,hcart⟩ := associatedTargetOverlapData T h hπ pY hs
  let := associatedTargetFlat T.X U
  refine ⟨t,hf,eqc ht,eqc ht',?_⟩
  exact associatedTargetMark T hcart pY t v hl hn hb het (eqc ht) (eqc ht') hg hd
    hY hX hP hR hW hB hS hU hV hH eq ep c A L C Q P'

end HodgeAtoms
