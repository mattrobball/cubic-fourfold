module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalForward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedTranspose
public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)


namespace HodgeAtoms.Stack

universe w


open CategoryTheory.Limits CategoryTheory.Sheaf
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U U' : C) (V V' : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(J.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (v₁ : RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
  [(modulePullback (R.over U) (T.over V) v₁).Additive]
  [HasWeakSheafify (J.over U') AddCommGrpCat.{w}] [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V') AddCommGrpCat.{w}] [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
  (v₂ : RingedToposMorphism (R.over U') (T.over V'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U')))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V')))]
  [(modulePullback (R.over U') (T.over V') v₂).Additive]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Fl(" q ")" => SheafOfModules.{w} (ringCatSheaf (T.over q))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Et(" q ")" => SheafOfModules.{w} (ringCatSheaf (R.over q))
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q(" q ")" => (DerivedCategory.Q (C := Fl(q)))

set_option cleanup.letToHave false in
/-- An étale conormal square induces a commutative square on the signed
duals after restriction to the smaller flat site. -/
theorem signedDual_conormal_forward
    (r : RingedToposMorphism (R.over U) (R.over U'))
    [(modulePullback (R.over U) (R.over U') r).Additive]
    (P : Et(U) ⥤ Et(U')) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (bE : modulePullback (R.over U) (R.over U') r ≅ P)
    (f : RingedToposMorphism (T.over V) (T.over V'))
    [(modulePullback (T.over V) (T.over V') f).Additive]
    (O : Fl(V) ⥤ Fl(V')) [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : modulePullback (T.over V) (T.over V') f ≅ O)
    (sq : RingedToposMorphism.Iso (r.comp v₂) (v₁.comp f))
    (H : O ⋙ moduleDirectImage v₂ ≅ moduleDirectImage v₁ ⋙ P)
    (hH : ∀ M : Fl(V),
      (modulePullback (R.over U') (T.over V') v₂).map (H.inv.app M) ≫
          (modulePullbackDirectImageCounit _ _ v₂).app (O.obj M) =
        (modulePullback (R.over U') (T.over V') v₂).map (bE.inv.app ((moduleDirectImage v₁).obj M)) ≫
          ((modulePullbackCompIso r v₂).inv.app ((moduleDirectImage v₁).obj M) ≫
            (modulePullbackTwoIso sq).hom.app ((moduleDirectImage v₁).obj M) ≫
              (modulePullbackCompIso v₁ f).hom.app ((moduleDirectImage v₁).obj M)) ≫
            e.hom.app ((modulePullback _ _ v₁).obj ((moduleDirectImage v₁).obj M)) ≫
              O.map ((modulePullbackDirectImageCounit _ _ v₁).app M))
    {M G : Fl(V)} {M' G' : Fl(V')} (d : M ⟶ G) (d' : M' ⟶ G')
    (s : O.mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (β : P.mapArrow.obj (Arrow.mk ((moduleDirectImage v₁).map d)) ⟶
      Arrow.mk ((moduleDirectImage v₂).map d'))
    (hl : β.left = H.inv.app M ≫ (moduleDirectImage v₂).map s.left)
    (hr : β.right = H.inv.app G ≫ (moduleDirectImage v₂).map s.right) :
    let a := Arrow.mk d
    let b := Arrow.mk d'
    let F := modulePullback (T.over V) (T.over V') f
    letI : F.Monoidal := modulePullbackMonoidal _ _ f
    let A := Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf (T.over V))))
    let B := Arrow.mk ((pre b.hom).app (SheafOfModules.unit (ringCatSheaf (T.over V'))))
    ∀ (t₀ : B ⟶ O.mapArrow.obj A),
    (t₀.left ≫ e.inv.app A.left) ≫ monoidalInternalDualComparison F a.right =
      (pre (e.hom.app G ≫ s.right)).app (𝟙_ _) →
    (t₀.right ≫ e.inv.app A.right) ≫ monoidalInternalDualComparison F a.left =
      (pre (e.hom.app M ≫ s.left)).app (𝟙_ _) →
    let E := totalLeftPullback_exactIso _ _ f O e
    let L := ringedToposTotalLeftPullback _ _ f
    letI := derived_monoidal_structure (T.over V)
    letI := derived_monoidal_structure (T.over V')
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    letI := (derivedSheafMonoidalClosed (T.over V')).some
    letI : L.Monoidal := (pullback_symmetric_monoidal _ _ f).toMonoidal
    let N₁ := ringedToposTotalLeftPullback (R.over U) (T.over V) v₁
    let D₁ := N₁.op ⋙ (internalHom.flip.obj (𝟙_ _))
    let P₁ := (cochainDoubleFunctor Et(U) (-1)).obj (Arrow.mk ((moduleDirectImage v₁).map d))
    ∀ (Y₁ : DerivedCategory.{w} Et(U)) (c₁ : Y₁ ⟶ DerivedCategory.Q.obj P₁)
      (θ₁ : Q(V).obj ((cochainDoubleFunctor Fl(V) 0).obj A) ⟶ D₁.obj (op (DerivedCategory.Q.obj P₁))),
    isSignedTwoTermDualMap U V R T v₁ d θ₁ →
    let N₂ := ringedToposTotalLeftPullback (R.over U') (T.over V') v₂
    let D₂ := N₂.op ⋙ (internalHom.flip.obj (𝟙_ _))
    let P₂ := (cochainDoubleFunctor Et(U') (-1)).obj (Arrow.mk ((moduleDirectImage v₂).map d'))
    ∀ (Y₂ : DerivedCategory.{w} Et(U')) (c₂ : Y₂ ⟶ DerivedCategory.Q.obj P₂)
      (θ₂ : Q(V').obj ((cochainDoubleFunctor Fl(V') 0).obj B) ⟶ D₂.obj (op (DerivedCategory.Q.obj P₂))),
    isSignedTwoTermDualMap U' V' R T v₂ d' θ₂ →
    ∀ (δ : P.mapDerivedCategory.obj Y₁ ≅ Y₂),
    let z := (derivedTwoTermRestrictionIso P (-1)
      (a := Arrow.mk ((moduleDirectImage v₁).map d)) (Iso.refl _)).inv ≫
      (cochainDoubleFunctor Et(U') (-1) ⋙ DerivedCategory.Q).map β
    P.mapDerivedCategory.map c₁ ≫ z = δ.hom ≫ c₂ →
    let k := (ringedToposDerivedPullbackSquareIso r f v₁ v₂ sq).hom.app Y₁ ≫
      N₂.map ((totalLeftPullback_exactIso _ _ r P bE).hom.app Y₁ ≫ δ.hom)
    let u := Q(V').map ((cochainDoubleFunctor Fl(V') 0).map t₀) ≫
      (derivedTwoTermRestrictionIso O 0 (Iso.refl (O.mapArrow.obj A))).hom
    u ≫ O.mapDerivedCategory.map (θ₁ ≫ D₁.map c₁.op) ≫
      E.inv.app _ ≫ monoidalInternalDualComparison L (N₁.obj Y₁) =
      (θ₂ ≫ D₂.map c₂.op) ≫ (pre k).app (𝟙_ _) := by
  refine fun t₀ ht₁ ht₂ Y₁ c₁ θ₁ h₁ Y₂ c₂ θ₂ h₂ δ hc => ?_
  let σ : (modulePullback _ _ f).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d' :=
    Arrow.homMk (e.hom.app M ≫ s.left) (e.hom.app G ≫ s.right) (by
      have h : s.left ≫ d' = O.map d ≫ s.right := s.w
      change (_ ≫ _) ≫ d' = (modulePullback _ _ f).map d ≫ _ ≫ _
      rw [Category.assoc, h, ← Category.assoc, ← e.hom.naturality, Category.assoc])
  let A := Arrow.mk ((pre (Arrow.mk d).hom).app (SheafOfModules.unit (ringCatSheaf (T.over V))))
  let B := Arrow.mk ((pre (Arrow.mk d').hom).app (SheafOfModules.unit (ringCatSheaf (T.over V'))))
  let τ : B ⟶ (modulePullback _ _ f).mapArrow.obj A :=
    Arrow.homMk (t₀.left ≫ e.inv.app A.left) (t₀.right ≫ e.inv.app A.right) (by
      have h : t₀.left ≫ O.map A.hom = B.hom ≫ t₀.right := t₀.w
      change (_ ≫ _) ≫ (modulePullback _ _ f).map A.hom = B.hom ≫ _ ≫ _
      rw [Category.assoc, ← e.inv.naturality, ← Category.assoc, h, Category.assoc])
  have hp := signedDual_transpose U U' V V' R T v₁ v₂ f O e d d' σ τ t₀
  have ht : τ.left ≫ e.hom.app A.left = t₀.left := by
    change (_ ≫ e.inv.app _) ≫ _ = _
    rw [Category.assoc, e.inv_hom_id_app, Category.comp_id]
  have ht' : τ.right ≫ e.hom.app A.right = t₀.right := by
    change (_ ≫ e.inv.app _) ≫ _ = _
    rw [Category.assoc, e.inv_hom_id_app, Category.comp_id]
  refine hp ht₁ ht₂ ht ht' Y₁ c₁ θ₁ h₁ Y₂ c₂ θ₂ h₂ _ ?_
  intro m n
  exact ringedSquare_conormal_forward r f v₁ v₂ sq P bE e H hH d d' m n s β σ hl hr
    rfl rfl c₁ c₂ δ hc

end HodgeAtoms.Stack
