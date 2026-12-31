module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedEvaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedTwoTermTranspose

public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on both vertices of a two-term presentation induces
the derived dual square for any pair of maps realized by evaluation. -/
theorem derivedTwoTermTranspose_eq
    (O : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : modulePullback R S f ≅ O)
    (a : Arrow (SheafOfModules.{w} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj a).X i))
    (b : Arrow (SheafOfModules.{w} (ringCatSheaf S)))
    (hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj b).X i))
    (s : (Sheaf.modulePullback R S f).mapArrow.obj a ⟶ b)
    (t : Arrow.mk ((MonoidalClosed.pre b.hom).app (SheafOfModules.unit (ringCatSheaf S))) ⟶
      (Sheaf.modulePullback R S f).mapArrow.obj
        (Arrow.mk ((MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R))))) :
    letI : (Sheaf.modulePullback R S f).Monoidal := Sheaf.modulePullbackMonoidal R S f
    let F := Sheaf.modulePullback R S f
    let D := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0
    let P := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)
    t.left ≫ monoidalInternalDualComparison F a.right = (pre s.right).app (𝟙_ _) →
    t.right ≫ monoidalInternalDualComparison F a.left = (pre s.left).app (𝟙_ _) →
    let A := Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf R)))
    let B := Arrow.mk ((pre b.hom).app (SheafOfModules.unit (ringCatSheaf S)))
    let X := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj a
    let X₀ := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj A
    let Z := P.obj b
    let Z₀ := D.obj B
    let γ := (sheafCochainDualArrowIso R a hP).inv
    let γ' := (sheafCochainDualArrowIso S b hZ).inv
    let _w := D.map t ≫ (cochainDoubleFunctorMapComplexIso F 0).hom.app A
    let q := (cochainDoubleFunctorMapComplexIso F (-1)).inv.app a ≫ P.map s
    let E := totalLeftPullback_exactIso R S f O e
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : (ringedToposTotalLeftPullback R S f).Monoidal :=
      (pullback_symmetric_monoidal R S f).toMonoidal
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S f
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z) (b : L.obj Y ⟶ Y'),
      L.map y ≫ c.app X ≫ Q'.map q = b ≫ y' →
      ∀ (t₀ : B ⟶ O.mapArrow.obj A),
        t.left ≫ e.hom.app A.left = t₀.left →
        t.right ≫ e.hom.app A.right = t₀.right →
      let u := Q'.map (D.map t₀) ≫
        (derivedTwoTermRestrictionIso O 0 (Iso.refl (O.mapArrow.obj A))).hom
      ∀ (g : Q.obj X₀ ⟶ (internalHom.flip.obj (𝟙_ _)).obj (op Y))
        (g' : Q'.obj Z₀ ⟶ (internalHom.flip.obj (𝟙_ _)).obj (op Y')),
      g = Q.map γ ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _) →
      g' = Q'.map γ' ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _) →
      u ≫ O.mapDerivedCategory.map g ≫ E.inv.app _ ≫ monoidalInternalDualComparison L Y =
        g' ≫ (pre b).app (𝟙_ _) := by
  intro F D P hl hr A B X X₀ Z Z₀ γ γ' _w q E L Q Q' c Y Y' y y' k hk t₀ h₀ h₁ u g g' hg hg'
  subst g g'
  exact derivedTwoTermTranspose R S f O e a hP b hZ s t hl hr y y' k hk t₀ h₀ h₁

end HodgeAtoms.Stack


set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)


namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
  [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]

set_option backward.isDefEq.respectTransparency false in
/-- After precomposition with the conormal map, the signed dual comparison
is evaluation via the canonical signed dual arrow isomorphism. -/
theorem isSignedTwoTermDualMap_evalPre {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero
      (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)).X i)) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vU).map d))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((pre (Arrow.mk d).hom).app (SheafOfModules.unit (ringCatSheaf (T.over V)))))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj Pet))),
      isSignedTwoTermDualMap U V R T vU d θ →
        ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vU d,
          let y := (Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
            DerivedCategory.Q.map Ξ.counitChain
          ∀ {X : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))}
            (m : X ⟶ DerivedCategory.Q.obj Pet),
          θ ≫ Dslice.map m.op =
            DerivedCategory.Q.map (sheafCochainDualArrowIso (T.over V) (Arrow.mk d) hP).inv ≫
            derivedDualEvaluation (T.over V) Pfl ≫
              (pre ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).map m ≫ y)).app (𝟙_ _) := by
  intro RHom Dslice Pet Pfl θ hθ
  exact isSignedTwoTermDualMap_evaluation U V R T vU d hP θ hθ

end HodgeAtoms.Stack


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
/-- The transpose of a comparison of conormal arrows commutes with
the signed dual maps when the two counit composites commute. -/
theorem signedDual_transpose
    (f : RingedToposMorphism (T.over V) (T.over V'))
    [(modulePullback (T.over V) (T.over V') f).Additive]
    (O : Fl(V) ⥤ Fl(V')) [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : modulePullback (T.over V) (T.over V') f ≅ O)
    {M G : Fl(V)} {M' G' : Fl(V')} (d : M ⟶ G) (d' : M' ⟶ G') :
    let a := Arrow.mk d
    let b := Arrow.mk d'
    let F := modulePullback (T.over V) (T.over V') f
    letI : F.Monoidal := modulePullbackMonoidal _ _ f
    let A := Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf (T.over V))))
    let B := Arrow.mk ((pre b.hom).app (SheafOfModules.unit (ringCatSheaf (T.over V'))))
    ∀ (s : F.mapArrow.obj a ⟶ b) (t : B ⟶ F.mapArrow.obj A) (t₀ : B ⟶ O.mapArrow.obj A),
    t.left ≫ monoidalInternalDualComparison F a.right = (pre s.right).app (𝟙_ _) →
    t.right ≫ monoidalInternalDualComparison F a.left = (pre s.left).app (𝟙_ _) →
    t.left ≫ e.hom.app A.left = t₀.left →
    t.right ≫ e.hom.app A.right = t₀.right →
    let X := (cochainDoubleFunctor Fl(V) (-1)).obj a
    let q := (cochainDoubleFunctorMapComplexIso F (-1)).inv.app a ≫ (cochainDoubleFunctor Fl(V') (-1)).map s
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
    ∀ (k : L.obj (N₁.obj Y₁) ⟶ N₂.obj Y₂),
    (∀ (m : TwoTermDualData (R.over U) (T.over V) v₁ d)
       (n : TwoTermDualData (R.over U') (T.over V') v₂ d'),
      let y := N₁.map c₁ ≫ (ringedToposPullbackCochainComparison _ _ v₁).app P₁ ≫ Q(V).map m.counitChain
      let z := N₂.map c₂ ≫ (ringedToposPullbackCochainComparison _ _ v₂).app P₂ ≫ Q(V').map n.counitChain
      L.map y ≫ (ringedToposPullbackCochainComparison _ _ f).app X ≫ Q(V').map q = k ≫ z) →
    let u := Q(V').map ((cochainDoubleFunctor Fl(V') 0).map t₀) ≫
      (derivedTwoTermRestrictionIso O 0 (Iso.refl (O.mapArrow.obj A))).hom
    u ≫ O.mapDerivedCategory.map (θ₁ ≫ D₁.map c₁.op) ≫
      E.inv.app _ ≫ monoidalInternalDualComparison L (N₁.obj Y₁) =
      (θ₂ ≫ D₂.map c₂.op) ≫ (pre k).app (𝟙_ _) := by
  refine fun s t t₀ hl hr ht ht' Y₁ c₁ θ₁ h₁ Y₂ c₂ θ₂ h₂ k h => ?_
  let a := Arrow.mk d
  let b := Arrow.mk d'
  let X := (cochainDoubleFunctor Fl(V) (-1)).obj a
  let Z := (cochainDoubleFunctor Fl(V') (-1)).obj b
  have hX : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (X.X i) :=
    fun i hi hi' => HomologicalComplex.isZero_double_X a.hom
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i hi hi'
  have hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (Z.X i) :=
    fun i hi hi' => HomologicalComplex.isZero_double_X b.hom
      (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) i hi hi'
  refine (isSignedTwoTermDualMap_evalPre U V R T v₁ d hX θ₁ h₁).elim fun m hm => ?_
  refine (isSignedTwoTermDualMap_evalPre U' V' R T v₂ d' hZ θ₂ h₂).elim fun n hn => ?_
  have hc := h m n
  have hm' := hm c₁
  have hn' := hn c₂
  with_reducible refine derivedTwoTermTranspose_eq (T.over V) (T.over V') f O e a hX b hZ s t hl hr _ _ k hc t₀ ht ht' _ _ ?_ ?_
  · exact hm'
  · exact hn'

end HodgeAtoms.Stack
