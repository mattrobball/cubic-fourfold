module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.simplicial_factor
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}
open PresheafCotangent PresheafPolynomial


/-- The canonical comparison of the underlying sheaf of a module direct
image with the geometric direct image leaves the represented section unchanged. -/
theorem moduleDirectImage_comp_underlying_apply
    {E : Type w} [SmallCategory E] {K : GrothendieckTopology E}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf K CommRingCat.{w}} (g : RingedToposMorphism B R)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (V : Dᵒᵖ)
    (x : ((moduleDirectImage g).obj M).val.obj V) :
    ((eqToIso (moduleDirectImage_comp_underlying g)).hom.app M).hom.app V x = x := by
  rfl

/-- The given section functions arise from a natural identification of the
underlying sheaves and are linear for restriction of scalars. -/
def IsLinearSectionIdentification (b : B ⟶ C)
    (G : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B))
    (e : G ⋙ (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w}))) : Prop :=
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map b ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
    ∀ M, ∃ m : G.obj M ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
        ∀ V (x : (G.obj M).val.obj V), (m.val.app V).hom x = (e.hom.app M).hom.app V x

/-- The direct image of a ring map identifies with the identity on underlying
sections, with linearity for the induced scalar action. -/
theorem ringMap_directImage_sections (b : B ⟶ C) :
    let g := ringedToposMorphismOfRingMap b
    let G := moduleDirectImage g
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∃ e : G ⋙ flatB ≅ flatC,
      (∀ M V (x : (G.obj M).val.obj V) (y : M.val.obj V),
        (e.hom.app M).hom.app V x = y → x = y) ∧
      IsLinearSectionIdentification b G e := by
  intro g G flatB flatC
  have h : G ⋙ flatB = flatC := rfl
  refine ⟨eqToIso h, fun _ _ _ _ h => h, ?_⟩
  unfold IsLinearSectionIdentification
  intro ψ M
  obtain ⟨m, hm⟩ := moduleDirectImage_sectionIso_restrict b g (Iso.refl _) (ringMap_adjMap_app b) M
  exact ⟨m, fun V x => (hm V x).trans rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of the simplicial differential module is the change
of augmentation of the same polynomial resolution, with the canonical
formula on all differential generators. -/
theorem ringMap_simplicial_raw (a : A ⟶ B) (b : B ⟶ C)
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    {G : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)}
    (adj : F ⊣ G) :
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ augmentedDifferentials (a.hom ≫ b.hom)) ⋙ Sh
    ∀ (e : G ⋙ (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w}))),
      IsLinearSectionIdentification b G e →
    ∃ κ : P ⟶ Q ⋙ G, IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ) ∧
      ∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
        let i := op (SimplexCategory.mk n)
        (e.hom.app (Q.obj i)).hom.app (op V)
          ((κ.app i).val.app (op V) (cotangentSheafGenerator a n V x)) =
        (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) := by
  intro S Sh η P Q e h
  exact exists_ringMapSimplicialIso a b adj e h

set_option backward.isDefEq.respectTransparency false in
/-- The change of augmentation identifies the adjoint of the simplicial
pullback along the given ring map, with identity on generators. -/
theorem ringMap_simplicial_fixed (a : A ⟶ B) (b : B ⟶ C)
    :
    let g := ringedToposMorphismOfRingMap b
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    let S := presheafCotangentAugmentedStages a.hom ⋙ Over.map f
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ F) ⋙ Sh
    let G := moduleDirectImage g
    ∀ {L : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)} (adj : L ⊣ G),
      ∃ κ : P ⟶ Q ⋙ G, IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ) ∧
        ∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
          let i := op (SimplexCategory.mk n)
          (κ.app i).val.app (op V) (cotangentSheafGenerator a n V x) =
            ((η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x)) := by
  intro g f S F Sh η P Q G L adj
  obtain ⟨σ, hs, h⟩ := ringMap_directImage_sections b
  have hraw := ringMap_simplicial_raw (G := G) (F := L) a b adj σ
  have hval := hraw h
  let κ := hval.choose
  have hi := hval.choose_spec.1
  have hk := hval.choose_spec.2
  refine ⟨κ, hi, ?_⟩
  intro n V x i
  exact hs (Q.obj i) (op V) _ _ (hk n V x)

set_option backward.isDefEq.respectTransparency false in
/-- For the fixed-site ringed pullback, one and the same comparison has
invertible transpose, gives the chosen transfer, and fixes generators. -/
theorem exists_ringMapTransferIso (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let d := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    let S := presheafCotangentAugmentedStages a.hom ⋙ Over.map f
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ F) ⋙ Sh
    let G := moduleDirectImage g
    ∀ {L : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)} (adj : L ⊣ G),
    ∀ (comm : (ringedInverseImage g.geometric).map a ≫ g.structureMap = d ≫ (a ≫ b))
      (j : S ⟶ T),
      (∀ m, (j.app m).left = ((resolution A.obj).map f).left.app m) →
      ∃ κ : P ⟶ Q ⋙ G, IsIso (((adj.whiskerRight _).homEquiv P Q).symm κ) ∧
        (ringedToposCotangentSimplicialMap_exists a (a ≫ b) g d comm).choose =
          κ ≫ Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight j F) Sh) G ∧
        ∀ (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)),
          let i := op (SimplexCategory.mk n)
          (κ.app i).val.app (op V) (cotangentSheafGenerator a n V x) =
            (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) := by
  intro g d f S T F Sh η P Q G L adj comm j hj
  obtain ⟨κ, hi, hk⟩ := ringMap_simplicial_fixed a b adj
  have hv (n : ℕ) (V : D) (x : (S.obj (op (SimplexCategory.mk n))).left.right.obj (op V)) :
      let i := op (SimplexCategory.mk n)
      (κ.app i).val.app (op V) (cotangentSheafGenerator a n V x) =
        (η.app (augmentedModule (S.obj i))).app (op V) (generator (S.obj i) (op V) x) := by
    intro i
    exact hk n V x
  exact ⟨κ, hi, ringMap_simplicial_factor a b comm j κ hj hv, hv⟩
end HodgeAtoms.Stack
