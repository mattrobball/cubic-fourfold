module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_cochain
import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
import TauCeti.Algebra.Homology.Adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicTopology Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "extF" => ComplexShape.embeddingDownNat.extendFunctor _
local notation "alt" => alternatingFaceMapComplex _
local notation "coch" => ComplexShape.up ℤ

private theorem bigJFixed_tower_complete {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (X : ShortComplex C) (Y : ShortComplex D)
    (hX : X.ShortExact) (F : C ⥤ D) [F.Additive] [F.IsLeftAdjoint]
    (a : F.obj X.X₁ ⟶ Y.X₁) (b : F.obj X.X₂ ⟶ Y.X₂)
    (h : F.map X.f ≫ b = a ≫ Y.f) :
    ∃ m : X.map F ⟶ Y, m.τ₁ = a ∧ m.τ₂ = b := by
  have := hX.epi_g
  have : Epi (X.map F).g := inferInstanceAs (Epi (F.map X.g))
  have ht := hX.exact.map_of_epi_of_preservesCokernel F hX.epi_g (by infer_instance)
  obtain ⟨c,hc⟩ := ht.desc' (b ≫ Y.g) (by
    change F.map X.f ≫ b ≫ Y.g = 0
    rw [← Category.assoc, h, Category.assoc, Y.zero, comp_zero])
  exact ⟨ShortComplex.homMk a b c h.symm hc.symm, rfl, rfl⟩

private theorem bigJFixed_tower_chain_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] (adj : F ⊣ G)
    {U V : SimplicialObject C} {U' V' : SimplicialObject D}
    (a : U ⟶ V) (b : U' ⟶ V') (k : U ⟶ U' ⋙ G) (l : V ⟶ V' ⋙ G)
    (h : a ≫ l = k ≫ Functor.whiskerRight b G) :
    let A := adj.whiskerRight SimplexCategoryᵒᵖ
    let n := fun (X : SimplicialObject C) (Y : SimplicialObject D) (r : X ⟶ Y ⋙ G) =>
      (HomologicalComplex.mapExtendCanonicalIso F ((alt).obj X) ComplexShape.embeddingDownNat).hom ≫
        (extF).map ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
          (alt).map ((A.homEquiv X Y).symm r))
    (F.mapHomologicalComplex coch).map ((extF).map ((alt).map a)) ≫ n V V' l =
      n U U' k ≫ (extF).map ((alt).map b) := by
  intro A n
  have hs := A.homEquiv_naturality_left_symm a (Y := V') l
  erw [h, A.homEquiv_naturality_right_symm k b] at hs
  let t := alternatingFaceMapComplexCompMapHomologicalComplexIso F
  have ht := t.hom.naturality a
  simp only [Functor.comp_map] at ht
  dsimp only [n]
  erw [HomologicalComplex.mapExtendCanonicalIso_naturality_assoc F ((alt).obj U)
    ComplexShape.embeddingDownNat ((alt).map a)]
  erw [Category.assoc, ← (ComplexShape.embeddingDownNat.extendFunctor D).map_comp
    ((F.mapHomologicalComplex _).map ((alternatingFaceMapComplex C).map a)), ← Functor.map_comp]
  congr 2
  erw [← Category.assoc, ht, Category.assoc, ← Functor.map_comp, ← hs,
    Functor.map_comp, Category.assoc]

private theorem bigJFixed_tower_rows {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
    {U V : SimplicialObject C} {U' V' : SimplicialObject D}
    (a : U ⟶ V) (b : U' ⟶ V') (k : U ⟶ U' ⋙ G) (l : V ⟶ V' ⋙ G)
    (h : a ≫ l = k ≫ Functor.whiskerRight b G) :
    let A := adj.whiskerRight SimplexCategoryᵒᵖ
    let n := fun (X : SimplicialObject C) (Y : SimplicialObject D) (r : X ⟶ Y ⋙ G) =>
      (HomologicalComplex.mapExtendCanonicalIso F ((alt).obj X) ComplexShape.embeddingDownNat).hom ≫
        (extF).map ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
          (alt).map ((A.homEquiv X Y).symm r))
    let f := (alternatingFaceMapComplex C ⋙ ComplexShape.embeddingDownNat.extendFunctor C).map a
    let g := (alternatingFaceMapComplex D ⋙ ComplexShape.embeddingDownNat.extendFunctor D).map b
    let X := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    let Y := ShortComplex.mk g (cokernel.π g) (cokernel.condition g)
    X.ShortExact → ∃ m : X.map (F.mapHomologicalComplex coch) ⟶ Y,
      m.τ₁ = n U U' k ∧ m.τ₂ = n V V' l := by
  intro A n f g X Y hx
  have : (F.mapHomologicalComplex coch).IsLeftAdjoint := (adj.mapHomologicalComplex coch).isLeftAdjoint
  exact bigJFixed_tower_complete X Y hx (F.mapHomologicalComplex coch) (n U U' k) (n V V' l)
    (bigJFixed_tower_chain_square adj a b k l h)

set_option quotPrecheck false
attribute [local instance] modulePullback_additive
local notation "dmap(" B "," f ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
    (PresheafCotangent.augmentedModuleMap f)

/-- A commuting square on the simplicial differentials gives a morphism of
the cotangent tower rows with the specified adjoint cochain maps. -/
theorem bigJFixed_tower_ses {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S) :
    let W := towerStages u.hom v.hom
    let W' := towerStages u'.hom v'.hom
    let H :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let H' :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let U := (towerStages u.hom v.hom ⋙ towerLeftAug u.hom v.hom ⋙ PresheafCotangent.augmentedDifferentials (u.hom ≫ v.hom)) ⋙ H
    let U' := (towerStages u'.hom v'.hom ⋙ towerLeftAug u'.hom v'.hom ⋙ PresheafCotangent.augmentedDifferentials (u'.hom ≫ v'.hom)) ⋙ H'
    let V := (towerStages u.hom v.hom ⋙ towerRightAug u.hom v.hom ⋙ PresheafCotangent.augmentedDifferentials (u.hom ≫ v.hom)) ⋙ H
    let V' := (towerStages u'.hom v'.hom ⋙ towerRightAug u'.hom v'.hom ⋙ PresheafCotangent.augmentedDifferentials (u'.hom ≫ v'.hom)) ⋙ H'
    ∀ (k : U ⟶ U' ⋙ moduleDirectImage g) (l : V ⟶ V' ⋙ moduleDirectImage g),
      (∀ n, dmap(R,(towerAugMap u.hom v.hom).app (W.obj n)) ≫ l.app n =
        k.app n ≫ (moduleDirectImage g).map
          dmap(S,(towerAugMap u'.hom v'.hom).app (W'.obj n))) →
    let F := modulePullback R S g
    let adj := (modulePullbackDirectImageAdjunction R S g).whiskerRight SimplexCategoryᵒᵖ
    let n := fun (X : SimplicialObject (SheafOfModules.{w} (ringCatSheaf R)))
        (Y : SimplicialObject (SheafOfModules.{w} (ringCatSheaf S))) (r : X ⟶ Y ⋙ moduleDirectImage g) =>
      (HomologicalComplex.mapExtendCanonicalIso F ((alt).obj X) ComplexShape.embeddingDownNat).hom ≫
        (extF).map ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
          (alt).map ((adj.homEquiv X Y).symm r))
    ∃ m : (cotangentTowerRow u v).map (F.mapHomologicalComplex coch) ⟶ cotangentTowerRow u' v',
      m.τ₁ = n U U' k ∧ m.τ₂ = n V V' l := by
  intro W W' H H' U U' V V' k l h F adj n
  let a : U ⟶ V := Functor.whiskerRight (towerDifferentialsMap u.hom v.hom) H
  let b : U' ⟶ V' := Functor.whiskerRight (towerDifferentialsMap u'.hom v'.hom) H'
  have sq : a ≫ l = k ≫ Functor.whiskerRight b (moduleDirectImage g) := by
    apply NatTrans.ext
    funext i
    exact h i
  have : (moduleDirectImage g).IsRightAdjoint :=
    (modulePullbackDirectImageAdjunction R S g).isRightAdjoint
  have : (moduleDirectImage g).Additive := Functor.additive_of_preserves_binary_products _
  exact bigJFixed_tower_rows (modulePullbackDirectImageAdjunction R S g) a b k l sq
    (cotangentTowerRow_shortExact u v)

set_option backward.isDefEq.respectTransparency false in
/-- The map on the cokernel agrees with the ordinary cochain map after
third-term comparison, provided the generator square commutes simplicially. -/
theorem bigJFixed_third_chain {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S) :
    let H :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let H' :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let V := (towerStages u.hom v.hom ⋙ towerRightAug u.hom v.hom ⋙ PresheafCotangent.augmentedDifferentials (u.hom ≫ v.hom)) ⋙ H
    let V' := (towerStages u'.hom v'.hom ⋙ towerRightAug u'.hom v'.hom ⋙ PresheafCotangent.augmentedDifferentials (u'.hom ≫ v'.hom)) ⋙ H'

    let Z := cotangentSimplicialModuleOfSheafMap v
    let Z' := cotangentSimplicialModuleOfSheafMap v'
    ∀ (l : V ⟶ V' ⋙ moduleDirectImage g) (k : Z ⟶ Z' ⋙ moduleDirectImage g)
      (w : V ⟶ Z) (w' : V' ⟶ Z')
      (r : (cotangentTowerRow u v).X₃ ⟶ cotangentCochainComplexOfSheafMap v)
      (r' : (cotangentTowerRow u' v').X₃ ⟶ cotangentCochainComplexOfSheafMap v'),
      (cotangentTowerRow u v).g ≫ r = (extF).map ((alt).map w) →
      (cotangentTowerRow u' v').g ≫ r' = (extF).map ((alt).map w') →
      (∀ i, w.app i ≫ k.app i = l.app i ≫ (moduleDirectImage g).map (w'.app i)) →
    let F := modulePullback R S g
    let adj := (modulePullbackDirectImageAdjunction R S g).whiskerRight SimplexCategoryᵒᵖ
    let n := fun (X : SimplicialObject (SheafOfModules.{w} (ringCatSheaf R)))
        (Y : SimplicialObject (SheafOfModules.{w} (ringCatSheaf S))) (r : X ⟶ Y ⋙ moduleDirectImage g) =>
      (HomologicalComplex.mapExtendCanonicalIso F ((alt).obj X) ComplexShape.embeddingDownNat).hom ≫
        (extF).map ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.app X ≫
          (alt).map ((adj.homEquiv X Y).symm r))
    ∀ m : (cotangentTowerRow u v).map (F.mapHomologicalComplex coch) ⟶ cotangentTowerRow u' v',
      m.τ₂ = n V V' l →
      m.τ₃ ≫ r' = (F.mapHomologicalComplex coch).map r ≫ n Z Z' k := by
  intro H H' V V' Z Z' l k w w' r r' hr hr' h F adj n m hm
  have sq : w ≫ k = l ≫ Functor.whiskerRight w' (moduleDirectImage g) :=
    NatTrans.ext (funext h)
  have eq := bigJFixed_tower_chain_square (modulePullbackDirectImageAdjunction R S g) w w' l k sq
  let T := F.mapHomologicalComplex coch
  let X := cotangentTowerRow u v
  have : (moduleDirectImage g).IsRightAdjoint :=
    (modulePullbackDirectImageAdjunction R S g).isRightAdjoint
  have : (moduleDirectImage g).Additive := Functor.additive_of_preserves_binary_products _
  have : T.IsLeftAdjoint :=
    ((modulePullbackDirectImageAdjunction R S g).mapHomologicalComplex coch).isLeftAdjoint
  have : Epi X.g := (cotangentTowerRow_shortExact u v).epi_g
  have c : T.map X.g ≫ m.τ₃ = m.τ₂ ≫ (cotangentTowerRow u' v').g := m.comm₂₃.symm
  apply (cancel_epi (T.map X.g)).mp
  rw [← Category.assoc, c, Category.assoc, hr', hm, ← Category.assoc, ← T.map_comp, hr]
  exact eq.symm

end HodgeAtoms.Stack
