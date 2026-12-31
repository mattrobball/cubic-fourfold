module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_unit_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_counit_app.api

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Let `L ⊣ G` be an adjunction and `R'` a functor agreeing with `G` on objects. If `η` and `ε` are
the unit and counit transported along these object equalities, and `ε` is natural, then `η` and
`ε` satisfy both triangle identities for `L` and `R'`. -/
theorem adjunction_triangles_of_objEq {A : Type*} {B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {G R' : B ⥤ A} (adj : L ⊣ G) (h : ∀ N, G.obj N = R'.obj N)
    (η : ∀ M, M ⟶ R'.obj (L.obj M)) (ε : ∀ N, L.obj (R'.obj N) ⟶ N)
    (hη : ∀ M, η M = adj.unit.app M ≫ eqToHom (h (L.obj M)))
    (hε : ∀ N, ε N = L.map (eqToHom (h N).symm) ≫ adj.counit.app N)
    (natε : ∀ {M N : B} (f : M ⟶ N), L.map (R'.map f) ≫ ε N = ε M ≫ f) :
    (∀ M, L.map (η M) ≫ ε (L.obj M) = 𝟙 _) ∧
      (∀ N, η (R'.obj N) ≫ R'.map (ε N) = 𝟙 _) := by
  have cancel : ∀ N, L.map (eqToHom (h N)) ≫ ε N = adj.counit.app N := by
    intro N
    rw [hε, ← Category.assoc, ← L.map_comp, eqToHom_trans, eqToHom_refl, L.map_id,
      Category.id_comp]
  have key : ∀ {X Y : B} (f : X ⟶ Y),
      eqToHom (h X) ≫ R'.map f = G.map f ≫ eqToHom (h Y) := by
    intro X Y f
    have hinj : eqToHom (h X) ≫ R'.map f ≫ eqToHom (h Y).symm = G.map f := by
      apply (adj.homEquiv _ _).symm.injective
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      rw [← hε Y, natε f, ← Category.assoc, cancel X]
      exact (adj.counit.naturality f).symm
    rw [← hinj]
    simp
  constructor
  · intro M
    rw [hη, L.map_comp, Category.assoc, cancel]
    exact adj.left_triangle_components M
  · intro N
    rw [hη, Category.assoc, key (ε N), hε N, G.map_comp, Category.assoc,
      ← Category.assoc (adj.unit.app _), ← Functor.comp_map L G (eqToHom (h N).symm)]
    have hu := adj.unit.naturality (eqToHom (h N).symm)
    simp only [Functor.id_map] at hu
    rw [← hu, Category.assoc, ← Category.assoc (adj.unit.app _),
      adj.right_triangle_components N]
    simp

/-- If a unit and counit for `L` and `R'` have components `ηa` and `εa` satisfying the two triangle
identities, then they satisfy the two triangle identities as natural transformations. -/
theorem adjunction_triangles_of_components {A : Type*} {B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R' : B ⥤ A} (η : 𝟭 A ⟶ L ⋙ R') (ε : R' ⋙ L ⟶ 𝟭 B)
    (ηa : ∀ M, M ⟶ R'.obj (L.obj M)) (εa : ∀ N, L.obj (R'.obj N) ⟶ N)
    (hη : ∀ M, η.app M = ηa M) (hε : ∀ N, ε.app N = εa N)
    (hl : ∀ M, L.map (ηa M) ≫ εa (L.obj M) = 𝟙 _)
    (hr : ∀ N, ηa (R'.obj N) ≫ R'.map (εa N) = 𝟙 _) :
    (Functor.whiskerRight η L ≫ (Functor.associator L R' L).hom ≫ Functor.whiskerLeft L ε =
      𝟙 (𝟭 _ ⋙ L)) ∧
    (Functor.whiskerLeft R' η ≫ (Functor.associator R' L R').inv ≫ Functor.whiskerRight ε R' =
      𝟙 (R' ⋙ 𝟭 _)) := by
  constructor
  · ext M
    simpa [hη, hε] using hl M
  · ext N
    simpa [hη, hε] using hr N

section Components

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  moduleDirectImage moduleInverseImage

/-- The composite adjunction of a ringed-topos morphism, with left adjoint `modulePullback R S φ`. -/
noncomputable def modulePullbackCompAdjunction
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    modulePullback R S φ ⊣
      (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
        moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }) :=
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
  letI : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  (moduleInverseImageDirectImageAdjunction φ).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))

/-- The transported unit is the composite unit followed by the object identification. -/
theorem modulePullbackDirectImageUnitApp_eq
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    modulePullbackDirectImageUnitApp R S φ M =
      (modulePullbackCompAdjunction R S φ).unit.app M ≫
        eqToHom (modulePullbackDirectImageComparisonObj φ ((modulePullback R S φ).obj M)) :=
  rfl

/-- The transported counit is the inverse object identification followed by the composite counit. -/
theorem modulePullbackDirectImageCounitApp_eq
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf S)) :
    modulePullbackDirectImageCounitApp R S φ N =
      (modulePullback R S φ).map (eqToHom (modulePullbackDirectImageComparisonObj φ N).symm) ≫
        (modulePullbackCompAdjunction R S φ).counit.app N := by
  rw [modulePullbackDirectImageCounitApp_def]
  rfl


end Components

end CategoryTheory.Sheaf
