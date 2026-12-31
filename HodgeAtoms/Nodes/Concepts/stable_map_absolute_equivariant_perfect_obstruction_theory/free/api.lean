module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.resolution.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.differentials.api
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import all HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

public section
open CategoryTheory
namespace HodgeAtoms.Stack
universe v u w z t s
set_option backward.isDefEq.respectTransparency false

/-- A natural coalgebra on the underlying generators lifts the comparison
of free resolutions through the free-forgetful adjunction. -/
theorem adjunctionResolutionComparisonWithIso {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] {E : Type t} [Category.{s} E]
    {P : E ⥤ C} {U : C ⥤ E} (A : P ⊣ U) (H : Comonad D) (F : D ⥤ C)
    (k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)))
    (kn : ∀ {Y Z} (b : Y ⟶ Z), U.map (F.map b) ≫ k Z = k Y ≫ U.map (F.map (H.map b)))
    (ke : ∀ Y, k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _)
    (kd : ∀ Y, k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)))
    (Y : D) :
    ∃ r : A.toComonad.simplicialResolution.obj (F.obj Y) ⟶ H.simplicialResolution.obj Y ⋙ F,
      ((∀ Z, IsIso ((A.homEquiv _ _).symm (k Z))) → IsIso r) ∧
      ∀ n, (A.toComonad.simplicialResolutionAugmentation (F.obj Y)).app n =
        r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
  let L {X : C} {B : D} (f : X ⟶ F.obj B) : P.obj (U.obj X) ⟶ F.obj (H.obj B) :=
    (A.homEquiv _ _).symm (U.map f ≫ k B)
  have hl {X B} (f : X ⟶ F.obj B) :
      (A.homEquiv _ _) (L f) = U.map f ≫ k B := Equiv.apply_symm_apply _ _
  have hn {X X' B B'} (f : X ⟶ F.obj B) (g : X' ⟶ F.obj B')
      (a : X ⟶ X') (b : B ⟶ B') (h : a ≫ g = f ≫ F.map b) :
      P.map (U.map a) ≫ L g = L f ≫ F.map (H.map b) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_left, A.homEquiv_naturality_right, hl, hl,
      ← Category.assoc, ← U.map_comp, h, U.map_comp, Category.assoc, kn, Category.assoc]
  have he {X B} (f : X ⟶ F.obj B) :
      A.counit.app X ≫ f = L f ≫ F.map (H.ε.app B) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_right, A.homEquiv_naturality_right, hl,
      Category.assoc, ke, Category.comp_id, A.homEquiv_unit, A.right_triangle_components,
      Category.id_comp]
  have hd {X B} (f : X ⟶ F.obj B) :
      P.map (A.unit.app (U.obj X)) ≫ L (L f) = L f ≫ F.map (H.δ.app B) := by
    apply (A.homEquiv _ _).injective
    rw [A.homEquiv_naturality_left, A.homEquiv_naturality_right]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [hl, hl,
      ← Category.assoc, ← A.homEquiv_unit, hl, Category.assoc, kd, Category.assoc]
  obtain ⟨r, hi, hr⟩ := comonadResolutionComparisonWithIso A.toComonad H F (@L) (@hn) (@he) (@hd)
    (𝟙 (F.obj Y))
  refine ⟨r, ?_, fun n => (Category.comp_id _).symm.trans (hr n)⟩
  intro h
  apply hi
  refine ⟨inferInstance, ?_⟩
  intro W Z b hb
  change IsIso ((A.homEquiv _ _).symm (U.map b ≫ k Z))
  rw [A.homEquiv_naturality_left_symm]
  have := h Z
  infer_instance

/-- A natural coalgebra on the underlying generators lifts the comparison
of free resolutions through the free-forgetful adjunction. -/
theorem adjunctionResolutionComparison {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{z} D] {E : Type t} [Category.{s} E]
    {P : E ⥤ C} {U : C ⥤ E} (A : P ⊣ U) (H : Comonad D) (F : D ⥤ C)
    (k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)))
    (kn : ∀ {Y Z} (b : Y ⟶ Z), U.map (F.map b) ≫ k Z = k Y ≫ U.map (F.map (H.map b)))
    (ke : ∀ Y, k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _)
    (kd : ∀ Y, k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)))
    (Y : D) :
    ∃ r : A.toComonad.simplicialResolution.obj (F.obj Y) ⟶ H.simplicialResolution.obj Y ⋙ F,
      ∀ n, (A.toComonad.simplicialResolutionAugmentation (F.obj Y)).app n =
        r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n) := by
  obtain ⟨r, _, hr⟩ := adjunctionResolutionComparisonWithIso A H F k kn ke kd Y
  exact ⟨r, hr⟩

open PresheafPolynomial

/-- The adjunction underlying the polynomial tower uses the pair of forgetful
functors on the two ends of the arrow. -/
theorem towerResolution_adjunction {C : Type u} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{u}) :
    ∃ (L : ((Cᵒᵖ ⥤ Type u) × (Cᵒᵖ ⥤ Type u)) ⥤ Arrow (Under A))
      (adj : L ⊣ (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)),
      towerResolution A = adj.toComonad.augmentedSimplicialResolution := by
  unfold towerResolution
  exact ⟨_, _, rfl⟩

/-- View an algebra over the intermediate ring as a two-stage tower whose
first algebra is fixed. -/
def towerTargetFunctor {C : Type u} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) :
    Under B ⥤ Arrow (Under A) where
  obj Q := towerTarget a Q.hom
  map {Q Q'} f := Arrow.homMk (𝟙 _) (Under.homMk f.right (by
    change (a ≫ Q.hom) ≫ f.right = a ≫ Q'.hom
    rw [Category.assoc, Under.w])) (by
      ext1
      change 𝟙 B ≫ Q'.hom = Q.hom ≫ f.right
      rw [Under.w, Category.id_comp])
  map_id Q := by apply Arrow.hom_ext <;> rfl
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · rfl


/-- Compare the two-stage polynomial resolution with the image of the
single-stage resolution over the intermediate algebra. -/
theorem towerResolutionComparison {C : Type u} [SmallCategory C]
    {A B R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ B) (b : B ⟶ R) :
    let T := (towerResolution A).obj (towerTarget a b)
    let S := (resolution B).obj (Under.mk b)
    ∃ r : T.left ⟶ S.left ⋙ towerTargetFunctor a,
      ∀ n, HEq (T.hom.app n) (r.app n ≫ (towerTargetFunctor a).map (S.hom.app n)) := by
  obtain ⟨P, adj, ha⟩ := towerResolution_adjunction A
  rw [ha]
  let U := (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
  let F := towerTargetFunctor a
  let J := Adjunction.adjunctionOfEquivLeft (homEquiv B) (homEquiv_natural B)
  let H := J.toComonad
  let k : ∀ Y, U.obj (F.obj Y) ⟶ U.obj (F.obj (H.obj Y)) :=
    fun Y => (𝟙 _, J.unit.app ((forgetFunctor B).obj Y))
  have kn {Y Z} (g : Y ⟶ Z) : U.map (F.map g) ≫ k Z = k Y ≫ U.map (F.map (H.map g)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality ((forgetFunctor B).map g)
  have ke (Y) : k Y ≫ U.map (F.map (H.ε.app Y)) = 𝟙 _ := by
    apply Prod.ext
    · rfl
    · exact J.right_triangle_components Y
  have kd (Y) : k Y ≫ k (H.obj Y) = k Y ≫ U.map (F.map (H.δ.app Y)) := by
    apply Prod.ext
    · rfl
    · exact J.unit.naturality (J.unit.app ((forgetFunctor B).obj Y))
  obtain ⟨r, hr⟩ := adjunctionResolutionComparison adj H F k kn ke kd (Under.mk b)
  exact ⟨r, fun n => heq_of_eq (hr n)⟩

/-- The third term of the cotangent tower row admits its canonical comparison
to the relative cotangent complex of the second map. -/
theorem exists_cotangentTowerComparison {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    ∃ r, IsCotangentTowerComparison a b r := by
  apply cotangentTowerComparison_of_polynomial
  let T := (towerResolution A.obj).obj (towerTarget a.hom b.hom)
  let S := (resolution P.obj).obj (Under.mk b.hom)
  let F := towerTargetFunctor a.hom
  obtain ⟨r, hr⟩ := towerResolutionComparison a.hom b.hom
  have he (n) : T.hom.app n = r.app n ≫ F.map (S.hom.app n) := eq_of_heq (hr n)
  refine ⟨fun n => (r.app n).right.right, ?_, ?_, ?_⟩
  · intro n m θ
    exact congrArg (fun g : T.left.obj n ⟶ F.obj (S.left.obj m) => g.right.right)
      (r.naturality θ)
  · intro n
    exact congrArg (fun g : T.left.obj n ⟶ towerTarget a.hom b.hom => g.right.right)
      (he n).symm
  · intro n
    have hl : (T.hom.app n).left.right = (r.app n).left.right := by
      rw [he]
      change (r.app n).left.right ≫ 𝟙 P.obj = _
      exact Category.comp_id _
    change (T.left.obj n).hom.right ≫ (r.app n).right.right =
      (T.hom.app n).left.right ≫ (S.left.obj n).hom
    rw [hl]
    exact congrArg (fun g : (T.left.obj n).left ⟶ (F.obj (S.left.obj n)).right =>
      g.right) (r.app n).w.symm

end HodgeAtoms.Stack
