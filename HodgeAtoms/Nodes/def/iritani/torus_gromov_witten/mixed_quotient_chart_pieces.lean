module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_rho_gen
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Four-fold composition lemma for `Functor.IsHomLift`. -/
theorem isHomLift_comp4 {T S₀ : Type*} [Category T] [Category S₀]
    (p : T ⥤ S₀) {t₀ t₁ t₂ t₃ t₄ : T} {s₀ s₁ : S₀} (u : s₀ ⟶ s₁)
    (m₁ : t₀ ⟶ t₁) (m₂ : t₁ ⟶ t₂) (m₃ : t₂ ⟶ t₃) (m₄ : t₃ ⟶ t₄)
    (h1 : p.IsHomLift (𝟙 s₀) m₁) (h2 : p.IsHomLift (𝟙 s₀) m₂)
    (h3 : p.IsHomLift u m₃) (h4 : p.IsHomLift (𝟙 s₁) m₄) :
    p.IsHomLift u (m₁ ≫ m₂ ≫ m₃ ≫ m₄) := by
  have := h1
  have := h2
  have := h3
  have := h4
  have h34 : p.IsHomLift u (m₃ ≫ m₄) := by
    have h := CategoryTheory.IsHomLift.comp (p := p) u (𝟙 s₁) m₃ m₄
    rwa [Category.comp_id] at h
  have h234 : p.IsHomLift u (m₂ ≫ m₃ ≫ m₄) := by
    have h := CategoryTheory.IsHomLift.comp (p := p) (𝟙 s₀) u m₂ (m₃ ≫ m₄)
    rwa [Category.id_comp] at h
  have h1234 : p.IsHomLift u (m₁ ≫ m₂ ≫ m₃ ≫ m₄) := by
    have h := CategoryTheory.IsHomLift.comp (p := p) (𝟙 s₀) u m₁ (m₂ ≫ m₃ ≫ m₄)
    rwa [Category.id_comp] at h
  exact h1234

/-- Transport an `IsHomLift (𝟙 b)` along `CoGrothendieck.forget H` to `IsHomLift (𝟙 u)` along
`totalProj H`. -/
theorem isHomLift_totalProj_of_forget {S₀ : Scheme.{0}}
    (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {x y : H.CoGrothendieck} {b : Over S₀} (m : x ⟶ y)
    (hm : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 b) m)
    {u : Scheme.{0}} (hx : x.base.left = u) :
    (totalProj H).IsHomLift (𝟙 u) m := by
  have hgen : ∀ {b₁ b₂ : Over S₀} (f : b₁ ⟶ b₂),
      (Pseudofunctor.CoGrothendieck.forget H).IsHomLift f m →
      x.base = b₁ ∧ (totalProj H).IsHomLift ((Over.forget S₀).map f) m := by
    intro b₁ b₂ f hf
    cases hf
    exact ⟨rfl, CategoryTheory.Functor.IsHomLift.map m⟩
  obtain ⟨hx0, h1⟩ := hgen (𝟙 b) hm
  rw [CategoryTheory.Functor.map_id] at h1
  have hb : b.left = u := (congrArg Over.left hx0).symm.trans hx
  cases hb
  exact h1

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "hB" q => StackOver.ofAlgSpace
  (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q))

/-- Canonical natural isomorphism `map (a.toQuotient q).left ⋙ map q.left ≅
map (twoFibreProductSnd q a.classifying).left ⋙ map a.classifying.left`. -/
def mixedChartE₂ {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S)))) :
    map (a.toQuotient q).left ⋙ map q.left ≅
      map (StackOver.twoFibreProductSnd q a.classifying).left ⋙
        map a.classifying.left :=
  twoFiberProductCoGrothendieckIso q.left a.classifying.left (a.toQuotient q).left rfl

/-- Componentwise formula for `mixedChartE₂`. -/
theorem mixedChartE₂_hom_app {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) :
    (mixedChartE₂ a q).hom.app x =
      (Pseudofunctor.CoGrothendieck.ι
        (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))).X.toSchPseudofunctor x.base).map
        x.fiber.iso.hom := by
  have h := twoFiberProductCoGrothendieckIso_hom_app q.left a.classifying.left
    (a.toQuotient q).left rfl x
  erw [eqToHom_refl, Category.id_comp] at h
  exact h

/-- Canonical natural transformation sending every point of `map (twoFibreProductSnd q a.classifying).left`
to the identity point `⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩`. -/
def mixedChartToId {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S)))) :
    map (StackOver.twoFibreProductSnd q a.classifying).left ⟶
      (Functor.const ((a.mixed q).X.toSchPseudofunctor.CoGrothendieck)).obj
        (⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩ :
          (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck) where
  app x := ⟨x.fiber.snd.down.as, homOfEq (yoneda.obj a.pair.quotient.left)
    (Category.comp_id (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)).symm⟩
  naturality {x y} α := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · change α.base ≫ (show y.base ⟶ a.pair.quotient.left from y.fiber.snd.down.as) =
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) ≫ 𝟙 a.pair.quotient.left
      exact (hom_eq (yoneda.obj a.pair.quotient.left) α.fiber.snd).symm.trans
        (Category.comp_id (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)).symm
    · exact Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _

/-- Componentwise formula for `mixedChartToId`. -/
theorem mixedChartToId_app {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) :
    (mixedChartToId a q).app x =
      ⟨x.fiber.snd.down.as, homOfEq (yoneda.obj a.pair.quotient.left)
        (Category.comp_id (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)).symm⟩ := by
  rfl

/-- Chosen fibrewise classification isomorphism for `a.classifying` at `𝟙 a.pair.quotient.left`. -/
def mixedChartEClassFib {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    (a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.pair.quotient.left⟩⟩ ≅
      SliceExtension.mk a.pair.quotient.hom a.pair.torsorObject :=
  Classical.choice a.classifies

/-- Induced isomorphism in `H.CoGrothendieck` from `(sliceExtensionTotalComparison H).obj ((map a.classifying.left).obj idB)`
to `⟨a.pair.quotient, a.pair.torsorObject⟩`. -/
def mixedChartEClass {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let idB : (hB a.pair.quotient.hom).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨a.pair.quotient.left, ⟨⟨𝟙 a.pair.quotient.left⟩⟩⟩
    (sliceExtensionTotalComparison H).obj ((map a.classifying.left).obj idB) ≅
      (⟨a.pair.quotient, a.pair.torsorObject⟩ : H.CoGrothendieck) :=
  let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
  (sliceExtensionTotalComparison H).mapIso
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) a.pair.quotient.left).mapIso
      (mixedChartEClassFib a))

/-- `mixedChartEClass a` lifts `𝟙 a.pair.quotient.left` along `totalProj H`. -/
theorem mixedChartEClass_isHomLift {r : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (𝟙 a.pair.quotient.left) (mixedChartEClass a).hom := by
  intro H
  let B := a.pair.quotient
  let idB : (hB B.hom).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  have hbl := sliceExtensionTotalComparison_map_base_left H
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) B.left).map (mixedChartEClassFib a).hom)
  apply CategoryTheory.IsHomLift.of_fac (p := totalProj H) (𝟙 B.left) (mixedChartEClass a).hom
    ((map a.classifying.left).obj idB).fiber.2 rfl
  exact hbl.symm

end HodgeAtoms
