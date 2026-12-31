module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_descent_comp

public noncomputable section


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z


set_option backward.isDefEq.respectTransparency false

/-- Two lifts of a map to a scheme give compatible cotangent change-of-base maps
after comparing the lifts with a common one. -/
theorem relativeDmCotangentChangeBaseMap_compare_lifts
    {B : Scheme.{u}} {M S : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (hB : IsAlgebraicStack (schemeStack B))
    (f : St M ⟶ St (schemeStack B)) (p₁ p₂ q : St M ⟶ St S)
    (b : St S ⟶ St (schemeStack B))
    (e₁ : 𝟙 (St M) ≫ f ≅ p₁ ≫ b) (e₂ : 𝟙 (St M) ≫ f ≅ p₂ ≫ b)
    (a₁ : 𝟙 (St M) ≫ p₁ ≅ q ≫ 𝟙 (St S)) (a₂ : 𝟙 (St M) ≫ p₂ ≅ q ≫ 𝟙 (St S))
    (t : 𝟙 (St M) ≫ f ≅ q ≫ b)
    (F₁ F₂ : RelativeDmCotangentPresentation f)
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (Q : RelativeDmCotangentPresentation q)
    (c₁ : RelativeDmCotangentPresentationMap F₁ P₁ (𝟙 (St M)) b e₁)
    (c₂ : RelativeDmCotangentPresentationMap F₂ P₂ (𝟙 (St M)) b e₂)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[M])))] :
    let uM := dmDerivedPullbackIdentityIso M hM
    let i := 𝟙 (St M)
    let j := 𝟙 (St S)
    let m := (dmCotangentIdentitySquareIso hM hB f F₁ F₂).hom
    let k₁ := (RelativeDmCotangentDescent hM hM hS hS p₁ q i j a₁ P₁ Q).val
    let k₂ := (RelativeDmCotangentDescent hM hM hS hS p₂ q i j a₂ P₂ Q).val
    m ≫ relativeDmCotangentChangeBaseMap b e₂ c₂ hM hS hB ≫
        uM.inv.app (P₂.cotangentObject hM hS) ≫ k₂ =
      relativeDmCotangentChangeBaseMap b e₁ c₁ hM hS hB ≫
        uM.inv.app (P₁.cotangentObject hM hS) ≫ k₁ := by
  intro uM i j m k₁ k₂
  let G := dmStackDerivedPullback i hM hM
  let r₁ := (RelativeDmCotangentDescent hM hM hB hS f q i b t F₁ Q).val
  let r₂ := (RelativeDmCotangentDescent hM hM hB hS f q i b t F₂ Q).val
  have step {p : St M ⟶ St S} (F : RelativeDmCotangentPresentation f)
      (P : RelativeDmCotangentPresentation p) (e : i ≫ f ≅ p ≫ b)
      (a : i ≫ p ≅ q ≫ j) (c : RelativeDmCotangentPresentationMap F P i b e) :
      relativeDmCotangentChangeBaseMap b e c hM hS hB ≫ uM.inv.app (P.cotangentObject hM hS) ≫
        (RelativeDmCotangentDescent hM hM hS hS p q i j a P Q).val =
      uM.inv.app (F.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hS f q i b t F Q).val := by
    rw [relativeDmCotangentChangeBaseMap_eq_descent, Category.assoc]
    exact congrArg (uM.inv.app (F.cotangentObject hM hB) ≫ ·)
      (relativeDmCotangentDescent_scheme_base_comp hM hS hB f p q b e a t F P Q)
  have hn : m ≫ uM.inv.app (F₂.cotangentObject hM hB) =
      uM.inv.app (F₁.cotangentObject hM hB) ≫ G.map m := uM.inv.naturality m
  have hs : G.map m ≫ r₂ = r₁ := dmCotangentComparisonChangeSource hM hM hB hS i b t F₁ F₂ Q
  unfold k₁ k₂
  rw [step F₂ P₂ e₂ a₂ c₂, step F₁ P₁ e₁ a₁ c₁, ← Category.assoc, hn, Category.assoc]
  exact congrArg (uM.inv.app (F₁.cotangentObject hM hB) ≫ ·) hs

end HodgeAtoms.Stack
