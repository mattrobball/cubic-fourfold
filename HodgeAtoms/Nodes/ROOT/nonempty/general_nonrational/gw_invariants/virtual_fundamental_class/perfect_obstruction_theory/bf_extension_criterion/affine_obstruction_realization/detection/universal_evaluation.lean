module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.evaluation_transport
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Two universal coefficient evaluations into the same module identify
their source modules. Under that identification an evaluated degree-one
class agrees with the class characterized by the first evaluation. -/
public theorem affineObstruction_universal_evaluation (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {I M : SheafOfModules.{w} (ringCatSheaf R)} {B : SheafOfModules.{w} (ringCatSheaf S)}
    (k : (modulePullback R S φ).obj I ⟶ B) (r : (modulePullback R S φ).obj M ⟶ B)
    (hk : ∀ Z, Function.Bijective (fun g : Z ⟶ I => (modulePullback R S φ).map g ≫ k))
    (hr : ∀ Z, Function.Bijective (fun g : Z ⟶ M => (modulePullback R S φ).map g ≫ r))
    (x : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj I)⟦(1 : ℤ)⟧)
    (y : (ringedToposTotalLeftPullback R S φ).obj L ⟶
      ((DerivedCategory.singleFunctor _ 0).obj B)⟦(1 : ℤ)⟧)
    (ξ : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
    let P := ringedToposTotalLeftPullback R S φ
    let a := (DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf R))).shiftIso 1 (-1) 0 (by decide)
    let b := (DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf S))).shiftIso 1 (-1) 0 (by decide)
    (∀ t, t = x ↔ P.map (t ≫ a.hom.app I) ≫ ringedToposSinglePullbackComparison φ (-1) I ≫
      (DerivedCategory.singleFunctor _ (-1)).map k = y ≫ b.hom.app B) →
    P.map (ξ ≫ a.hom.app M) ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map r = y ≫ b.hom.app B →
    ∃ u : I ≅ M, x ≫ ((DerivedCategory.singleFunctor _ 0).map u.hom)⟦(1 : ℤ)⟧' = ξ := by
  intro P a b ht he
  let G := modulePullback R S φ
  obtain ⟨f, hf⟩ := (hr (I)).2 k
  obtain ⟨g, hg'⟩ := (hk M).2 r
  have hf' : G.map f ≫ r = k := hf
  have hg'' : G.map g ≫ k = r := hg'
  let u : I ≅ M :=
    ⟨f, g, (hk _).1 (by
      change G.map (f ≫ g) ≫ k = G.map (𝟙 _) ≫ k
      rw [G.map_comp, Category.assoc, hg'', hf', G.map_id, Category.id_comp]),
      (hr _).1 (by
        change G.map (g ≫ f) ≫ r = G.map (𝟙 _) ≫ r
        rw [G.map_comp, Category.assoc, hf', hg'', G.map_id, Category.id_comp])⟩
  have hu : G.map u.hom ≫ r = k ≫ (Iso.refl _).hom := by
    rw [Iso.refl_hom, Category.comp_id]
    exact hf'
  refine ⟨u, affineObstruction_evaluation_transport φ k r u (Iso.refl _) hu
    (Iso.refl _) x y ξ ?_ ?_⟩
  · simpa only [Iso.refl_hom, Category.id_comp] using ht
  · dsimp only [Iso.refl_hom, Iso.refl_inv]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, ← Category.assoc (P.map _), ← Category.assoc (P.map _ ≫ _),
      Category.assoc (P.map _) _ ((DerivedCategory.singleFunctor _ (-1)).map r), he,
      Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id y).symm

end HodgeAtoms.Stack
