module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_action
public section
open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- Transport the character from a conormal generator to the image of the
smoothing morphism, testing after a smooth change of base. -/
theorem bigJFixed_loop_transport_scalar {Z : StackInGroupoids.{0}}
    {K B L M X Y : DerivedCategory (DifferentialStackModules Z)}
    (k k' : K ⟶ B) (l : L ⟶ B) (m : M ≅ L) (g : M ⟶ X)
    (u v : B ⟶ Y) (d₁ d₂ : X ⟶ Y)
    (δ : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ _)
    (hr : ∃ r, k = r ≫ l)
    (ha : k' ≫ u = k ≫ v)
    (h₁ : m.hom ≫ l ≫ u = g ≫ d₁)
    (h₂ : m.hom ≫ l ≫ v = g ≫ d₂) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z) (-1)
    Mono (H.map u) → ∀ F : 𝟙_ _ ≅ H.obj X,
      F.hom ≫ H.map d₂ = δ ≫ F.hom ≫ H.map d₁ →
      H.map k' = H.map (derivedUnitAction (Z := Z) δ K ≫ k) := by
  intro H hu F h
  obtain ⟨r,hr⟩ := hr
  have hd := bigJFixed_loop_action d₁ d₂ δ F h
  have h₃ : H.map (l ≫ v) = H.map (derivedUnitAction (Z := Z) δ L ≫ l ≫ u) := by
    apply (cancel_epi (H.map m.hom)).mp
    rw [← H.map_comp, ← H.map_comp, h₂, ← Category.assoc, ← derivedUnitAction_naturality,
      Category.assoc, h₁, ← Category.assoc, derivedUnitAction_naturality g, Category.assoc,
      H.map_comp g, hd, H.map_comp g]
  apply (cancel_mono (H.map u)).mp
  rw [← H.map_comp, ← H.map_comp, ha, hr, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc _ r, derivedUnitAction_naturality r, Category.assoc,
    H.map_comp r, h₃, H.map_comp r]
end HodgeAtoms.Stack
