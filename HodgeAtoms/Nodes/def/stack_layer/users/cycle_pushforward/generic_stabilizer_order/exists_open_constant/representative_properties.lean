module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a scheme-represented presheaf over a scheme, properties of the structure morphism
can be checked after an étale presentation. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_scheme.representative_properties"]
theorem inertia_representative_properties {T : Scheme.{u}}
    {F : SchemePresheaf.{u}} (f : F ⟶ yoneda.obj T)
    (I : Scheme.{u}) (p : I ⟶ T) (e : yoneda.obj I ≅ F)
    (_hbase : e.hom ≫ f = yoneda.map p)
    (π : EtalePresentation F)
    (_hUnr : FormallyUnramified (yoneda.preimage (π.a ≫ f)))
    (_hLFP : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ f))) :
    FormallyUnramified p ∧ LocallyOfFinitePresentation p := by
  let q := yoneda.preimage (π.a ≫ e.inv)
  have hqmap : yoneda.map q = π.a ≫ e.inv := yoneda.map_preimage _
  have hAtlas : EtaleAtlas (yoneda.map q) := by
    rw [hqmap]
    exact π.isEtaleAtlas.comp_iso e.symm
  obtain ⟨hqEtale, hqSurj⟩ := (etaleAtlas_yoneda_map_iff q).mp hAtlas
  have hqComp : q ≫ p = yoneda.preimage (π.a ≫ f) := by
    have hmap : yoneda.map (q ≫ p) = π.a ≫ f := by
      rw [Functor.map_comp, hqmap, ← _hbase]
      have h1 : e.inv ≫ e.hom = 𝟙 F := Iso.inv_hom_id e
      have h2 : (π.a ≫ e.inv) ≫ e.hom ≫ f = π.a ≫ (e.inv ≫ e.hom) ≫ f := by
        simp only [Category.assoc]
      rw [h2, h1]
      simp
    calc q ≫ p = yoneda.preimage (yoneda.map (q ≫ p)) := (yoneda.preimage_map _).symm
      _ = yoneda.preimage (π.a ≫ f) := by rw [hmap]
  have : Etale q := hqEtale
  have : Surjective q := hqSurj
  have : LocallyOfFinitePresentation (q ≫ p) := hqComp ▸ _hLFP
  have : FormallyUnramified (q ≫ p) := hqComp ▸ _hUnr
  have hLFP : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.of_comp_surjective q p
  have : LocallyOfFinitePresentation p := hLFP
  have hUnr : FormallyUnramified p := FormallyUnramified.of_comp_surjective q p
  exact ⟨hUnr, hLFP⟩

end HodgeAtoms.Stack.IntegralSubstack
