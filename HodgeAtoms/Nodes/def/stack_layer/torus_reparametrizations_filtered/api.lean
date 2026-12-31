module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import Mathlib.CategoryTheory.Filtered.Basic

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.TorusReparametrizations

/-- The reparametrization category of a split torus is filtered as soon as two isogenies from
split tori have a common refinement and two refinements can be equalized by a further one. -/
theorem isFiltered_of_refinements {S : Scheme.{u}} {T : Grp (Over S)} (hT : IsSplitTorusOver T)
    (hmax : ∀ {T1 T2 : Grp (Over S)} (ρ1 : T1 ⟶ T) (ρ2 : T2 ⟶ T), IsSplitTorusOver T1 →
      TauCeti.GroupScheme.IsIsogeny ρ1 → IsSplitTorusOver T2 →
      TauCeti.GroupScheme.IsIsogeny ρ2 →
      ∃ (T3 : Grp (Over S)) (ρ3 : T3 ⟶ T), IsSplitTorusOver T3 ∧
        TauCeti.GroupScheme.IsIsogeny ρ3 ∧
        ∃ (b1 : T3 ⟶ T1) (b2 : T3 ⟶ T2), b1 ≫ ρ1 = ρ3 ∧ b2 ≫ ρ2 = ρ3)
    (heq : ∀ {T1 T2 : Grp (Over S)} (ρ1 : T1 ⟶ T) (ρ2 : T2 ⟶ T), IsSplitTorusOver T1 →
      TauCeti.GroupScheme.IsIsogeny ρ1 → IsSplitTorusOver T2 →
      TauCeti.GroupScheme.IsIsogeny ρ2 → ∀ f g : T2 ⟶ T1, f ≫ ρ1 = ρ2 → g ≫ ρ1 = ρ2 →
      ∃ (T3 : Grp (Over S)) (c : T3 ⟶ T2), IsSplitTorusOver T3 ∧
        TauCeti.GroupScheme.IsIsogeny (c ≫ ρ2) ∧ c ≫ f = c ≫ g) :
    IsFiltered (TorusReparametrizations T) := by
  have : IsCofiltered (ObjectProperty.FullSubcategory (C := Over T)
      (fun ρ => IsSplitTorusOver ρ.left ∧ TauCeti.GroupScheme.IsIsogeny ρ.hom)) := by
    refine
      { cone_objs := ?_
        cone_maps := ?_
        nonempty := ⟨⟨Over.mk (𝟙 T), hT, TauCeti.GroupScheme.isIsogeny_id T⟩⟩ }
    · rintro ⟨ρ1, h1, i1⟩ ⟨ρ2, h2, i2⟩
      obtain ⟨T3, ρ3, h3, i3, b1, b2, w1, w2⟩ := hmax ρ1.hom ρ2.hom h1 i1 h2 i2
      exact ⟨⟨Over.mk ρ3, h3, i3⟩, ObjectProperty.homMk (Over.homMk b1 w1),
        ObjectProperty.homMk (Over.homMk b2 w2), trivial⟩
    · rintro ⟨ρ2, h2, i2⟩ ⟨ρ1, h1, i1⟩ f g
      obtain ⟨T3, c, h3, i3, w⟩ := heq ρ1.hom ρ2.hom h1 i1 h2 i2 f.hom.left g.hom.left
        (Over.w f.hom) (Over.w g.hom)
      exact ⟨⟨Over.mk (c ≫ ρ2.hom), h3, i3⟩, ObjectProperty.homMk (Over.homMk c rfl),
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext w)⟩
  exact isFiltered_op_of_isCofiltered _

end HodgeAtoms.TorusReparametrizations
