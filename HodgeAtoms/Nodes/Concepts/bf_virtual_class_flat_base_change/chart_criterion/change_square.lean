module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
  (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (n : ℤ)

variable {F L α n}

/-- Transport a representative under a change of target, using the
compatibility on a single object of the derived and ordinary unit comparisons. -/
theorem RepresentsInDegree.change_target_of_square
    {G : B ⥤ B} {D : DerivedCategory B ⥤ DerivedCategory B} (m : G ≅ 𝟭 B) (η : D ≅ 𝟭 _)
    {E E' P : DerivedCategory B} {M M' : B} {K : CochainComplex A ℤ}
    (ψ : L.obj (DerivedCategory.Q.obj K) ⟶ P)
    (δ : P ⟶ E) (δ' : P ⟶ E') (d : D.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor B n).obj M')
    (c : G.obj M ⟶ M')
    (u : D.obj ((DerivedCategory.singleFunctor B n).obj M) ⟶ (DerivedCategory.singleFunctor B n).obj (G.obj M))
    (hδ : δ ≫ η.inv.app E ≫ d = δ')
    (hc : d ≫ t' = D.map t ≫ u ≫ (DerivedCategory.singleFunctor B n).map c)
    (hη : η.hom.app ((DerivedCategory.singleFunctor B n).obj M) =
      u ≫ (DerivedCategory.singleFunctor B n).map (m.hom.app M))
    {Y : A} (l : K.X n ⟶ Y) (γ : F.obj Y ⟶ M)
    (hγ : RepresentsInDegree F L α n K M (ψ ≫ δ ≫ t) (F.map l ≫ γ)) :
    RepresentsInDegree F L α n K M' (ψ ≫ δ' ≫ t') (F.map l ≫ γ ≫ m.inv.app M ≫ c) := by
  let Sₙ := DerivedCategory.singleFunctor B n
  let b : M ⟶ M' := m.inv.app M ≫ c
  have hs : η.inv.app (Sₙ.obj M) ≫ u = Sₙ.map (m.inv.app M) := by
    apply (cancel_mono (Sₙ.map (m.hom.app M))).mp
    erw [Category.assoc, ← hη, Iso.inv_hom_id_app, ← Sₙ.map_comp, Iso.inv_hom_id_app, Sₙ.map_id]
    rfl
  have ht : δ' ≫ t' = δ ≫ t ≫ Sₙ.map b := by
    have hn : η.inv.app E ≫ D.map t = t ≫ η.inv.app (Sₙ.obj M) := (η.inv.naturality t).symm
    erw [← hδ, Category.assoc, Category.assoc, hc, ← Category.assoc (η.inv.app _), hn,
      Category.assoc t, ← Category.assoc (η.inv.app _), hs, ← Sₙ.map_comp]
  rw [ht]
  simpa only [Category.assoc] using hγ.comp_map b

end HodgeAtoms.Stack
