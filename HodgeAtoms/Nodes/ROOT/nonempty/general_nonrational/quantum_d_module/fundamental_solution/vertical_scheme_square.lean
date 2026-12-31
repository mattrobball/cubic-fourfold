module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.base_change.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
local notation "E[" X "]" => normalChartEtaleModule X
local notation "C[" f "]" => normalChartEtaleModulePullbackComparison f
local notation "P[" f ", " S ", " T "]" => Sheaf.modulePullback _ _
  (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))

/-- Compare the two-step pullback with pullback on the composite before changing paths. -/
theorem normalChartEtaleModulePullbackComparison_path {A B D : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ D) (M : D.Modules) :
    (E[A]).map ((Scheme.Modules.pullbackComp f g).hom.app M) ≫
        (C[f ≫ g]).hom.app M =
      (C[f]).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (P[f, A, B]).map ((C[g]).hom.app M) ≫
      (projectiveBundleInducedEtaleCompIso f g).inv.app ((E[D]).obj M) := by
  rw [normalChartEtaleModulePullbackComparison_comp]
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The comparison is compatible with transport along an equality of scheme maps. -/
theorem normalChartEtaleModulePullbackComparison_congr {A D : Scheme.{u}}
    (M : D.Modules) (l r : A ⟶ D) (e : l = r) :
    (E[A]).map ((Scheme.Modules.pullbackCongr e).hom.app M) ≫ (C[r]).hom.app M =
      (C[l]).hom.app M ≫ eqToHom (congrArg (fun a : A ⟶ D => (P[a, A, D]).obj ((E[D]).obj M)) e) := by
  cases e
  change (E[A]).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
