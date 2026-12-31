module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_scheme_square

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
local notation "E[" X "]" => normalChartEtaleModule X
local notation "C[" f "]" => normalChartEtaleModulePullbackComparison f
set_option quotPrecheck false in
local notation "P[" f ", " S ", " T "]" => Sheaf.modulePullback.{1} _ _
  (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))

/-- Paste two comparison triangles with a square between the direct paths. -/
theorem pathComparison_compose {I J : Type*} [Category* I] [Category* J]
    (F : I ⥤ J) {a b c d : I} {u v w x y z : J}
    (i : a ⟶ b) (j : c ⟶ d) (j' : d ⟶ c) (k : b ⟶ d)
    (p : F.obj b ⟶ u) (q : F.obj d ⟶ v) (l : u ⟶ v)
    (m : F.obj a ⟶ w) (n : w ⟶ x) (o : x ⟶ u)
    (r : F.obj c ⟶ y) (t : y ⟶ z) (e : v ⟶ z) (e' : z ⟶ v)
    (hj : j' ≫ j = 𝟙 d) (he : e' ≫ e = 𝟙 z)
    (h₁ : F.map i ≫ p = m ≫ n ≫ o)
    (h₂ : F.map j ≫ q = r ≫ t ≫ e')
    (h₃ : F.map k ≫ q = p ≫ l) :
    F.map (i ≫ k ≫ j') ≫ r ≫ t = m ≫ n ≫ o ≫ l ≫ e := by
  have h : F.map j' ≫ r ≫ t = q ≫ e := by
    calc
      _ = F.map j' ≫ (r ≫ t ≫ e') ≫ e := by simp only [Category.assoc, he, Category.comp_id]
      _ = (F.map j' ≫ F.map j) ≫ q ≫ e := by rw [← h₂]; simp only [Category.assoc]
      _ = _ := by rw [← Functor.map_comp, hj, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc, h]
  rw [← Category.assoc (F.map k), h₃, Category.assoc p, ← Category.assoc, h₁]
  simp only [Category.assoc]

/-- Realization respects the pasted scheme square for any compatible
transports between the two direct pullbacks. -/
theorem schemePathSquare_of_transport {A B C D : Scheme.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (t : A ⟶ C) (k : C ⟶ D) (M : D.Modules)
    (a : (Scheme.Modules.pullback (f ≫ g)).obj M ⟶ (Scheme.Modules.pullback (t ≫ k)).obj M)
    (b : (P[f ≫ g, A, D]).obj ((E[D]).obj M) ⟶ (P[t ≫ k, A, D]).obj ((E[D]).obj M))
    (h : (E[A]).map a ≫ (C[t ≫ k]).hom.app M = (C[f ≫ g]).hom.app M ≫ b) :
    (E[A]).map ((Scheme.Modules.pullbackComp f g).hom.app M ≫ a ≫
        (Scheme.Modules.pullbackComp t k).inv.app M) ≫
      (C[t]).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (P[t, A, C]).map ((C[k]).hom.app M) =
    (C[f]).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (P[f, A, B]).map ((C[g]).hom.app M) ≫
      (projectiveBundleInducedEtaleCompIso f g).inv.app ((E[D]).obj M) ≫ b ≫
      (projectiveBundleInducedEtaleCompIso t k).hom.app ((E[D]).obj M) := by
  exact pathComparison_compose (E[A]) _ _ _ a _ _ b _ _ _ _ _ _ _
    ((Scheme.Modules.pullbackComp t k).inv_hom_id_app M)
    ((projectiveBundleInducedEtaleCompIso t k).inv_hom_id_app ((E[D]).obj M))
    (normalChartEtaleModulePullbackComparison_path f g M)
    (normalChartEtaleModulePullbackComparison_path t k M) h

end HodgeAtoms.Stack
