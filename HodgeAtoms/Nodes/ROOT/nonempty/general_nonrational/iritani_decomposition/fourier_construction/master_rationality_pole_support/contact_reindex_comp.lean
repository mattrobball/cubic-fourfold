module

public import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.EquivariantModule
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules Stacks.Groupoids

namespace HodgeAtoms

/-- An idempotent invertible change of mark is the identity after the
canonical comparison of its two endpoints. -/
theorem contact_idempotent_reindex {D R X : Scheme} {a p : R ⟶ X} {M : X.Modules}
    (φ : (pullback a).obj M ⟶ (pullback p).obj M) [IsIso φ]
    (u : D ⟶ R) (h : u ≫ p = u ≫ a)
    (hc : IsDescentCocycle u u u a p rfl h rfl φ) :
    reindexHom u φ = (pullbackCongr h.symm).hom.app M := by
  have : IsIso (reindexHom u φ) := by unfold reindexHom; infer_instance
  unfold IsDescentCocycle at hc
  simp only [pullbackCongr_hom_app_self, Category.id_comp, Category.comp_id] at hc
  apply (cancel_epi ((pullbackCongr h).hom.app M)).mp
  apply (cancel_epi (reindexHom u φ)).mp
  rw [hc, pullbackCongr_hom_app_comp, pullbackCongr_hom_app_self, Category.comp_id]

/-- Express a descent cocycle as composition after base change of the second
arrow and identification of all endpoint maps. -/
theorem contact_reindex_comp {D E F R X : Scheme} (k : D ⟶ E) (l : E ⟶ F)
    (x : D ⟶ X) (y : E ⟶ X) (z : F ⟶ X)
    {a p : R ⟶ X} {M : X.Modules} (φ : (pullback a).obj M ⟶ (pullback p).obj M)
    (u : D ⟶ R) (v : E ⟶ R) (w : D ⟶ R)
    (ua : u ≫ a = k ≫ y) (up : u ≫ p = x)
    (va : v ≫ a = l ≫ z) (vp : v ≫ p = y)
    (wa : w ≫ a = (k ≫ l) ≫ z) (wp : w ≫ p = x)
    {ht : w ≫ a = (k ≫ v) ≫ a} {hm : (k ≫ v) ≫ p = u ≫ a} {hs : w ≫ p = u ≫ p}
    (hc : IsDescentCocycle (k ≫ v) u w a p ht hm hs φ) :
    (pullbackCongr wa.symm).hom.app M ≫ reindexHom w φ ≫ (pullbackCongr wp).hom.app M =
    (pullbackCongr (Category.assoc k l z)).hom.app M ≫
      reindexHom k ((pullbackCongr va.symm).hom.app M ≫ reindexHom v φ ≫
        (pullbackCongr vp).hom.app M) ≫
      (pullbackCongr ua.symm).hom.app M ≫ reindexHom u φ ≫ (pullbackCongr up).hom.app M := by
  unfold IsDescentCocycle at hc
  rw [← hc]
  simp only [reindexHom_comp, reindexHom_congr, reindexHom_assoc_rev, Category.assoc,
    pullbackCongr_hom_app_comp_assoc, pullbackCongr_hom_app_comp]

/-- Convert a composition of reindexed morphisms into the Cartesian
composition law on the iterated pullbacks. -/
theorem contact_flatten_comp {D E F X : Scheme} (k : D ⟶ E) (l : E ⟶ F)
    (x : D ⟶ X) (y : E ⟶ X) (z : F ⟶ X) (M : X.Modules)
    (u : (pullback (k ≫ y)).obj M ⟶ (pullback x).obj M)
    (v : (pullback (l ≫ z)).obj M ⟶ (pullback y).obj M)
    (w : (pullback ((k ≫ l) ≫ z)).obj M ⟶ (pullback x).obj M)
    (hc : w = (pullbackCongr (Category.assoc k l z)).hom.app M ≫ reindexHom k v ≫ u) :
    (pullbackComp (k ≫ l) z).hom.app M ≫ w =
      (pullbackComp k l).inv.app ((pullback z).obj M) ≫
      (pullback k).map ((pullbackComp l z).hom.app M ≫ v) ≫
      (pullbackComp k y).hom.app M ≫ u := by
  rw [hc, Functor.map_comp, Category.assoc ((pullback k).map _)]
  unfold reindexHom
  rw [← cancel_epi ((pullbackComp k l).hom.app ((pullback z).obj M)),
      Iso.hom_inv_id_app_assoc, ← map_pullbackComp_hom_app_comp_assoc,
      Category.assoc ((pullbackComp k (l ≫ z)).inv.app M), Iso.hom_inv_id_app_assoc, Category.assoc]

/-- Trivial descent on an arrow with identical endpoints gives ordinary base change. -/
theorem contact_reindex_preserving {D E R X : Scheme} (k : D ⟶ E)
    (x : D ⟶ X) (y : E ⟶ X) {a p : R ⟶ X} {M : X.Modules}
    (φ : (pullback a).obj M ⟶ (pullback p).obj M) [IsIso φ]
    (u : D ⟶ R) (ua : u ≫ a = k ≫ y) (up : u ≫ p = x)
    (h : u ≫ p = u ≫ a) (hc : IsDescentCocycle u u u a p rfl h rfl φ) :
    ∃ e : k ≫ y = x,
      (pullbackCongr ua.symm).hom.app M ≫ reindexHom u φ ≫ (pullbackCongr up).hom.app M =
        (pullbackCongr e).hom.app M := by
  refine ⟨ua.symm.trans (h.symm.trans up), ?_⟩
  rw [contact_idempotent_reindex φ u h hc, pullbackCongr_hom_app_comp,
    pullbackCongr_hom_app_comp]

/-- The transition at a change of mark over the identity is the reindexed
map preceded by the identity pullback comparison. -/
theorem contact_reindex_unit {D R X : Scheme} (x y : D ⟶ X)
    {a p : R ⟶ X} {M : X.Modules} (φ : (pullback a).obj M ⟶ (pullback p).obj M)
    (u : D ⟶ R) (ua : u ≫ a = 𝟙 D ≫ y) (up : u ≫ p = x) (ha : u ≫ a = y) :
    (pullbackId D).hom.app ((pullback y).obj M) ≫ (pullbackCongr ha.symm).hom.app M ≫
      (pullbackComp u a).inv.app M ≫ (pullback u).map φ ≫
      (pullbackComp u p).hom.app M ≫ (pullbackCongr up).hom.app M =
    (pullbackComp (𝟙 D) y).hom.app M ≫ (pullbackCongr ua.symm).hom.app M ≫
      reindexHom u φ ≫ (pullbackCongr up).hom.app M := by
  rw [← Stacks.Modules.pullbackComp_id_left_hom_app y M]
  simp only [reindexHom, Category.assoc, pullbackCongr_hom_app_comp_assoc]

end HodgeAtoms
