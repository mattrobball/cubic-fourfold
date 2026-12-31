module

public import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.EquivariantModule
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules Stacks.Groupoids

namespace HodgeAtoms

/-- Reindexing a restricted linearization agrees with reindexing the original
one after applying the group map, including both endpoint comparisons. -/
theorem contact_orbit_restrict {D R T X : Scheme.{0}} (k : R ⟶ T)
    (a p : T ⟶ X) (a' p' : R ⟶ X) (ha : a' = k ≫ a) (hp : p' = k ≫ p)
    (M : X.Modules) (φ : (pullback a).obj M ≅ (pullback p).obj M)
    (ψ : (pullback a').obj M ≅ (pullback p').obj M)
    (hψ : ψ = (pullbackCongr ha).app M ≪≫ (pullbackComp k a).symm.app M ≪≫
      (pullback k).mapIso φ ≪≫ (pullbackComp k p).app M ≪≫ (pullbackCongr hp).symm.app M)
    (u : D ⟶ R) (z : D ⟶ T) (hz : u ≫ k = z)
    (f g : D ⟶ X) (hf : u ≫ a' = f) (hg : u ≫ p' = g)
    (hf' : f = z ≫ a) (hg' : z ≫ p = g) :
    (pullbackCongr hf.symm).hom.app M ≫ reindexHom u ψ.hom ≫ (pullbackCongr hg).hom.app M =
      (pullbackCongr hf').hom.app M ≫ reindexHom z φ.hom ≫ (pullbackCongr hg').hom.app M := by
  subst z
  have h : ψ.hom = (pullbackCongr ha).hom.app M ≫ reindexHom k φ.hom ≫
      (pullbackCongr hp.symm).hom.app M := by
    subst ψ
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      reindexHom, Category.assoc]
    subst p'
    rfl
  rw [h]
  simp only [reindexHom_comp, reindexHom_congr, reindexHom_assoc_rev,
    Category.assoc, pullbackCongr_hom_app_comp_assoc, pullbackCongr_hom_app_comp]

end HodgeAtoms
