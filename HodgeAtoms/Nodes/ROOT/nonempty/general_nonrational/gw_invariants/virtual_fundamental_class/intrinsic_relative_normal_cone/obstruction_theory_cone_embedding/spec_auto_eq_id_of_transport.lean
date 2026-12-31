module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.affine_auto_eq_id_of_appTop
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a spectrum, an automorphism whose transport along the isomorphism between the
global sections and the ring is the identity is itself the identity. -/
theorem spec_auto_eq_id_of_transport {R : CommRingCat.{u}} (g : Spec R ≅ Spec R)
    (h : (Scheme.ΓSpecIso R).inv ≫ g.hom.appTop ≫ (Scheme.ΓSpecIso R).hom = 𝟙 _) :
    g.hom = 𝟙 _ := by
  apply affine_auto_eq_id_of_appTop
  have h4 : (Scheme.ΓSpecIso R).hom ≫ (Scheme.ΓSpecIso R).inv = 𝟙 _ := Iso.hom_inv_id _
  calc g.hom.appTop
      = (𝟙 _ ≫ g.hom.appTop) ≫ 𝟙 _ := by simp
    _ = ((Scheme.ΓSpecIso R).hom ≫ (Scheme.ΓSpecIso R).inv ≫ g.hom.appTop) ≫
          ((Scheme.ΓSpecIso R).hom ≫ (Scheme.ΓSpecIso R).inv) := by
        rw [← h4]
        simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso R).hom ≫
          ((Scheme.ΓSpecIso R).inv ≫ g.hom.appTop ≫ (Scheme.ΓSpecIso R).hom) ≫
          (Scheme.ΓSpecIso R).inv := by
        simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso R).hom ≫ 𝟙 R ≫ (Scheme.ΓSpecIso R).inv := by rw [h]
    _ = (Scheme.ΓSpecIso R).hom ≫ (Scheme.ΓSpecIso R).inv := by rw [Category.id_comp]
    _ = 𝟙 _ := Iso.hom_inv_id _

end HodgeAtoms
