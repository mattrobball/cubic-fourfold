module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.def.stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A map from the trivial torsor is determined by the image of the unit section. -/
theorem trivialTorsorSection_ext {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {U : Over S} {y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (a b : (trivialTorsorFunctor G).obj U ⟶ y)
    (h : (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map a).hom =
      (trivialTorsorPointedFamily G).sec U ≫ ((torsorTotalSpace G).map b).hom) : a = b := by
  let x := (trivialTorsorFunctor G).obj U
  have e : x.base = U := Functor.congr_obj (trivialTorsorFunctor_forget G) U
  let s := (trivialTorsorPointedFamily G).sec U
  let t := eqToHom e.symm ≫ s ≫ ((torsorTotalSpace G).map a).hom
  have hu := trivialTorsorFunctor_existsUnique_hom G y (t ≫ y.fiber.π) t rfl e
  have mark (f : x ⟶ y) (hf : s ≫ ((torsorTotalSpace G).map f).hom = eqToHom e ≫ t) :
      f.base = eqToHom e ≫ t ≫ y.fiber.π := by
    rw [← Category.assoc, ← hf, Category.assoc, torsorTotalSpace_map_π,
      ← Category.assoc, (trivialTorsorPointedFamily G).sec_π U, Category.id_comp]
  have ha : s ≫ ((torsorTotalSpace G).map a).hom = eqToHom e ≫ t := by
    simp only [t, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact hu.unique ⟨mark a ha, ha⟩ ⟨mark b (h.symm.trans ha), h.symm.trans ha⟩

end HodgeAtoms
