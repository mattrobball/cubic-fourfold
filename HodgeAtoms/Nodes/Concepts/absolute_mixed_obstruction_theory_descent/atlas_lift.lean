module
public import TauCeti.AlgebraicGeometry.Stack.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
/-- Transport the comparison along the two composite total functors, keeping
the specified components after applying the fully faithful functor. -/
private theorem mixedAtlasLiftTotal {D B Q : SchPseudofunctor.{0}}
    {C : Type*} [Category* C] (W : Q.CoGrothendieck ⥤ C) [W.Full] [W.Faithful]
    (a b : D ⟶ B) (A : B ⟶ Q)
    (e : map a ⋙ map A ⋙ W ≅ map b ⋙ map A ⋙ W) :
    ∃ c : a ≫ A ≅ b ≫ A, ∀ z : D.CoGrothendieck,
      W.map (totalModificationComponent c z).hom = e.hom.app z := by
  let r (f : D ⟶ B) : map (f ≫ A) ⋙ W ≅ map f ⋙ map A ⋙ W :=
    Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso f A) W ≪≫
      Functor.associator _ _ _
  obtain ⟨c, hc⟩ := exists_strongTransIso_of_total_comp W
    (u := a ≫ A) (v := b ≫ A) (r a ≪≫ e ≪≫ (r b).symm)
  refine ⟨c, fun z => ?_⟩
  rw [hc]
  simp [r, Pseudofunctor.CoGrothendieck.mapCompIso]
  erw [W.map_id, Category.comp_id]

theorem mixedAtlasLiftMarked {D B Q : SchPseudofunctor.{0}}
    {C : Type*} [Category* C] {Y : Type*} [Category* Y]
    (W : Q.CoGrothendieck ⥤ C) [W.Full] [W.Faithful]
    (a b : D ⟶ B) (A : B ⟶ Q) (I : B.CoGrothendieck ⥤ Y) (N : Y ⥤ C)
    (eK : map A ⋙ W ≅ I ⋙ N) (α : (map a ⋙ I) ⋙ N ≅ (map b ⋙ I) ⋙ N) :
    ∃ c : a ≫ A ≅ b ≫ A, ∀ z : D.CoGrothendieck,
      W.map (totalModificationComponent c z).hom =
        eK.hom.app ((map a).obj z) ≫ α.hom.app z ≫ eK.inv.app ((map b).obj z) := by
  let e := Functor.isoWhiskerLeft (map a) eK ≪≫
      (Functor.associator (map a) I N).symm ≪≫ α ≪≫
      Functor.associator (map b) I N ≪≫ Functor.isoWhiskerLeft (map b) eK.symm
  obtain ⟨c, hc⟩ := mixedAtlasLiftTotal W a b A e
  refine ⟨c, fun z => ?_⟩
  rw [hc]
  simp only [e, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Iso.symm_hom, Category.id_comp]
end
end HodgeAtoms
