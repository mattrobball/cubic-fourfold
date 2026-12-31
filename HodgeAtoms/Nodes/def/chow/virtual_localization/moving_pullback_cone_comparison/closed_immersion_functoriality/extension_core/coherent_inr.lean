module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_cone_map
public section
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)}

theorem inr (h : CoherentConeMap f d a b c) :
    Q.map (mappingCone.inr f) ≫ c = b ≫ Q.map (mappingCone.inr d) := by
  induction h with
  | ofHomotopy H => exact mappingCone.triangleMapOfHomotopy_comm₂_map H Q
  | comp _ _ ih ik => rw [← Category.assoc, ih, Category.assoc, ik, Category.assoc]
  | @inv _ _ _ _ _ _ a b c h _ _ _ ih =>
    rw [← cancel_epi b, IsIso.hom_inv_id_assoc, ← Category.assoc, ← ih,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem comm (h : CoherentConeMap f d a b c) :
    Q.map f ≫ b = a ≫ Q.map d := by
  induction h with
  | ofHomotopy H => rw [← Functor.map_comp, ← Functor.map_comp, Q_map_eq_of_homotopy B H]
  | comp _ _ ih ik => rw [← Category.assoc, ih, Category.assoc, ik, Category.assoc]
  | @inv _ _ _ _ _ _ a b c h _ _ _ ih =>
    rw [← cancel_epi a, IsIso.hom_inv_id_assoc, ← Category.assoc, ← ih,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end HodgeAtoms.CoherentConeMap
