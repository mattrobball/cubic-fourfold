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

theorem connecting (h : CoherentConeMap f d a b c) :
    c ≫ Q.map (mappingCone.triangle d).mor₃ ≫ (Q.commShiftIso (1:ℤ)).hom.app X =
    Q.map (mappingCone.triangle f).mor₃ ≫ (Q.commShiftIso (1:ℤ)).hom.app K ≫ a⟦(1:ℤ)⟧' := by
  induction h with
  | ofHomotopy H =>
    rw [← Category.assoc, mappingCone.triangleMapOfHomotopy_comm₃_map H Q,
      Category.assoc, Q.commShiftIso_hom_naturality]
    rfl
  | comp _ _ ih ik => rw [Category.assoc,ik,← Category.assoc,← Category.assoc,
      Category.assoc _ (Q.map _),ih, Category.assoc,Category.assoc, Functor.map_comp]
  | @inv _ _ _ _ _ _ a b c h _ _ _ ih =>
    rw [← cancel_epi c, IsIso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc c,ih,Category.assoc,Category.assoc,← Functor.map_comp,
      IsIso.hom_inv_id,CategoryTheory.Functor.map_id]
    simp

end HodgeAtoms.CoherentConeMap
