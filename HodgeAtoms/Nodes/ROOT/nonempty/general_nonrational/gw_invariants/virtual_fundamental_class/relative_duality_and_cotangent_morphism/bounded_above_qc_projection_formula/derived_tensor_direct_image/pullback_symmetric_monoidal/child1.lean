module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles_public.modulePullbackDirectImageTriangles

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For every ringed-topos morphism φ : (Sh(D, K), S) → (Sh(C, J), R), the adjunction between ordinary module pullback modulePullback R S φ and ordinary module direct image moduleDirectImage φ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1"]
noncomputable def modulePullbackDirectImageAdjunction
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    modulePullback R S φ ⊣ moduleDirectImage φ :=
  Adjunction.mkOfUnitCounit
    { unit := modulePullbackDirectImageUnit R S φ
      counit := modulePullbackDirectImageCounit R S φ
      left_triangle := (modulePullbackDirectImageTriangles R S φ).1
      right_triangle := (modulePullbackDirectImageTriangles R S φ).2 }

end CategoryTheory.Sheaf
