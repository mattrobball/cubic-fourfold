module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A point of a quotient torsor is the image of the marked section of any
trivialization over the same point of the cone. The arrow lies over the
projection of the given point, which need not be an identity. -/
theorem quotientSlice_lift_section {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] [Smooth A.hom]
    (z x : (quotientSlice A C).CoGrothendieck)
    (s : z.base ⟶ z.fiber.E) (hs : s ≫ z.fiber.π = 𝟙 z.base)
    (t : z.base ⟶ x.fiber.E) (ht : s ≫ z.fiber.eps = t ≫ x.fiber.eps) :
    ∃ f : z ⟶ x, f.base = t ≫ x.fiber.π ∧ s ≫ normalQuotientCarrierMap f = t := by
  let p := t ≫ x.fiber.π
  let y := QuotientStack.pullbackObj p x.fiber
  let u : z.base ⟶ y.E :=
    pullback.lift t (𝟙 z.base) (show t ≫ x.fiber.π = 𝟙 z.base ≫ p from (Category.id_comp p).symm)
  have hu : u ≫ y.π = 𝟙 z.base := pullback.lift_snd _ _ _
  have hf : u ≫ pullback.fst x.fiber.π p = t := pullback.lift_fst _ _ _
  have he : s ≫ z.fiber.eps = u ≫ y.eps := by
    change s ≫ z.fiber.eps = u ≫ pullback.fst x.fiber.π p ≫ x.fiber.eps
    rw [← Category.assoc, hf, ht]
  let e := quotientStackObjIsoOfSections z.fiber y s hs u hu he
  have hsec : s ≫ e.hom.u = u :=
    quotientStackObjIsoOfSections_hom_u_section z.fiber y s hs u hu he
  refine ⟨⟨p, e.hom⟩, rfl, ?_⟩
  change s ≫ e.hom.u ≫ pullback.fst x.fiber.π p = t
  rw [← Category.assoc, hsec, hf]

end HodgeAtoms.Stack
