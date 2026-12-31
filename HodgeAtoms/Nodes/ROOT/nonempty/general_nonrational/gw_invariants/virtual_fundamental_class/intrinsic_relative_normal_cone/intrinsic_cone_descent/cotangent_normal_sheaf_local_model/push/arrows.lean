module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientCarrierMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.lift_section

public section
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms.Stack

variable {U : Scheme.{0}} {A C : Over U} [GrpObj A] [ModObj A C]

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_carrier_smul {x y : (quotientSlice A C).CoGrothendieck}
    (f : x ⟶ y) {T : Over U} (v : T ⟶ A) (e : T ⟶ x.fiber.E) :
    letI := x.fiber.act
    letI := y.fiber.act
    (lift v e ≫ γ[A, x.fiber.E]) ≫ normalQuotientCarrierMap f =
      lift v (e ≫ normalQuotientCarrierMap f) ≫ γ[A, y.fiber.E] := by
  let _ := x.fiber.act
  let _ := y.fiber.act
  let b := QuotientStack.pullbackObj f.base y.fiber
  let _ : ModObj A (pullback y.fiber.π f.base) := b.act
  let m : x.fiber ⟶ b := f.fiber
  have : IsModHom A m.u := m.equivariant
  have : IsModHom A (pullback.fst y.fiber.π f.base) := by
    refine { smul_hom := ?_ }
    change pullbackSMul y.fiber.π f.base y.fiber.isTorsor.actOver ≫ pullback.fst _ _ = _
    exact pullback.lift_fst _ _ _
  have : IsModHom A (normalQuotientCarrierMap f) := by
    change IsModHom A (m.u ≫ pullback.fst y.fiber.π f.base)
    infer_instance
  have h : γ[A, x.fiber.E] ≫ normalQuotientCarrierMap f =
      (A ◁ normalQuotientCarrierMap f) ≫ γ[A, y.fiber.E] := IsModHom.smul_hom
  rw [Category.assoc, h, lift_whiskerLeft_assoc]

variable [Smooth A.hom]

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_marked_ext {x y : (quotientSlice A C).CoGrothendieck}
    {T : Over U} (s : T ⟶ x.fiber.E) (hs : IsIso (s ≫ x.fiber.π))
    (f g : x ⟶ y) (h : s ≫ normalQuotientCarrierMap f = s ≫ normalQuotientCarrierMap g) :
    f = g := by
  have hb : f.base = g.base := by
    apply (cancel_epi (s ≫ x.fiber.π)).mp
    rw [Category.assoc, Category.assoc, ← (normalQuotientCarrierMap_laws f).1,
      ← (normalQuotientCarrierMap_laws g).1, ← Category.assoc s _ y.fiber.π, h, Category.assoc]
  let b := asIso (s ≫ x.fiber.π)
  have hp : (b.inv ≫ s) ≫ x.fiber.π = 𝟙 _ :=
    (Category.assoc _ _ _).trans b.inv_hom_id
  rcases f with ⟨p, m⟩
  rcases g with ⟨q, n⟩
  change p = q at hb
  subst q
  let u : x.fiber ⟶ QuotientStack.pullbackObj p y.fiber := m
  let w : x.fiber ⟶ QuotientStack.pullbackObj p y.fiber := n
  have he : s ≫ u.u = s ≫ w.u := by
    apply (IsPullback.of_hasPullback y.fiber.π p).hom_ext
    · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (u.overT.trans w.overT.symm)).trans
        (Category.assoc _ _ _).symm)
  have huv : u = w := quotientStackHom_ext_of_section (b.inv ≫ s) hp
    (by rw [Category.assoc, Category.assoc, he])
  change (⟨p, u⟩ : x ⟶ y) = ⟨p, w⟩
  rw [huv]

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_marked_lift {x y : (quotientSlice A C).CoGrothendieck}
    {T : Over U} (s : T ⟶ x.fiber.E) (hs : IsIso (s ≫ x.fiber.π))
    (t : T ⟶ y.fiber.E) (h : s ≫ x.fiber.eps = t ≫ y.fiber.eps) :
    ∃ f : x ⟶ y, s ≫ normalQuotientCarrierMap f = t := by
  let b := asIso (s ≫ x.fiber.π)
  have hp : (b.inv ≫ s) ≫ x.fiber.π = 𝟙 _ :=
    (Category.assoc _ _ _).trans b.inv_hom_id
  obtain ⟨f, _, hf⟩ := quotientSlice_lift_section x y (b.inv ≫ s) hp (b.inv ≫ t)
    (by rw [Category.assoc, h, Category.assoc])
  exact ⟨f, (cancel_epi b.inv).mp ((Category.assoc _ _ _).symm.trans hf)⟩

end HodgeAtoms.Stack
