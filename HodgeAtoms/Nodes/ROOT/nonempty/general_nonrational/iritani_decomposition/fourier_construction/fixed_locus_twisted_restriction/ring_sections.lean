module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points

public section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w

/-- The section homomorphisms of an inverse image ring comparison
commute with simultaneous restriction in the two sites. -/
theorem bigJFixed_ring_sections {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (a : (ringedInverseImage g).obj A ⟶ B)
    {V V' : C} {U U' : D} (u : V' ⟶ V) (v : U' ⟶ U)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (p' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U'))
    (hp : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map v.op p =
      (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map u))).hom.app (op U') p') :
    A.obj.map u.op ≫ CommRingCat.ofHom (cotangentPulledBackRingSections g a p') =
      CommRingCat.ofHom (cotangentPulledBackRingSections g a p) ≫ B.obj.map v.op := by
  have e {V : C} {U : D}
      (q : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : A.obj.obj (op V)) :
      cotangentPulledBackRingSections g a q x =
        a.hom.app (op U) (cotangentPulledBackRingSections g (𝟙 _) q x) := by
    simpa only [Category.id_comp] using cotangentPulledBackRingSections_comp g (𝟙 _) a V U q x
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change cotangentPulledBackRingSections g a p' (A.obj.map u.op x) =
    B.obj.map v.op (cotangentPulledBackRingSections g a p x)
  rw [e, e p x, ← HodgeAtoms.pulledBackRingSections_restrict g A u v p p' hp]
  exact congrArg (fun m => m (cotangentPulledBackRingSections g (𝟙 _) p x))
    (a.hom.naturality v.op)

end HodgeAtoms.Stack
