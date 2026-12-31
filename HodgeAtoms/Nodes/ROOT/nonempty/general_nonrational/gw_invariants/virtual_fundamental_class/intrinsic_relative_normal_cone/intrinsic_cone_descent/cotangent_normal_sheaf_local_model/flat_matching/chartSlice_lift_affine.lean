module
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover

public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Points of inverse images of representables on an étale slice locally
lift to objects represented by affine schemes. -/
theorem chartSlice_lift_affine {X : SchPseudofunctor.{0}} {Z : AlgebraicSpaceEtaleObject X}
    {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D}
    (g : GeometricMorphism ((etaleTopology X).over Z) K) {V : Over Z} {U : D}
    (p : (g.L.obj ((presheafToSheaf ((etaleTopology X).over Z) (Type 1)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ R ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), R f →
      ∃ (V' : Over Z) (a : V' ⟶ V), IsAffineEtaleObject V'.left ∧
      ∃ p' : (g.L.obj ((presheafToSheaf ((etaleTopology X).over Z) (Type 1)).obj (yoneda.obj V'))).obj.obj (op U'),
        (g.L.map ((presheafToSheaf ((etaleTopology X).over Z) (Type 1)).map (yoneda.map a))).hom.app (op U') p' =
          (g.L.obj ((presheafToSheaf ((etaleTopology X).over Z) (Type 1)).obj (yoneda.obj V))).obj.map f.op p := by
  let S : Sieve V := Sieve.generate fun W _ => IsAffineEtaleObject W.left
  have hS : S ∈ (etaleTopology X).over Z V := by
    rw [GrothendieckTopology.mem_over_iff]
    refine (etaleTopology X).superset_covering ?_ (affineEtale_coversByProperty X V.left)
    rintro W k ⟨A, i, j, hA, rfl⟩
    let B : Over Z := Over.mk (j ≫ V.hom)
    let v : B ⟶ V := Over.homMk j
    exact ⟨B, v, i, Sieve.le_generate _ _ _ hA, rfl⟩
  obtain ⟨R, hR, h⟩ := inverseImage_representable_locally_lifts g hS p
  refine ⟨R, hR, ?_⟩
  intro U' f hf
  obtain ⟨V', m', ⟨W, i, m, hW, rfl⟩, p', hp'⟩ := h f hf
  refine ⟨W, m, hW, (g.L.map
    ((presheafToSheaf ((etaleTopology X).over Z) (Type 1)).map (yoneda.map i))).hom.app (op U') p', ?_⟩
  rw [← hp']
  simp only [Functor.map_comp]
  rfl

end HodgeAtoms.Stack
