module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import StacksFrontier.AlgebraicGeometry.Topologies.InverseImageArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app

public section

open CategoryTheory Opposite Limits
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Evaluating the geometric unit at a point of a pulled-back representable
is inverse image of the sheafified Yoneda section. -/
@[blueprint "geometric_unit_yoneda_section_eval"]
theorem geometricUnit_yonedaSection_eval (g : GeometricMorphism J K) (A : Sheaf J (Type w)) (V : C) (U : D)
    (x : A.obj.obj (op V))
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ((g.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm ((g.adj.unit.app A).hom.app (op V) x)))).hom.app (op U) p =
      (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm x))).hom.app (op U) p := by
  let q := ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  have hn : ((sheafificationAdjunction J (Type w)).homEquiv _ (g.R.obj (g.L.obj A))).symm
      (yonedaEquiv.symm ((g.adj.unit.app A).hom.app (op V) x)) = q ≫ g.adj.unit.app A := by
    dsimp only [q]
    rw [← yonedaEquiv_symm_naturality_right, ← Adjunction.homEquiv_naturality_right_symm]
    rfl
  have hu : (g.adj.homEquiv A (g.L.obj A)).symm (g.adj.unit.app A) = 𝟙 _ :=
    Stacks.CategoryTheory.Adjunction.homEquiv_symm_unit_app g.adj A
  rw [hn, g.adj.homEquiv_naturality_left_symm, hu, Category.comp_id]


/-- The geometric unit evaluated at a section of the site functor is obtained
by pulling back the sheafified Yoneda map for the original section. -/
@[blueprint "f_u_geometric_unit_section_eval"]
theorem f_u_geometricUnit_section_eval
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (hs : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (A : Sheaf J (Type w)) (c : C) (d : D)
    (x : A.obj.obj (op c)) (z : (u.obj c).obj.obj (op d)) :
    let geom := f_u J K u hs
    let η := inverse_image_sheafified_representable J K u hs c
    let t : u.obj c ⟶ geom.L.obj A := (geom.adj.unit.app A).hom.app (op c) x
    t.hom.app (op d) z =
      (geom.L.map (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
        (yonedaEquiv.symm x))).hom.app (op d) (η.inv.hom.app (op d) z) := by
  intro geom η t
  let p := η.inv.hom.app (op d) z
  have hp := geometricUnit_yonedaSection_eval geom A c d x p
  have he := (f_u_representable_eval J K u hs).2 (geom.L.obj A) c t
  have hz := congrArg (fun k => k.hom.app (op d) z) he
  exact hz.symm.trans hp

/-- A geometric mate acts on a site section by evaluating its inverse-image map
at the corresponding point of the pulled-back sheafified representable. -/
@[blueprint "f_u_mate_section_eval"]
theorem f_u_mate_section_eval
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (hs : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (A : Sheaf J (Type w)) (B : Sheaf K (Type w))
    (a : A ⟶ (f_u J K u hs).R.obj B)
    (b : (f_u J K u hs).L.obj A ⟶ B)
    (h : a = (f_u J K u hs).adj.homEquiv A B b)
    (c : C) (d : D) (x : A.obj.obj (op c)) (z : (u.obj c).obj.obj (op d)) :
    let geom := f_u J K u hs
    let η := inverse_image_sheafified_representable J K u hs c
    (a.hom.app (op c) x).hom.app (op d) z =
      b.hom.app (op d)
        ((geom.L.map (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm x))).hom.app (op d) (η.inv.hom.app (op d) z)) := by
  intro geom η
  have hg := f_u_geometricUnit_section_eval J K u hs A c d x z
  have hcomp : (a.hom.app (op c) x).hom.app (op d) z =
      b.hom.app (op d) (((geom.adj.unit.app A).hom.app (op c) x).hom.app (op d) z) := by
    rw [h, geom.adj.homEquiv_unit]
    rfl
  exact hcomp.trans (congrArg (b.hom.app (op d)) hg)

/-- Sectionwise mate evaluation is stable under an explicit identification of
geometric morphisms and the associated inverse-image point. -/
@[blueprint "f_u_mate_section_eval_transport"]
theorem f_u_mate_section_eval_transport
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (hs : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (g : GeometricMorphism J K) (hg : g = f_u J K u hs)
    (A : Sheaf J (Type w)) (B : Sheaf K (Type w))
    (a : A ⟶ (f_u J K u hs).R.obj B) (b : g.L.obj A ⟶ B)
    (h : HEq a (g.adj.homEquiv A B b))
    (c : C) (d : D) (x : A.obj.obj (op c)) (z : (u.obj c).obj.obj (op d))
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj c))).obj.obj (op d))
    (hp : HEq p ((inverse_image_sheafified_representable J K u hs c).inv.hom.app (op d) z)) :
    HEq ((a.hom.app (op c) x).hom.app (op d) z)
      (b.hom.app (op d)
        ((g.L.map (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
          (yonedaEquiv.symm x))).hom.app (op d) p)) := by
  subst g
  have h' := eq_of_heq h
  have hp' := eq_of_heq hp
  subst p
  exact heq_of_eq (f_u_mate_section_eval J K u hs A B a b h' c d x z)

end HodgeAtoms.Stack
