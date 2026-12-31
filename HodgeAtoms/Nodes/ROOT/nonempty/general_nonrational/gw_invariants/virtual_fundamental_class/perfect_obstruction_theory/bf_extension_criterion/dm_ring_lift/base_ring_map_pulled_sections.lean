module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

/-!
# The base ring map of a square of ringed topoi on pulled-back sections

In a square of ringed topoi, the ring map from the double inverse image of the structure sheaf takes
the pullback of a section along two successive points to its pullback along the two points of the
other side of the square, when the square takes the first pair of points to the second.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory C']
  [SmallCategory D'] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

set_option backward.isDefEq.respectTransparency false in
/-- The map of a sheafified representable given by a pulled-back section is the map given by the
point followed by the pullback of the map given by the section. -/
private theorem secMap_pulledBack (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}}
    {A' : Sheaf K CommRingCat.{w}} (a : (ringedInverseImage g).obj A ⟶ A') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (z : A.obj.obj (op V)) :
    SecMap K U ((sheafCompose K (forget CommRingCat.{w})).obj A')
        (cotangentPulledBackRingSections g a p z) =
      SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) p ≫
        g.L.map (SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj A) z) ≫
          (sheafCompose K (forget CommRingCat.{w})).map a := by
  let Φ := g.L.map (SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj A) z) ≫
    (sheafCompose K (forget CommRingCat.{w})).map a
  have h₁ : yonedaEquiv.symm (cotangentPulledBackRingSections g a p z) =
      yonedaEquiv.symm p ≫ Φ.hom := by
    apply yonedaEquiv.injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine (pulledBackRingSections_eval g a p z).symm.trans ?_
    refine Eq.trans ?_ (yonedaEquiv_comp (yonedaEquiv.symm p) Φ.hom).symm
    exact congrArg (Φ.hom.app (op U)) (Equiv.apply_symm_apply yonedaEquiv p).symm
  exact (congrArg ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj U)
    ((sheafCompose K (forget CommRingCat.{w})).obj A')).symm h₁).trans
    ((sheafificationAdjunction K (Type w)).homEquiv_naturality_right_symm (yonedaEquiv.symm p) Φ)

set_option backward.isDefEq.respectTransparency false in
/-- In a square of ringed topoi, let `σ`, `τ` be successive points along `f`, `g` and `σ'`, `τ'`
successive points along `h`, `f'`, and suppose that the comparison of the composites takes the first
pair to the second. Then the base ring map takes the section pulled back along `σ` and `τ` to the
section pulled back along `σ'` and `τ'`. -/
@[blueprint "square_base_ring_map_pulled_sections"]
theorem squareBaseRingMap_pulledBackRingSections
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    {V : C} {U : D} {U' : C'} {W : D'}
    (σ : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W))
    (σ' : (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))).obj.obj (op W))
    (H : SecMap K' W (g.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))) τ ≫
        g.geometric.L.map
          (SecMap K U (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ) ≫
        e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) =
      SecMap K' W (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))) τ' ≫
        f'.geometric.L.map
          (SecMap J' U' (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ'))
    (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections g.geometric
        (RingedToposMorphism.squareBaseRingMap f f' h g e).1 τ
        (cotangentPulledBackRingSections f.geometric (𝟙 _) σ z) =
      cotangentPulledBackRingSections f'.geometric (𝟙 _) τ'
        (cotangentPulledBackRingSections h.geometric h.structureMap σ' z) := by
  apply yonedaEquiv.symm.injective
  apply ((sheafificationAdjunction K' (Type w)).homEquiv (yoneda.obj W) _).symm.injective
  have e₁ := secMap_pulledBack g.geometric (RingedToposMorphism.squareBaseRingMap f f' h g e).1 τ
    (cotangentPulledBackRingSections f.geometric (𝟙 _) σ z)
  have e₂ := secMap_pulledBack f'.geometric (𝟙 _) τ'
    (cotangentPulledBackRingSections h.geometric h.structureMap σ' z)
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  have e₃ := secMap_pulledBack f.geometric (𝟙 _) σ z
  have e₄ := secMap_pulledBack h.geometric h.structureMap σ' z
  have e₅ := squareBaseRingMap_forget f f' h g e
  let ℓ := SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj R) z
  have hn := e.toGeometricIso.alpha.hom.naturality ℓ
  let ρ := (sheafCompose J' (forget CommRingCat.{w})).map h.structureMap
  have i₁ : (sheafCompose K (forget CommRingCat.{w})).map
      (𝟙 ((ringedInverseImage f.geometric).obj R)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have i₂ : (sheafCompose K' (forget CommRingCat.{w})).map
      (𝟙 ((ringedInverseImage f'.geometric).obj R')) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have r₁ := (e₃.trans (congrArg (fun k => _ ≫ f.geometric.L.map ℓ ≫ k) i₁)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))
  refine (congrArg₂ (fun a b => SecMap K' W (g.geometric.L.obj
    ((presheafToSheaf K (Type w)).obj (yoneda.obj U))) τ ≫ g.geometric.L.map a ≫ b) r₁ e₅).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => SecMap K' W (f'.geometric.L.obj
    ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))) τ' ≫ f'.geometric.L.map a ≫ b) e₄ i₂).symm
  have n₁ : g.geometric.L.map (f.geometric.L.map ℓ) ≫ e.toGeometricIso.alpha.hom.app _ =
      e.toGeometricIso.alpha.hom.app _ ≫ f'.geometric.L.map (h.geometric.L.map ℓ) := hn
  have H' := congrArg (· ≫ f'.geometric.L.map (h.geometric.L.map ℓ) ≫ f'.geometric.L.map ρ) H
  simp only [Category.assoc] at H'
  simp only [Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ H'
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f'.geometric.L.map ρ) n₁).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Let `e` be an isomorphism from `c` to the composite of `h` and `f'`, and `ρ` a map from the inverse
image along `c` to the inverse image along `f'` given on underlying sheaves by `e` followed by the pullback
of the structure map of `h`. If `e` takes a point `τ` to the point given by `τ'` and `σ'`, then `ρ` takes the
pullback of a section along `τ` to its pullback along `σ'` and `τ'`. -/
theorem compositeRingMap_pulledBackRingSections
    {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (h : RingedToposMorphism R R') (f' : RingedToposMorphism R' S') (c : RingedToposMorphism R S')
    (e : RingedToposMorphism.Iso c (h.comp f'))
    (ρ : (ringedInverseImage c.geometric).obj R ⟶ (ringedInverseImage f'.geometric).obj R')
    (hρ : (sheafCompose K' (forget CommRingCat.{w})).map ρ =
      e.toGeometricIso.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        f'.geometric.L.map ((sheafCompose J' (forget CommRingCat.{w})).map h.structureMap))
    {V : C} {U' : C'} {W : D'}
    (τ : (c.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
    (σ' : (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
    (τ' : (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))).obj.obj (op W))
    (H : SecMap K' W (c.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) τ ≫
        e.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) =
      SecMap K' W (f'.geometric.L.obj ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))) τ' ≫
        f'.geometric.L.map
          (SecMap J' U' (h.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ'))
    (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections c.geometric ρ τ z =
      cotangentPulledBackRingSections f'.geometric (𝟙 _) τ'
        (cotangentPulledBackRingSections h.geometric h.structureMap σ' z) := by
  apply yonedaEquiv.symm.injective
  apply ((sheafificationAdjunction K' (Type w)).homEquiv (yoneda.obj W) _).symm.injective
  have e₁ := secMap_pulledBack c.geometric ρ τ z
  have e₂ := secMap_pulledBack f'.geometric (𝟙 _) τ'
    (cotangentPulledBackRingSections h.geometric h.structureMap σ' z)
  have e₄ := secMap_pulledBack h.geometric h.structureMap σ' z
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  let ℓ := SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj R) z
  let μ := (sheafCompose J' (forget CommRingCat.{w})).map h.structureMap
  have hn : c.geometric.L.map ℓ ≫ e.toGeometricIso.alpha.hom.app _ =
      e.toGeometricIso.alpha.hom.app _ ≫ f'.geometric.L.map (h.geometric.L.map ℓ) :=
    e.toGeometricIso.alpha.hom.naturality ℓ
  have i₂ : (sheafCompose K' (forget CommRingCat.{w})).map
      (𝟙 ((ringedInverseImage f'.geometric).obj R')) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  refine (congrArg (fun b => SecMap K' W (c.geometric.L.obj
    ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) τ ≫ c.geometric.L.map ℓ ≫ b) hρ).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => SecMap K' W (f'.geometric.L.obj
    ((presheafToSheaf J' (Type w)).obj (yoneda.obj U'))) τ' ≫ f'.geometric.L.map a ≫ b) e₄ i₂).symm
  have H' := congrArg (· ≫ f'.geometric.L.map (h.geometric.L.map ℓ) ≫ f'.geometric.L.map μ) H
  simp only [Category.assoc] at H'
  simp only [Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ H'
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f'.geometric.L.map μ) hn).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
