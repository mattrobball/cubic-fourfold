module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cocycle_faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff_faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.unit_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff_unit
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_face

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- The face comparison of a tensor product, read after splitting the pullbacks. -/
theorem monoidalFaceTensor_split
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {F G : C ⥤ D} {K : D ⥤ E} {P A : C ⥤ E}
    [F.Monoidal] [G.Monoidal] [K.Monoidal] [P.Monoidal] [A.Monoidal]
    (p : F ⋙ K ≅ P) (a : G ⋙ K ≅ A)
    [NatTrans.IsMonoidal p.hom] [NatTrans.IsMonoidal a.hom]
    {X Y : C} (x : F.obj X ⟶ G.obj X) (y : F.obj Y ⟶ G.obj Y)
    (z : F.obj (X ⊗ Y) ⟶ G.obj (X ⊗ Y))
    (hz : μ F X Y ≫ z = (x ⊗ₘ y) ≫ μ G X Y) :
    K.map z ≫ a.hom.app (X ⊗ Y) ≫ δ A X Y =
      p.hom.app (X ⊗ Y) ≫ δ P X Y ≫
        ((p.inv.app X ≫ K.map x ≫ a.hom.app X) ⊗ₘ
         (p.inv.app Y ≫ K.map y ≫ a.hom.app Y)) := by
  have h := monoidalFaceTensor p a x y z hz
  apply (cancel_epi (p.inv.app (X ⊗ Y))).mp
  apply (cancel_epi (μ P X Y)).mp
  have h' := congrArg (· ≫ δ A X Y) h
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h'
  rw [h', Iso.inv_hom_id_app_assoc, Functor.Monoidal.μ_δ_assoc]

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal

set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "K[" f "," hS "," hX "]" =>
  ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism f hS hX)

/-- The cocycle law passes to a comparison on a tensor product. -/
theorem dmDerivedCocycleIso_tensor
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {i j k : StackInGroupoids.Hom Z Y}
    (h₀ : j.vcomp p = i.vcomp p) (h₁ : i.vcomp a = k.vcomp p) (h₂ : k.vcomp a = j.vcomp a)
    (E F : DerivedCategory.{u + 1} (Mod[X]))
    (x : (K[p,hX,hY]).obj E ≅ (K[a,hX,hY]).obj E)
    (y : (K[p,hX,hY]).obj F ≅ (K[a,hX,hY]).obj F)
    (z : (K[p,hX,hY]).obj (E ⊗ F) ≅ (K[a,hX,hY]).obj (E ⊗ F))
    (hz : μ (K[p,hX,hY]) E F ≫ z.hom = (x.hom ⊗ₘ y.hom) ≫ μ (K[a,hX,hY]) E F)
    (hx : (dmStackDerivedPullback j hY hZ).mapIso x =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance h₀ h₁ h₂ E x)
    (hy : (dmStackDerivedPullback j hY hZ).mapIso y =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance h₀ h₁ h₂ F y) :
    (dmStackDerivedPullback j hY hZ).mapIso z =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
        h₀ h₁ h₂ (E ⊗ F) z := by
  have face : ∀ (l : StackInGroupoids.Hom Z Y) (r s : StackInGroupoids.Hom Z X)
      (e : l.vcomp p = r) (e' : l.vcomp a = s),
      (dmStackDerivedPullback l hY hZ).map z.hom ≫
        (dmEtaleDerivedTriangleComparison a l s (eqToIso e') hY hX hZ).hom.app (E ⊗ F) ≫
          δ (K[s,hX,hZ]) E F =
      (dmEtaleDerivedTriangleComparison p l r (eqToIso e) hY hX hZ).hom.app (E ⊗ F) ≫
        δ (K[r,hX,hZ]) E F ≫
        (((dmEtaleDerivedTriangleComparison p l r (eqToIso e) hY hX hZ).inv.app E ≫
          (dmStackDerivedPullback l hY hZ).map x.hom ≫
          (dmEtaleDerivedTriangleComparison a l s (eqToIso e') hY hX hZ).hom.app E) ⊗ₘ
         ((dmEtaleDerivedTriangleComparison p l r (eqToIso e) hY hX hZ).inv.app F ≫
          (dmStackDerivedPullback l hY hZ).map y.hom ≫
          (dmEtaleDerivedTriangleComparison a l s (eqToIso e') hY hX hZ).hom.app F)) := by
    intro l r s e e'
    have := dmEtaleDerivedTriangleComparison_isMonoidal p l r (eqToIso e) hY hX hZ
    have := dmEtaleDerivedTriangleComparison_isMonoidal a l s (eqToIso e') hY hX hZ
    exact monoidalFaceTensor_split (F := K[p,hX,hY]) (G := K[a,hX,hY]) (K := K[l,hY,hZ])
      (P := K[r,hX,hZ]) (A := K[s,hX,hZ])
      (dmEtaleDerivedTriangleComparison p l r (eqToIso e) hY hX hZ)
      (dmEtaleDerivedTriangleComparison a l s (eqToIso e') hY hX hZ) x.hom y.hom z.hom hz
  refine dmDerivedCocycleIso_of_faces hX hY hZ h₀ h₁ h₂ rfl h₀ rfl h₁.symm h₂ rfl (E ⊗ F) z
    (δ (K[i.vcomp p,hX,hZ]) E F) (δ (K[i.vcomp a,hX,hZ]) E F) (δ (K[j.vcomp a,hX,hZ]) E F)
    _ _ _ ?_ (face i _ _ rfl rfl) (face j _ _ h₀ rfl) (face k _ _ h₁.symm h₂)
  rw [tensorHom_comp_tensorHom,
    dmDerivedCocycleIso_triangle hX hY hZ h₀ h₁ h₂ rfl h₀ rfl h₁.symm h₂ rfl E x hx,
    dmDerivedCocycleIso_triangle hX hY hZ h₀ h₁ h₂ rfl h₀ rfl h₁.symm h₂ rfl F y hy]

/-- The unit law passes to a comparison on a tensor product. -/
theorem dmDerivedUnitIso_tensor
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    (hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (E F : DerivedCategory.{u + 1} (Mod[X]))
    (x : (K[p,hX,hY]).obj E ≅ (K[a,hX,hY]).obj E)
    (y : (K[p,hX,hY]).obj F ≅ (K[a,hX,hY]).obj F)
    (z : (K[p,hX,hY]).obj (E ⊗ F) ≅ (K[a,hX,hY]).obj (E ⊗ F))
    (hz : μ (K[p,hX,hY]) E F ≫ z.hom = (x.hom ⊗ₘ y.hom) ≫ μ (K[a,hX,hY]) E F)
    (hx : (dmStackDerivedPullback d hY hX).mapIso x =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha E)
    (hy : (dmStackDerivedPullback d hY hX).mapIso y =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha F) :
    (dmStackDerivedPullback d hY hX).mapIso z =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha (E ⊗ F) := by
  have := dmEtaleDerivedTriangleComparison_isMonoidal p d _ (eqToIso hp) hY hX hX
  have := dmEtaleDerivedTriangleComparison_isMonoidal a d _ (eqToIso ha) hY hX hX
  refine dmDerivedUnitIso_of_face hX hY hp ha (E ⊗ F) z
    (δ (K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]) E F) ?_
  have h := monoidalFaceTensor_split (F := K[p,hX,hY]) (G := K[a,hX,hY]) (K := K[d,hY,hX])
      (P := K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
      (A := K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX])
      (dmEtaleDerivedTriangleComparison p d _ (eqToIso hp) hY hX hX)
      (dmEtaleDerivedTriangleComparison a d _ (eqToIso ha) hY hX hX) x.hom y.hom z.hom hz
  refine h.trans ?_
  have ex := dmDerivedUnitIso_triangle hX hY hp ha E x hx
  have ey := dmDerivedUnitIso_triangle hX hY hp ha F y hy
  refine congrArg (fun t => _ ≫ δ (K[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor,hX,hX]) E F ≫ t)
    ((congrArg₂ (fun s t => s ⊗ₘ t) ex ey).trans (id_tensorHom_id _ _)) |>.trans ?_
  exact congrArg (fun t => _ ≫ t) (Category.comp_id _)

end HodgeAtoms
