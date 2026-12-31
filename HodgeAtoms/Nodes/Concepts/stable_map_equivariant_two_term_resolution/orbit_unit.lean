module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- For functors P and A followed by U and comparisons α and β of these composites with I and J, let b and l be isomorphisms between P and A at B and F. The U-image of the conjugate of A(v) equals the U-image of P(w) exactly when the transported U-images of b and l intertwine I(w) and J(v). -/
theorem conjugationEqIffPullbackSquare {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P A : C ⥤ D) (U : D ⥤ E) {I J : C ⥤ E}
    (α : P ⋙ U ≅ I) (β : A ⋙ U ≅ J)
    {B F : C} (b : P.obj B ≅ A.obj B) (l : P.obj F ≅ A.obj F) (v w : B ⟶ F) :
    U.map (b.hom ≫ A.map v ≫ l.inv) = U.map (P.map w) ↔
    (α.inv.app B ≫ U.map b.hom ≫ β.hom.app B) ≫ J.map v =
      I.map w ≫ α.inv.app F ≫ U.map l.hom ≫ β.hom.app F := by
  have h := β.hom.naturality v
  have k := α.inv.naturality w
  rw [Functor.comp_map] at h k
  rw [Category.assoc, Category.assoc, ← h, ← Category.assoc (I.map w), k]
  simp only [Category.assoc, cancel_epi, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc (U.map (P.map w)), cancel_mono]
  rw [← cancel_mono (U.map l.hom)]
  simp only [Category.assoc, ← U.map_comp, Iso.inv_hom_id, Category.comp_id]

/-- For a family K of endofunctors and equal indices i, j and k with K(k) isomorphic to the identity, a pair of arrows between the i and j images of B and F heterogeneously equal to identities at k intertwines K(j)(v) and K(i)(w) exactly when v equals w. -/
theorem unitPullbackSquareIff {C : Type*} [Category* C] {I : Type*}
    (K : I → C ⥤ C) {i j k : I} (hi : k = i) (hj : j = k) (e : K k ≅ 𝟭 C)
    {B F : C} (v w : B ⟶ F) {x : (K i).obj B ⟶ (K j).obj B}
    {y : (K i).obj F ⟶ (K j).obj F}
    (hx : HEq x (𝟙 ((K k).obj B))) (hy : HEq y (𝟙 ((K k).obj F))) :
    x ≫ (K j).map v = (K i).map w ≫ y ↔ v = w := by
  subst i j
  rw [eq_of_heq hx, eq_of_heq hy, Category.id_comp, Category.comp_id,
    ← cancel_mono (e.hom.app F), e.hom.naturality, e.hom.naturality,
    cancel_epi, Functor.id_map, Functor.id_map]

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a smooth affine group of finite presentation acting on a complex DM stack with DM action and triple products, evaluation of a conjugated morphism of linearized modules along the unit agrees with evaluation of a projected morphism exactly when the two original morphisms agree. -/
theorem dmOrbitUnit {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    let L := DmStackModuleLinearization S T.X hX a hp ht
    let U := dmModulePullback a.unitMap hp hX
    ∀ {B F : DifferentialStackModules X.X} (b : L B) (l : L F) (v w : B ⟶ F),
      U.map (b.lin.hom ≫ A.map v ≫ l.lin.inv) = U.map (P.map w) ↔ v = w := by
  intro S _R P A L U B F b l v w
  have h := unitPullbackSquareIff (fun k : StackInGroupoids.Hom X.X X.X =>
      dmModulePullback k hX hX) a.unitMap_snd.symm a.one_smul (dmModulePullbackId hX) v w
    (twoTermUnitLaw_pullbackHom hX a hp b.lin b.unit)
    (twoTermUnitLaw_pullbackHom hX a hp l.lin l.unit)
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def] at h
  exact (conjugationEqIffPullbackSquare P A U
    (dmModulePullbackComp a.unitMap (groupSchemeActionProjectionPseudofunctor T.X X) hX hp hX)
    (dmModulePullbackComp a.unitMap a.smul hX hp hX) b.lin l.lin v w).trans h

end HodgeAtoms
