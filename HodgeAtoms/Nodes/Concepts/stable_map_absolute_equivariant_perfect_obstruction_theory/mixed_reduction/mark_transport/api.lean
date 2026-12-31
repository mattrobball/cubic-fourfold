module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.descent_morphism_across_marked_overlap
public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
import all HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
/-- An equivariant change of presentation on the original stack preserves the overlap marking. -/
theorem dmTorsorObjectMarking_postcomp {P Z : StackInGroupoids.{u}}
    {action : DmStackGroupAction (G := G) X.X X.toBase}
    {hX : IsDeligneMumford X.X}
    {hGX : IsDeligneMumford (groupSchemeActionProduct G X).X}
    {ht : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X.X)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (O : DmTorsorActionOverlap q p action)
    {E : DerivedCategory (DifferentialStackModules Z)}
    {U V : DerivedCategory (DifferentialStackModules X.X)}
    {dU : EquivariantActionGroupoidDescent S G hX action U hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _)}
    (jE : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj U)
    (h : DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht jE dU) (i : U ≅ V)
    {dV : EquivariantActionGroupoidDescent S G hX action V hGX (smallEtaleHasDerivedCategory _)
      ht (smallEtaleHasDerivedCategory _)}
    (hi : IsEquivariantDerivedHom hX action dU dV i.hom) :
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX ht
      (jE ≪≫ (dmStackDerivedPullback p hX hP).mapIso i) dV := by
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford q q hP hZ hP
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  let F := dmStackDerivedPullback p hX hP
  let A := dmStackDerivedPullback a hP hR
  let B := dmStackDerivedPullback b hP hR
  let D := dmStackDerivedPullback O.transition hGX hR
  let L := dmStackDerivedPullback s hX hGX
  let K := dmStackDerivedPullback action.smul hX hGX
  unfold DmEquivariantTorsorObjectMarking at h ⊢
  have eq : (A.map jE.hom ≫ ca.hom.app U) ≫ D.map dU.descentIso.hom =
      θ.hom.app E ≫ B.map jE.hom ≫ cb.hom.app U := h.w
  have na : A.map (F.map i.hom) ≫ ca.hom.app V = ca.hom.app U ≫ D.map (L.map i.hom) :=
    ca.hom.naturality i.hom
  have nb : B.map (F.map i.hom) ≫ cb.hom.app V = cb.hom.app U ≫ D.map (K.map i.hom) :=
    cb.hom.naturality i.hom
  have hm : L.map i.hom ≫ dV.descentIso.hom = dU.descentIso.hom ≫ K.map i.hom :=
    (isEquivariantDerivedHom_iff _ _ _ _ _).mp hi
  constructor
  change (A.map (jE.hom ≫ F.map i.hom) ≫ ca.hom.app V) ≫ D.map dV.descentIso.hom =
    θ.hom.app E ≫ B.map (jE.hom ≫ F.map i.hom) ≫ cb.hom.app V
  rw [A.map_comp, B.map_comp, Category.assoc (A.map _), na, Category.assoc (B.map _), nb,
    Category.assoc, Category.assoc, ← D.map_comp, hm, D.map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ D.map (K.map i.hom)) eq

end HodgeAtoms

namespace HodgeAtoms
set_option cleanup.letToHave false
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {M : StackOver S}
variable {actM : DmStackGroupAction (G := G) M.X M.toBase}

variable (hM : IsDeligneMumford M.X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- Pull the source descent of an equivariant map across an isomorphism. -/
theorem transportedDescent_markedArrow
    (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
    {E₁ W K : DerivedCategory.{u+1} (DifferentialStackModules M.X)}
    (dL : EquivariantActionGroupoidDescent S G hM actM K
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (e : E₁ ≅ W) (φ : W ⟶ K) (f : E₁ ⟶ K) (hf : e.hom ≫ φ = f)
    (dW : EquivariantActionGroupoidDescent S G hM actM W
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (he : IsEquivariantDerivedHom hM actM dW dL φ) :
    ∃ dE : EquivariantActionGroupoidDescent S G hM actM E₁
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _),
      IsEquivariantDerivedHom hM actM dE dL f ∧ IsEquivariantDerivedHom hM actM dW dE e.inv := by
  obtain ⟨dE, hd⟩ := exists_transportedDescent hM actM dW e
  refine ⟨dE, ?_, ?_⟩
  case refine_2 =>
    rw [isEquivariantDerivedHom_iff, hd]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [isEquivariantDerivedHom_iff] at he ⊢
  rw [← hf, hd, Functor.map_comp, Category.assoc, he]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]

end HodgeAtoms
