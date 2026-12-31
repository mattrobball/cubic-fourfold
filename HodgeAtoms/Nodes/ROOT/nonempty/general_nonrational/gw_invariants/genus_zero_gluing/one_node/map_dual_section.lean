module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasting
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)


theorem mapDualSectionComparison
    {Y S : Scheme.{0}} {y : Y ⟶ S}
    {M U B C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom C B} {π : StackInGroupoids.Hom U M} {ρ : StackInGroupoids.Hom U C}
    {e : Cell(U, B; π.vcomp p, ρ.vcomp q)} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {h : StackInGroupoids.Hom C (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    (hS : IsAlgebraicStack (schemeStack S))
    (d : StackInGroupoids.Hom B (schemeStack S)) (hd : Cell(C, schemeStack S; q.vcomp d, h))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation ρ)
    [hc : IsIso (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val]
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    (r : StackInGroupoids.Hom B C)
    (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
    (a : Cell(M, C; s.vcomp ρ, p.vcomp r))
    (ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
    {t : StackInGroupoids.Hom M (schemeStack Y)} (ε : Cell(M, schemeStack Y; s.vcomp F, t))
    (dt : Cell(M, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp d)) :
    let u := (dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫
      dmDerivedPullbackIdentityIso M hM
    let w := (dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hM ε
    (dmStackDerivedPullback s hU hM).map
        ((RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val ≫
          inv (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val) ≫
      u.hom.app (P.cotangentObject hM hB) =
    w.hom.app (A.cotangentObject (SDM Y) hS) ≫
      (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val := by
  intro u w
  -- The identity-square equality of 1-cells for `p`.
  have e0 : (𝟙 M.toSchPseudofunctor) ≫ p = p ≫ (𝟙 B.toSchPseudofunctor) :=
    (HodgeAtoms.vcomp_id_eq_id_vcomp p).symm
  -- Step 1: the composite of `e` and `a`, changed by `b` (bottom) and `c` (left).
  have hcomp1 := relativeDmCotangentDescent_comp hM hU hM hB hC hB
    (e := e) (e' := a) P Q P
  have hbot1 := relativeDmCotangentDescent_val_congr_bottom (s ≫ π) (r ≫ q)
    (Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r q) P P hM hM hB hB
    (β := b.symm)
    (e' := ((Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r q) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b.symm)) rfl
  have hcompat1 : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
      ((Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) p r q) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b.symm) =
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) := by
    rw [← Iso.trans_assoc, ha]
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
      ← Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_id, Iso.hom_inv_id,
      Category.comp_id, Category.assoc]
  have hleft1 := relativeDmCotangentDescent_val_congr_left
    (𝟙 M.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) P P hM hM hB hB
    (α := c)
    (e' := ((Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r q) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b.symm)) hcompat1
  have hid : (RelativeDmCotangentDescent hM hM hB hB p p
        (𝟙 M.toSchPseudofunctor) (𝟙 B.toSchPseudofunctor)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) P P).val =
      (dmDerivedPullbackIdentityIso M hM).hom.app (P.cotangentObject hM hB) := by
    rw [unitors_eqToIso p e0]
    exact relativeDmCotangentDescent_id_eqToIso hM hB e0 P
  have key1 : (dmEtaleDerivedTwoMorphism hM hM c).hom.app (P.cotangentObject hM hB) ≫
        ((dmDerivedPullbackCompIso π s hM hU hM).hom.app (P.cotangentObject hM hB) ≫
          (dmStackDerivedPullback s hU hM).map
            (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val ≫
          (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val) =
      (dmDerivedPullbackIdentityIso M hM).hom.app (P.cotangentObject hM hB) :=
    (congrArg (fun z => (dmEtaleDerivedTwoMorphism hM hM c).hom.app
      (P.cotangentObject hM hB) ≫ z) (hcomp1.symm.trans hbot1)).trans (hleft1.trans hid)
  have h1 : (dmStackDerivedPullback s hU hM).map
        (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val ≫
      (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val =
    ((dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫
      dmDerivedPullbackIdentityIso M hM).hom.app (P.cotangentObject hM hB) := by
    apply (cancel_epi ((dmEtaleDerivedTwoMorphism hM hM c).hom.app
      (P.cotangentObject hM hB) ≫
      (dmDerivedPullbackCompIso π s hM hU hM).hom.app (P.cotangentObject hM hB))).mp
    rw [Category.assoc, key1]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  -- Step 2: the composite of `eF` and `a`, changed by `ε` (left) and `r ≫ h ≅ d` (bottom).
  have hcomp2 := relativeDmCotangentDescent_comp (SDM Y) hU hM hS hC hB
    (e := eF) (e' := a) A Q P
  have β' :=
    (((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) d).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) b d ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) r q d ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r hd).symm)
  have hbot2 := relativeDmCotangentDescent_val_congr_bottom (s ≫ F) (r ≫ h)
    ((Bicategory.associator (B := SchPseudofunctor.{0}) s F (schemeStackMap y) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eF ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ h).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r h)) A P (SDM Y) hM hS hB
    (β := β')
    (e' := ((Bicategory.associator (B := SchPseudofunctor.{0}) s F (schemeStackMap y) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eF ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ h).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) p r h) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p β')) rfl
  have hcompat2 : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε
        (schemeStackMap y) ≪≫ dt =
      ((Bicategory.associator (B := SchPseudofunctor.{0}) s F (schemeStackMap y) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eF ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a h ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) p r h) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p β') :=
    iso_to_schemeStack_eq _ _
  have hleft2 := relativeDmCotangentDescent_val_congr_left (s ≫ F) d
    (((Bicategory.associator (B := SchPseudofunctor.{0}) s F (schemeStackMap y) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eF ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a h ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) p r h) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p β')) A P (SDM Y) hM hS hB
    (α := ε) (e' := dt) hcompat2
  have key2 : (dmDerivedPullbackCompIso F s (SDM Y) hU hM).hom.app
        (A.cotangentObject (SDM Y) hS) ≫
      ((dmStackDerivedPullback s hU hM).map
          (RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val ≫
        (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val) =
    (dmEtaleDerivedTwoMorphism (SDM Y) hM ε).hom.app (A.cotangentObject (SDM Y) hS) ≫
      (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val :=
    hcomp2.symm.trans (hbot2.trans hleft2.symm)
  have hl : (dmStackDerivedPullback s hU hM).map
        (RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val ≫
      (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val =
    ((dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism (SDM Y) hM ε).hom.app (A.cotangentObject (SDM Y) hS) ≫
      (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val := by
    apply (cancel_epi ((dmDerivedPullbackCompIso F s (SDM Y) hU hM).hom.app
      (A.cotangentObject (SDM Y) hS))).mp
    rw [key2]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  -- Assemble: pullback of `inv descent_π` followed by `u` is the `s, r, a` descent.
  have hl2 : (dmStackDerivedPullback s hU hM).map
        (inv (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val) ≫
      u.hom.app (P.cotangentObject hM hB) =
    (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val := by
    show (dmStackDerivedPullback s hU hM).map
        (inv (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val) ≫
      ((dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫
        dmDerivedPullbackIdentityIso M hM).hom.app (P.cotangentObject hM hB) =
    (RelativeDmCotangentDescent hU hM hC hB ρ p s r a Q P).val
    rw [← h1, ← Category.assoc, ← Functor.map_comp]
    simp [IsIso.inv_hom_id]
  rw [Functor.map_comp, Category.assoc, hl2]
  exact hl

end HodgeAtoms.Stack
