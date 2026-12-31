module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A component of an `eqToIso` between stack maps is an `eqToHom`. -/
private theorem rcspbCompEqToIso {P Q : SchPseudofunctor.{u}} {F G : P ⟶ Q} (h : F = G)
    (S : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : P.obj S) :
    ∃ e : (F.app S).toFunctor.obj x = (G.app S).toFunctor.obj x,
      (((eqToIso h).hom).as.app S).toNatTrans.app x = eqToHom e := by
  subst h
  exact ⟨rfl, rfl⟩

/-- A component of a right whiskered `eqToIso` is an `eqToHom`. -/
private theorem rcspbCompWhiskerEqToIso {B : Type*} [Bicategory B]
    {P Q R : Pseudofunctor B Cat.{u, u + 1}} {F G : P ⟶ Q}
    (h : F = G) (w : Q ⟶ R) (S : B) (x : P.obj S) :
    ∃ e : (w.app S).toFunctor.obj ((F.app S).toFunctor.obj x) =
        (w.app S).toFunctor.obj ((G.app S).toFunctor.obj x),
      (((Bicategory.whiskerRightIso (eqToIso h) w).hom).as.app S).toNatTrans.app x =
        eqToHom e := by
  subst h
  refine ⟨rfl, ?_⟩
  simp

/-- Every arrow of a discrete category is an `eqToHom`. -/
private theorem rcspbDiscreteEqToHom {C : Type*} [Category C] [IsDiscrete C] {P Q : C}
    (b : P ⟶ Q) : ∃ e, b = eqToHom e :=
  ⟨IsDiscrete.eq_of_hom b, Subsingleton.elim _ _⟩

/-- Precomposing with two `eqToHom`s, one of them through a functor, does not
change an arrow up to heterogeneous equality. -/
private theorem rcspbTwoEqToHomHeq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A : D} {P Q : C} {Z : D} (a : A ⟶ F.obj P) (b : P ⟶ Q) (ha : ∃ e, a = eqToHom e)
    (hb : ∃ e, b = eqToHom e) (g : F.obj Q ⟶ Z) : HEq g ((a ≫ F.map b) ≫ g) := by
  obtain ⟨e1, rfl⟩ := ha
  obtain ⟨e2, rfl⟩ := hb
  rw [eqToHom_map, eqToHom_trans]
  exact (eqToHom_comp_heq _ _).symm

/-- Pullbacks along equal maps at heterogeneously equal 2-cells agree. -/
theorem rcspbPB_heq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A A' : AlgSpace.{u}}
    {v : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v' : (ofAlgSpace A').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h h' : A' ⟶ A} (e : h = h') (α : ofPresheafHom h.hom ≫ v ≅ v')
    (α' : ofPresheafHom h'.hom ≫ v ≅ v') (hα : HEq α α')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (y : ((inducedEtaleGeometricMorphism v hX
      (algebraicSpace_isDeligneMumford A)).L.obj F).obj.obj (op (identityChart A))) :
    rcspbPB hX h α F y = rcspbPB hX h' α' F y := by
  subst e
  obtain rfl := eq_of_heq hα
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pasted pair of a section pair with the identity pair of its source chart
is the identity pair of its target chart transported along its 2-cell. -/
private theorem rcspbPairOverChart {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hY).obj (op U)) :
    @etaleCompositeSectionPair X Y (ofAlgSpace U.V) g U.v hX hY
        (algebraicSpace_isDeligneMumford U.V) V U (identityChart U.V) s (rcspbPairId hY U) =
      @rcspbPastedPair X hX V.V U.V V.v (U.v ≫ g) s.1 s.2 V (rcspbPairId hX V) := by
  have hfst : (@etaleCompositeSectionPair X Y (ofAlgSpace U.V) g U.v hX hY
        (algebraicSpace_isDeligneMumford U.V) V U (identityChart U.V) s (rcspbPairId hY U)).1 =
      (@rcspbPastedPair X hX V.V U.V V.v (U.v ≫ g) s.1 s.2 V (rcspbPairId hX V)).1 := by
    rw [etaleCompositeSectionPair_fst]
    show _ = (@etaleCompositeSectionPair X (ofAlgSpace V.V) (ofAlgSpace U.V) V.v
        (ofPresheafHom s.1.hom) hX (algebraicSpace_isDeligneMumford V.V)
        (algebraicSpace_isDeligneMumford U.V) V (identityChart V.V)
        (identityChart U.V) (rcspbPairId hX V) (rcspbSpPair s.1)).1
    rw [etaleCompositeSectionPair_fst]
    simp [rcspbPairId, rcspbSpPair]
  refine Sigma.ext hfst ?_
  refine rcspbIso_heq_of_app hfst rfl _ _ ?_
  intro S x
  simp only [rcspbPastedPair, rcspbPairTransportIso, CategoryTheory.ObjectProperty.homMk_hom,
    TypeCat.ofHom_apply]
  have hL : HEq (((@etaleCompositeSectionPair X Y (ofAlgSpace U.V) g U.v hX hY
        (algebraicSpace_isDeligneMumford U.V) V U (identityChart U.V) s
        (rcspbPairId hY U)).2.hom.as.app S).toNatTrans.app x)
      ((s.2.hom.as.app S).toNatTrans.app
        (ULift.up (Discrete.mk ((rcspbPairId hY U).1.hom.app S.as x.down.as)))) := by
    rw [etaleCompositeSectionPair_snd_app]
    obtain ⟨e1, h1⟩ := rcspbCompWhiskerEqToIso
      (rcspbOfPresheafHom_eqToHom_identityChart (A := U.V)) U.v S x
    have h1' : ((rcspbPairId hY U).2.hom.as.app S).toNatTrans.app x = eqToHom e1 := h1
    rw [h1', eqToHom_map]
    exact comp_eqToHom_heq _ _
  refine hL.trans ?_
  obtain ⟨e2, h2⟩ := rcspbCompWhiskerEqToIso
    (rcspbOfPresheafHom_eqToHom_identityChart (A := V.V)) V.v S
    (ULift.up (Discrete.mk ((rcspbSpPair s.1).1.hom.app S.as x.down.as)))
  have h2' : ((rcspbPairId hX V).2.hom.as.app S).toNatTrans.app
      (ULift.up (Discrete.mk ((rcspbSpPair s.1).1.hom.app S.as x.down.as))) = eqToHom e2 := h2
  have hpoint : (ULift.up (Discrete.mk ((rcspbPairId hY U).1.hom.app S.as x.down.as)) :
        (ofAlgSpace U.V).toSchPseudofunctor.obj S) =
      ((identityChart U.V).v.app S).toFunctor.obj x := by
    refine Eq.trans ?_ (congrArg
      (fun m : (ofAlgSpace (identityChart U.V).V).toSchPseudofunctor ⟶
        (ofAlgSpace U.V).toSchPseudofunctor => (m.app S).toFunctor.obj x)
      (rcspbOfPresheafHom_eqToHom_identityChart (A := U.V)))
    rfl
  refine (congr_arg_heq (fun z => (s.2.hom.as.app S).toNatTrans.app z) hpoint).trans ?_
  show HEq _ (((@etaleCompositeSectionPair X (ofAlgSpace V.V) (ofAlgSpace U.V) V.v
        (ofPresheafHom s.1.hom) hX (algebraicSpace_isDeligneMumford V.V)
        (algebraicSpace_isDeligneMumford U.V) V (identityChart V.V)
        (identityChart U.V) (rcspbPairId hX V) (rcspbSpPair s.1)).2.hom.as.app S).toNatTrans.app
          x ≫ (s.2.hom.as.app S).toNatTrans.app (((identityChart U.V).v.app S).toFunctor.obj x))
  rw [etaleCompositeSectionPair_snd_app]
  exact rcspbTwoEqToHomHeq _ _ (((rcspbSpPair s.1).2.hom.as.app S).toNatTrans.app x) ⟨e2, h2'⟩
    (rcspbDiscreteEqToHom _) _

/-- Sections over a chart of the inverse image of a germ at a section pair are the
pullback of the germ identification along the pair. -/
theorem rcspbGermId_overChart {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf g V hX hY).obj (op U))
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (x : F.obj.obj (op V)) :
    ((rcspbCompIso hX hY (algebraicSpace_isDeligneMumford U.V) g U.v).inv.app F).hom.app
        (op (identityChart U.V))
        (rcspbGermIdEquiv hY U ((inducedEtaleGeometricMorphism g hX hY).L.obj F)
          (rcspbGerm g hX hY s x)) =
      @rcspbPB X hX V.V U.V V.v (U.v ≫ g) s.1 s.2 F (rcspbGermIdEquiv hX V F x) := by
  rw [rcspbGermIdEquiv_apply, rcspbGermIdEquiv_apply]
  have h1 := rcspbGerm_comp hX hY (algebraicSpace_isDeligneMumford U.V) g U.v s
    (rcspbPairId hY U) x
  have h2 := @rcspbPB_germ X hX V.V U.V V.v (U.v ≫ g) s.1 s.2 F V (rcspbPairId hX V) x
  rw [rcspbPairOverChart] at h1
  exact h1.symm.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing the identity pair of a chart with an arrow is the transported
pasting of the identity pair of the target with the arrow's space map. -/
private theorem rcspbPairMap {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {U E : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : E ⟶ U) :
    ((sectionPairFunctor E.v hY (algebraicSpace_isDeligneMumford E.V)).map d).hom.app
        (op (identityChart E.V)) (rcspbPairId hY E) =
      @rcspbPastedPair Y hY U.V E.V U.v E.v d.φ d.iso.symm U (rcspbPairId hY U) := by
  have hfst : (((sectionPairFunctor E.v hY (algebraicSpace_isDeligneMumford E.V)).map d).hom.app
        (op (identityChart E.V)) (rcspbPairId hY E)).1 =
      (@rcspbPastedPair Y hY U.V E.V U.v E.v d.φ d.iso.symm U (rcspbPairId hY U)).1 := by
    rw [sectionPairFunctor_map_fst]
    show _ = (@etaleCompositeSectionPair Y (ofAlgSpace U.V) (ofAlgSpace E.V) U.v
        (ofPresheafHom d.φ.hom) hY (algebraicSpace_isDeligneMumford U.V)
        (algebraicSpace_isDeligneMumford E.V) U (identityChart U.V)
        (identityChart E.V) (rcspbPairId hY U) (rcspbSpPair d.φ)).1
    rw [etaleCompositeSectionPair_fst]
    simp [rcspbPairId, rcspbSpPair]
  refine Sigma.ext hfst ?_
  refine rcspbIso_heq_of_app hfst rfl _ _ ?_
  intro S x
  simp only [rcspbPastedPair, rcspbPairTransportIso, CategoryTheory.ObjectProperty.homMk_hom,
    TypeCat.ofHom_apply]
  obtain ⟨e1, h1⟩ := rcspbCompWhiskerEqToIso
    (rcspbOfPresheafHom_eqToHom_identityChart (A := E.V)) E.v S x
  have h1' : ((rcspbPairId hY E).2.hom.as.app S).toNatTrans.app x = eqToHom e1 := h1
  have hL : HEq (((((sectionPairFunctor E.v hY (algebraicSpace_isDeligneMumford E.V)).map d).hom.app
        (op (identityChart E.V)) (rcspbPairId hY E)).2.hom.as.app S).toNatTrans.app x)
      ((d.iso.inv.as.app S).toNatTrans.app
        (ULift.up (Discrete.mk ((rcspbPairId hY E).1.hom.app S.as x.down.as)))) := by
    rw [sectionPairFunctor_map_snd_hom_app, h1']
    have hα : (d.α S.as ((rcspbPairId hY E).1.hom.app S.as x.down.as)).inv =
        (d.iso.inv.as.app S).toNatTrans.app
          (ULift.up (Discrete.mk ((rcspbPairId hY E).1.hom.app S.as x.down.as))) :=
      congrArg (fun m => m.toNatTrans.app
          (ULift.up (Discrete.mk ((rcspbPairId hY E).1.hom.app S.as x.down.as))))
        (Pseudofunctor.StrongTrans.isoApp_inv d.iso S)
    rw [hα]
    exact comp_eqToHom_heq _ _
  refine hL.trans ?_
  obtain ⟨e2, h2⟩ := rcspbCompWhiskerEqToIso
    (rcspbOfPresheafHom_eqToHom_identityChart (A := U.V)) U.v S
    (ULift.up (Discrete.mk ((rcspbSpPair d.φ).1.hom.app S.as x.down.as)))
  have h2' : ((rcspbPairId hY U).2.hom.as.app S).toNatTrans.app
      (ULift.up (Discrete.mk ((rcspbSpPair d.φ).1.hom.app S.as x.down.as))) = eqToHom e2 := h2
  have hpoint : (ULift.up (Discrete.mk ((rcspbPairId hY E).1.hom.app S.as x.down.as)) :
        (ofAlgSpace E.V).toSchPseudofunctor.obj S) =
      ((identityChart E.V).v.app S).toFunctor.obj x := by
    refine Eq.trans ?_ (congrArg
      (fun m : (ofAlgSpace (identityChart E.V).V).toSchPseudofunctor ⟶
        (ofAlgSpace E.V).toSchPseudofunctor => (m.app S).toFunctor.obj x)
      (rcspbOfPresheafHom_eqToHom_identityChart (A := E.V)))
    rfl
  refine (congr_arg_heq (fun z => (d.iso.inv.as.app S).toNatTrans.app z) hpoint).trans ?_
  show HEq _ (((@etaleCompositeSectionPair Y (ofAlgSpace U.V) (ofAlgSpace E.V) U.v
        (ofPresheafHom d.φ.hom) hY (algebraicSpace_isDeligneMumford U.V)
        (algebraicSpace_isDeligneMumford E.V) U (identityChart U.V)
        (identityChart E.V) (rcspbPairId hY U) (rcspbSpPair d.φ)).2.hom.as.app S).toNatTrans.app
          x ≫ (d.iso.inv.as.app S).toNatTrans.app (((identityChart E.V).v.app S).toFunctor.obj x))
  rw [etaleCompositeSectionPair_snd_app]
  exact rcspbTwoEqToHomHeq _ _ (((rcspbSpPair d.φ).2.hom.as.app S).toNatTrans.app x) ⟨e2, h2'⟩
    (rcspbDiscreteEqToHom _) _

/-- Restriction of a section along a chart arrow is, on germ identifications,
the pullback along the arrow's space map at its 2-cell. -/
theorem rcspbGermId_map {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (G : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))
    {U E : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (d : E ⟶ U)
    (z : G.obj.obj (op U)) :
    rcspbGermIdEquiv hY E G (G.obj.map d.op z) =
      @rcspbPB Y hY U.V E.V U.v E.v d.φ d.iso.symm G (rcspbGermIdEquiv hY U G z) := by
  rw [rcspbGermIdEquiv_apply, rcspbGermIdEquiv_apply]
  have h1 := rcspbGerm_postcomp E.v hY (algebraicSpace_isDeligneMumford E.V) d
    (rcspbPairId hY E) z
  have h2 := @rcspbPB_germ Y hY U.V E.V U.v E.v d.φ d.iso.symm G U (rcspbPairId hY U) z
  rw [rcspbPairMap] at h1
  exact h1.symm.trans h2.symm

/-- Pullback over a stack commutes with the composition comparison: pulling back
over `Y` and then comparing is comparing and pulling back over `X`. -/
theorem rcspbPB_overSpace {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (w : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {A' T : AlgSpace.{u}}
    (u : (ofAlgSpace A').toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (u' : (ofAlgSpace T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (j : T ⟶ A') (γ : ofPresheafHom j.hom ≫ u ≅ u')
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (z : ((inducedEtaleGeometricMorphism u hY (algebraicSpace_isDeligneMumford A')).L.obj
      ((inducedEtaleGeometricMorphism w hX hY).L.obj F)).obj.obj (op (identityChart A'))) :
    @rcspbPB X hX A' T (u ≫ w) (u' ≫ w) j
        ((Bicategory.associator (ofPresheafHom j.hom) u w).symm ≪≫
          Bicategory.whiskerRightIso γ w) F
        (((rcspbCompIso hX hY (algebraicSpace_isDeligneMumford A') w u).inv.app F).hom.app
          (op (identityChart A')) z) =
      ((rcspbCompIso hX hY (algebraicSpace_isDeligneMumford T) w u').inv.app F).hom.app
        (op (identityChart T))
        (@rcspbPB Y hY A' T u u' j γ ((inducedEtaleGeometricMorphism w hX hY).L.obj F) z) := by
  have h1 := @rcspbGerm_sheafMap (ofAlgSpace A') (ofAlgSpace T) (ofPresheafHom j.hom)
    (algebraicSpace_isDeligneMumford A') (algebraicSpace_isDeligneMumford T)
    (identityChart A') (identityChart T) (rcspbSpPair j) _ _
    ((rcspbCompIso hX hY (algebraicSpace_isDeligneMumford A') w u).inv.app F) z
  have h2 := congrArg (fun φ => φ.hom.app (op (identityChart T))
      (@rcspbGerm (ofAlgSpace A') (ofAlgSpace T) (ofPresheafHom j.hom)
        (algebraicSpace_isDeligneMumford A') (algebraicSpace_isDeligneMumford T)
        (identityChart A') (identityChart T) (rcspbSpPair j) _ z))
    (rcspbOverSheaf hX hY (algebraicSpace_isDeligneMumford A')
      (algebraicSpace_isDeligneMumford T) w u (ofPresheafHom j.hom) γ F)
  simp only [rcspbPB]
  exact (congrArg (fun y =>
    ((rcspbTwoCellIso hX (algebraicSpace_isDeligneMumford T)
      ((Bicategory.associator (ofPresheafHom j.hom) u w).symm ≪≫
        Bicategory.whiskerRightIso γ w)).hom.app F).hom.app (op (identityChart T))
      (((rcspbCompIso hX (algebraicSpace_isDeligneMumford A')
        (algebraicSpace_isDeligneMumford T) (u ≫ w) (ofPresheafHom j.hom)).inv.app F).hom.app
          (op (identityChart T)) y)) h1.symm).trans h2.symm

end HodgeAtoms.Stack
