module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_restriction
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.Concepts.componentwise_truncated_virtual_class.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_pullback_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
/-!
# The descent of the weight-one summand on a stack with trivial action, restricted to a stack over it
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Spl(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- The canonical comparison for equal maps satisfies the descent cocycle, since the three changes of pullback around the triangle cancel. -/
theorem trivialDescentCocycle {X Y Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {p a : StackInGroupoids.Hom Y X} {i j k : StackInGroupoids.Hom Z Y}
    (e : p = a) (h₀ : j.vcomp p = i.vcomp p) (h₁ : i.vcomp a = k.vcomp p)
    (h₂ : k.vcomp a = j.vcomp a) (E : DerivedCategory (DifferentialStackModules X)) :
    (dmStackDerivedPullback j hY hZ).mapIso ((dmEtaleDerivedTwoMorphism hX hY (eqToIso e)).app E) =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance h₀ h₁ h₂ E
        ((dmEtaleDerivedTwoMorphism hX hY (eqToIso e)).app E) := by
  subst a
  have hr : (dmEtaleDerivedTwoMorphism hX hY (eqToIso (rfl : p = p))).app E =
      Iso.refl _ := Iso.ext (dmEtaleDerivedTwoMorphism_refl_app hX hY p E)
  have cyc : ∀ {f g l : StackInGroupoids.Hom Z X} (u : f = g) (v : g = l) (w : l = f),
      (dmStackDerivedPullbackEqualityAppIso f g u hX hZ E).hom ≫
        (dmStackDerivedPullbackEqualityAppIso g l v hX hZ E).hom ≫
        (dmStackDerivedPullbackEqualityAppIso l f w hX hZ E).hom = 𝟙 _ := by
    intro f g l u v w
    subst g l
    simp only [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.id_comp]
  have sq : ∀ {b c : StackInGroupoids.Hom Z Y} (u : b.vcomp p = c.vcomp p),
      (dmDerivedPullbackSquareIso hX hY hY hZ u E).hom =
        (dmDerivedPullbackCompIso p b hX hY hZ).inv.app E ≫
        (dmStackDerivedPullbackEqualityAppIso _ _ u hX hZ E).hom ≫
        (dmDerivedPullbackCompIso p c hX hY hZ).hom.app E := by
    intro b c u
    rw [← dmDerivedPullbackSquareIso_hom hX hY hY hZ u E, Iso.inv_hom_id_app_assoc]
  rw [hr, dmDerivedCocycleIso_eq]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom, sq, Category.assoc]
  rw [(dmStackDerivedPullback j hY hZ).map_id, (dmStackDerivedPullback i hY hZ).map_id,
    (dmStackDerivedPullback k hY hZ).map_id, Category.id_comp, Category.id_comp,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% (cyc h₀ h₁ h₂)]
  exact ((dmDerivedPullbackCompIso p j hX hY hZ).inv_hom_id_app E).symm

/-- The canonical comparison for equal maps restricts to the identity along a common section. -/
theorem trivialDescentUnit {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    (e : p = a) (hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (E : DerivedCategory (DifferentialStackModules X)) :
    (dmStackDerivedPullback d hY hX).mapIso ((dmEtaleDerivedTwoMorphism hX hY (eqToIso e)).app E) =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha E := by
  subst a
  have hr : (dmEtaleDerivedTwoMorphism hX hY (eqToIso (rfl : p = p))).app E =
      Iso.refl _ := Iso.ext (dmEtaleDerivedTwoMorphism_refl_app hX hY p E)
  rw [hr, Functor.mapIso_refl, dmDerivedUnitIso_eq, Iso.self_symm_id]

/-- Along a map of stacks with trivial torus action, the descent given by the equality of the action
map with the projection restricts to the descent of the same form. -/
theorem exists_restrictedTrivialDescent {k : Type} [Field k] {r : ℕ}
    (F L : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsDeligneMumford (OnBase F).X) (hL : IsDeligneMumford (OnBase L).X)
    (i : StackOver.Hom (OnBase F) (OnBase L))
    (K : DerivedCategory (DifferentialStackModules (OnBase L).X))
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Spl(k, r)).X
      hL (trivialDmStackGroupAction Spl(k, r) L) K
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Spl(k, r) (OnBase L) hL)
      (smallEtaleHasDerivedCategory _))
    (h : groupSchemeActionProjectionPseudofunctor (Spl(k, r)).X (OnBase L) =
      (trivialDmStackGroupAction Spl(k, r) L).smul)
    (hd : d.descentIso = (dmEtaleDerivedTwoMorphism hL
      (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL) (eqToIso h)).app K)
    (h' : groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F) =
      (trivialDmStackGroupAction Tor(k, r) F).smul) :
    ∃ dz : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor(k, r)).X
        hF (trivialDmStackGroupAction Tor(k, r) F) ((dmStackDerivedPullback i.left hL hF).obj K)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF)
        (smallEtaleHasDerivedCategory _)
        (tripDom_isDeligneMumford Tor(k, r) hF) (smallEtaleHasDerivedCategory _),
      dz.descentIso = (dmEtaleDerivedTwoMorphism hF
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF) (eqToIso h')).app _ ∧
      IsRestrictedActionGroupoidIso i.left
        (schemeStackMap ((splitTorusOverSpecIso k (ULift (Fin r))).inv.hom.hom.left))
        (actFst (G := (Spl(k, r)).X) (OnBase L).toBase)
        (actFst (G := (Tor(k, r)).X) (OnBase F).toBase)
        (groupSchemeActionProjectionPseudofunctor (Spl(k, r)).X (OnBase L))
        (trivialDmStackGroupAction Spl(k, r) L).smul
        (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F))
        (trivialDmStackGroupAction Tor(k, r) F).smul
        hL hF
        (groupSchemeActionProduct_isDeligneMumford Spl(k, r) (OnBase L) hL)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF)
        K d.descentIso dz.descentIso := by
  let G := Tor(k, r)
  let H := Spl(k, r)
  let ρ := (splitTorusOverSpecIso k (ULift (Fin r))).inv.hom.hom
  let m := groupSchemeActionProductChangeGroup ρ (OnBase F)
  let n := (groupSchemeActionProductMap H.X i).left
  let act := trivialDmStackGroupAction G F
  let P := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
  have hd₀ : act.faceDrop.vcomp act.smul = (act.assoc.vcomp act.actWhisker).vcomp P := by
    have hm := act.mul_smul
    have he : P = act.smul := h'
    rw [← he] at hm ⊢
    exact (act.faceDrop_snd.trans act.mulWhisker_snd.symm).trans hm
  refine ⟨{ quasicoherent := dmStackDerivedPullback_isDmSmallQcoh i.left hL hF K d.quasicoherent
            descentIso := (dmEtaleDerivedTwoMorphism hF
              (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF) (eqToIso h')).app _
            faceDropAction := hd₀
            descentCocycle := ?_
            descentUnit := ?_ }, rfl, ?_⟩
  · dsimp only
    rw [actionGroupoidCocycleIso_eq]
    exact trivialDescentCocycle hF (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF)
      (tripDom_isDeligneMumford G hF) (p := P) (a := act.smul)
      (i := act.faceDrop) (j := act.mulWhisker) (k := act.assoc.vcomp act.actWhisker)
      h' (act.mulWhisker_snd.trans act.faceDrop_snd.symm) hd₀ act.mul_smul.symm
      ((dmStackDerivedPullback i.left hL hF).obj K)
  · dsimp only
    rw [actionGroupoidUnitIso_eq]
    exact trivialDescentUnit hF (groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF)
      (p := P) (a := act.smul) (d := act.unitMap) h' act.unitMap_snd act.one_smul
      ((dmStackDerivedPullback i.left hL hF).obj K)
  · rw [hd]
    apply restrictedActionGroupoidIso_of_projection _ _ _ _ _ _ _ _ _ _ _ _ _ h h' (m.vcomp n)
    · rw [strongTrans_vcomp_assoc]
      exact (congrArg (fun f => m.vcomp f) (groupSchemeActionProductMap_projections H.X i).1).trans
        (groupSchemeActionProductChangeGroup_fst ρ (OnBase F))
    · rw [strongTrans_vcomp_assoc]
      refine (congrArg (fun f => m.vcomp f) (groupSchemeActionProductMap_projections H.X i).2).trans ?_
      exact (strongTrans_vcomp_assoc m _ i.left).symm.trans
        (congrArg (fun f => f.vcomp i.left) (groupSchemeActionProductChangeGroup_snd ρ (OnBase F)))

end HodgeAtoms
