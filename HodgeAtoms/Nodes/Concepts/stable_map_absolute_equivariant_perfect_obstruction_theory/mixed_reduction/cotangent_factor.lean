module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.cotangent_square_algebra

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_product
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Cancel common vertical isomorphisms in the cotangent comparison diagram. -/
theorem mixedChartFactorCancellation {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (J : A ⥤ C) (K : B ⥤ C)
    {a l f g : A} {x y : B} {u v w : C}
    (i : a ⟶ l) [IsIso i] (c : l ⟶ f) [IsIso c] (m : l ⟶ g) (n : x ⟶ y)
    (Zcot : J.obj f ⟶ u) (Xcot : K.obj x ⟶ u) [IsIso Xcot]
    (Zrel : J.obj g ⟶ w) (Xrel : K.obj y ⟶ w) [IsIso Xrel]
    (aZ : J.obj a ⟶ u) (idU : u ⟶ v) (aU : v ⟶ w)
    (hf : J.map (i ≫ c) ≫ Zcot = aZ)
    (hg : J.map (i ≫ m) ≫ Zrel = aZ ≫ idU ≫ aU)
    (hl : K.map n ≫ Xrel = Xcot ≫ idU ≫ aU) :
    ∃ b : f ⟶ g, c ≫ b = m ∧
      J.map b ≫ Zrel ≫ inv Xrel = Zcot ≫ inv Xcot ≫ K.map n := by
  refine ⟨inv c ≫ m, IsIso.hom_inv_id_assoc _ _, ?_⟩
  rw [← cancel_mono Xrel, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, hl, IsIso.inv_hom_id_assoc]
  rw [← cancel_epi (J.map (i ≫ c)), ← Category.assoc, ← J.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, hg, ← hf, Category.assoc]

/-- The two change-of-base maps agree after passing to the common family over
the principal cover. The stage comparison is over an equivalence, so this
also determines the arrow between the two stage cotangent complexes. -/
theorem mixedChartCotangentFactor
    {B S U : Scheme.{0}} {Z X P H C D R : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (hB : IsAlgebraicStack (schemeStack B)) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsAlgebraicStack (schemeStack U))
    (hH : IsAlgebraicStack H) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hR : IsAlgebraicStack R)
    (z : St Z ⟶ St (schemeStack B)) (x : St X ⟶ St (schemeStack S))
    (u : St P ⟶ St (schemeStack U))
    (f : St Z ⟶ St H) (e : StackInGroupoids.Hom H (schemeStack B))
    (he : e.IsFiberwiseEquiv)
    (g : St Z ⟶ St C) (a : St C ⟶ St (schemeStack B))
    (l : St X ⟶ St D) (b : St D ⟶ St (schemeStack S))
    (w : St P ⟶ St R) (d : St R ⟶ St (schemeStack U))
    (af : 𝟙 (St Z) ≫ z ≅ f ≫ e) (ag : 𝟙 (St Z) ≫ z ≅ g ≫ a)
    (al : 𝟙 (St X) ≫ x ≅ l ≫ b) (aw : 𝟙 (St P) ≫ u ≅ w ≫ d)
    (τ : St P ⟶ St Z) (p : St P ⟶ St X)
    (i : St R ⟶ St C) (j : St R ⟶ St D) (k : St (schemeStack U) ⟶ St H)
    (s : St (schemeStack U) ⟶ St (schemeStack B))
    (t : St (schemeStack U) ⟶ St (schemeStack S))
    (ei : i ≫ a ≅ d ≫ s) (ej : j ≫ b ≅ d ≫ t) (ek : k ≫ e ≅ s)
    (ef : τ ≫ f ≅ u ≫ k) (eg : τ ≫ g ≅ w ≫ i) (el : p ≫ l ≅ w ≫ j)
    (ez : τ ≫ z ≅ u ≫ s) (ex : p ≫ x ≅ u ≫ t)
    (A : RelativeDmCotangentPresentation z) (L : RelativeDmCotangentPresentation x)
    (Q : RelativeDmCotangentPresentation u) (F : RelativeDmCotangentPresentation f)
    (G : RelativeDmCotangentPresentation g) (I : RelativeDmCotangentPresentation l)
    (W : RelativeDmCotangentPresentation w) :
    let c := (RelativeDmCotangentDescent hZ hZ hB hH z f (𝟙 _) e af A F).val
    let m := (RelativeDmCotangentDescent hZ hZ hB hC z g (𝟙 _) a ag A G).val
    let n := (dmDerivedPullbackIdentityIso X hX).inv.app (L.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hD x l (𝟙 _) b al L I).val
    let Zcot := (RelativeDmCotangentDescent hZ hP hH hU f u τ k ef F Q).val
    let Xcot := (RelativeDmCotangentDescent hX hP hS hU x u p t ex L Q).val
    let Zrel := (RelativeDmCotangentDescent hZ hP hC hR g w τ i eg G W).val
    let Xrel := (RelativeDmCotangentDescent hX hP hD hR l w p j el I W).val
    ∀ (_ : IsIso Xcot) (_ : IsIso Xrel),
    ∃ v : F.cotangentObject hZ hH ⟶ G.cotangentObject hZ hC, c ≫ v = m ∧
      (dmStackDerivedPullback τ hZ hP).map v ≫ Zrel ≫ inv Xrel =
        Zcot ≫ inv Xcot ≫ (dmStackDerivedPullback p hX hP).map n := by
  intro c m n Zcot Xcot Zrel Xrel hx hr
  have hc := isIso_relativeDmCotangentDescent_of_equiv hZ hZ hB hH z f
    (𝟙 (St Z)) (StackInGroupoids.Hom.isFiberwiseEquiv_id Z) e
    he af A F
  let unit := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) u ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) u).symm
  have hu := (relativeDmCotangent_pasting hP hP hP hU hU hU (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    unit unit Q Q Q).1
  have hf := relativeDmCotangentChangeBaseMap_product hZ hP hH hU hB hU z u f u e (𝟙 _)
    af unit τ k s (ek ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) s).symm)
    ef ez A Q F Q
  rw [hu, Iso.inv_hom_id_app] at hf
  have hfn := hf.trans (Category.comp_id (RelativeDmCotangentDescent hZ hP hB hU z u τ s ez A Q).val)
  have hg := relativeDmCotangentChangeBaseMap_product hZ hP hC hR hB hU z u g w a d
    ag aw τ i s ei eg ez A Q G W
  have hl := relativeDmCotangentChangeBaseMap_product hX hP hD hR hS hU x u l w b d
    al aw p j t ej el ex L Q I W
  exact mixedChartFactorCancellation (dmStackDerivedPullback τ hZ hP) (dmStackDerivedPullback p hX hP)
    ((dmDerivedPullbackIdentityIso Z hZ).inv.app (A.cotangentObject hZ hB)) c m n
    Zcot Xcot Zrel Xrel _ _ _ hfn hg hl

end HodgeAtoms.Stack
