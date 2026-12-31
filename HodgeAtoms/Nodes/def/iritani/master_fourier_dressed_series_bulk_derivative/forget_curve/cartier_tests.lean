module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_regular_chart
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option quotPrecheck false
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)))

set_option backward.isDefEq.respectTransparency false in
/-- On an étale scheme chart where a line map identifies with the retained marking differential and the section with the collision functor, regularity implies local monicity and the zero test on every base change. -/
theorem mixedForget_local_tests {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (j : StackInGroupoids.Hom Y X)
    (hj : IsStackRegularClosedImmersionOfCodimension 1 j)
    {M N : Mod(X)} (f : M ⟶ N) {S : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack S) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    {V : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hgenF : GenusZero F.curve.toBase) (hgenG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (a : F.curve.total ⟶ G.curve.total) (hr : a ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 a hr)
    (hm : a ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ a = G.curve.marking i)
    (i : Fin n)
    (ht : ∀ (T : Scheme.{0}) (z : T ⟶ S),
      (j.app ⟨op T⟩).toFunctor.essImage ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
        z ≫ F.curve.marking 0 ≫ a = z ≫ G.curve.marking i) :
    let hS := schemeStack_isDeligneMumford S
    let hF := schemeStack_isDeligneMumford F.curve.total
    let hG := schemeStack_isDeligneMumford G.curve.total
    ∀ D, DmRelativeDifferentialOnSections hS hG hS hF
      (schemeStackMap G.curve.toBase) (schemeStackMap F.curve.toBase) (schemeStackMap a) D →
    let g := (dmModulePullback (schemeStackMap (F.curve.marking i.succ)) hF hS).map D
    Nonempty (Arrow.mk ((dmModulePullback p hX hS).map f) ≅ Arrow.mk g) →
    ∀ u : S, ∃ (W : Scheme.{0}) (b : W ⟶ S), Etale b ∧ u ∈ Set.range b.base ∧
      let v := (schemeStackMap b).vcomp p
      Mono ((dmModulePullback v hX (schemeStack_isDeligneMumford W)).map f) ∧
      ∀ (T : Scheme.{0}) (z : T ⟶ W),
        let w := (schemeStackMap z).vcomp v
        (dmModulePullback w hX (schemeStack_isDeligneMumford T)).map f = 0 ↔
          (j.app ⟨op T⟩).toFunctor.essImage ((w.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
  intro hS hF hG D hD g e u
  have reg := forgettingCartier_regularChart hj p hp G.curve.toBase
    (F.curve.marking 0 ≫ a) (G.curve.marking i)
    (by rw [Category.assoc, hr, F.curve.marking_comp_toBase]) (G.curve.marking_comp_toBase i) ht
  obtain ⟨W, b, hb, hu, mono, zero⟩ :=
    forgettingCartier_scheme_local F G hgenF hgenG sF sG a hr hfib hm hs i reg D hD u
  refine ⟨W, b, hb, hu, ?_⟩
  let v := (schemeStackMap b).vcomp p
  let hW := schemeStack_isDeligneMumford W
  obtain ⟨e', hm', _⟩ := forgettingCartier_arrow_tests (dmModulePullbackComp
    (schemeStackMap b) p hW hS hX) f g e
  refine ⟨hm' mono, ?_⟩
  intro T z w
  refine (forgettingCartier_arrow_tests
    (dmModulePullbackComp (schemeStackMap z) v (schemeStack_isDeligneMumford T) hW hX)
    f _ e').2.2.trans ((zero T z).trans ((ht T (z ≫ b)).symm.trans ?_))
  unfold w
  rw [schemeStackMap_def, schemeStackMap_def]
  exact iff_of_eq (congrArg (fun y : T ⟶ W => (j.app ⟨op T⟩).toFunctor.essImage
    ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨y ≫ b⟩⟩)) (Category.id_comp z).symm)

end HodgeAtoms.Stack
