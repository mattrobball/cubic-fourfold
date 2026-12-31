module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_marked_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap

set_option backward.isDefEq.respectTransparency false

theorem forgettingCartier_etale_square {S B X W : Scheme.{0}}
    (p : X ⟶ S) (q : W ⟶ B) (b : B ⟶ S) (e : W ⟶ X) [Etale b] [Etale e]
    (sq : e ≫ p = q ≫ b) :
    ∃ d, DmRelativeDifferentialOnSections (dm S) (dm X) (dm B) (dm W)
      (sm p) (sm q) (sm e) d ∧ IsIso d := by
  let Y := pullback p b
  let t := pullback.fst p b
  let r := pullback.snd p b
  let l := pullback.lift e q sq
  have ht : l ≫ t = e := pullback.lift_fst _ _ _
  have hr : l ≫ r = q := pullback.lift_snd _ _ _
  have : Etale (l ≫ t) := ht.symm ▸ (inferInstance : Etale e)
  have hl : Etale l := Etale.of_comp l t
  have rep : IsRepresentableWith (HoldsViaSome @Etale) (sm l) := by
    rw [schemeStackMap_def]
    exact isRepresentableEtale_of_presheaf (W := AlgSpace.ofScheme.obj Y) (yoneda.map l)
      (MorphismProperty.relative_map (P := @Etale) hl)
  obtain ⟨E, hE, _⟩ := dmRelativeDifferentialBaseChange (dm S) (dm X) (dm B) (dm Y)
    (sm p) (sm r) (sm b) (sm t) (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback p b))
  obtain ⟨L, hL, hLi⟩ := dmRelativeDifferential_etale (dm B) (dm Y) (dm W)
    (sm r) (sm q) (sm l) rep (schemeStackMapCompIso l r q hr ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (sm q)).symm)
  have h := dmRelativeDifferentialChainRule (dm B) (dm B) (dm S) (dm W) (dm Y) (dm X)
    (sm q) (sm r) (sm p) (sm l) (sm t) hL hE
  refine ⟨_, dmRelativeDifferentialOnSections_twoIso (dm S) (dm X) (dm B) (dm W)
    (sm p) (sm q) (schemeStackMapCompIso l t e ht).symm _ h, ?_⟩
  infer_instance

theorem forgettingCartier_scheme_compare {S B X Y W U : Scheme.{0}}
    (p : X ⟶ S) (q : Y ⟶ S) (s : W ⟶ B) (t : U ⟶ B)
    (b : B ⟶ S) (e : W ⟶ X) (j : U ⟶ Y) [Etale b] [Etale e] [Etale j]
    (a : X ⟶ Y) (r : W ⟶ U)
    (he : e ≫ p = s ≫ b) (hj : j ≫ q = t ≫ b) (ha : a ≫ q = p)
    (sq : e ≫ a = r ≫ j)
    {D d} (hD : DmRelativeDifferentialOnSections (dm S) (dm Y) (dm S) (dm X)
      (sm q) (sm p) (sm a) D)
    (hd : DmRelativeDifferentialOnSections (dm B) (dm U) (dm B) (dm W)
      (sm t) (sm s) (sm r) d) :
    Nonempty (Arrow.mk ((dmModulePullback (sm e) (dm X) (dm W)).map D) ≅ Arrow.mk d) := by
  obtain ⟨E, hE, _⟩ := forgettingCartier_etale_square p s b e he
  obtain ⟨J, hJ, _⟩ := forgettingCartier_etale_square q t b j hj
  exact forgettingCartier_differential_square (dm B) (dm S) (dm S) (dm W) (dm X) (dm Y)
    (sm s) (sm p) (dm B) (dm U) (sm t) (sm q)
    (k₁ := sm b) (k₂ := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
    (schemeStackMapCompIso e a _ sq ≪≫ (schemeStackMapCompIso r j _ rfl).symm)
    (schemeStackMapCompIso e p _ he ≪≫ (schemeStackMapCompIso s b _ rfl).symm)
    (schemeStackMapCompIso a q p ha ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (sm p)).symm) hE hD hd hJ

end HodgeAtoms.Stack
