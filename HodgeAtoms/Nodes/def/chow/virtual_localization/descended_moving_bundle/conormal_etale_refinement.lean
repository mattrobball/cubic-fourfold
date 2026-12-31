module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.common_etale_refinement
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem exists_common_etale_chart_arrows {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hX : IsDeligneMumford X) (hf : Stack.IsClosedImmersion f)
    (A C₁ C₂ : ClosedBaseChangeChart f)
    (h₁ : IsRepresentableWith (HoldsViaSome @Etale) C₁.t)
    (h₂ : IsRepresentableWith (HoldsViaSome @Etale) C₂.t)
    (b₁ : schemePointObject A.t ⟶ schemePointObject C₁.t)
    (b₂ : schemePointObject A.t ⟶ schemePointObject C₂.t) :
    ∃ (D B : ClosedBaseChangeChart f) (l : schemePointObject D.t ⟶ schemePointObject C₁.t)
      (r : schemePointObject D.t ⟶ schemePointObject C₂.t)
      (v : schemePointObject B.t ⟶ schemePointObject A.t)
      (w : schemePointObject B.t ⟶ schemePointObject D.t),
      IsRepresentableWith (HoldsViaSome @Etale) D.t ∧ Etale v.base ∧ Surjective v.base ∧
        w ≫ l = v ≫ b₁ ∧ w ≫ r = v ≫ b₂ := by
  obtain ⟨p, l, r, z, e, h, hl, _, he, hs, el, er⟩ :=
    exists_common_etale_refinement hX C₁.t h₁ C₂.t h₂ b₁ b₂
  obtain ⟨t, m, m', _, hm', hmm', _⟩ := exists_schemePointObject_of_point p
  obtain ⟨s, _, n', _, hn', _, _⟩ := exists_schemePointObject_of_point z
  obtain ⟨u, c, hc, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hf t
  obtain ⟨u', c', hc', ht'⟩ := exists_terminal_arrow_of_isClosedImmersion hf s
  change n'.base = 𝟙 z.base at hn'
  change m'.base = 𝟙 p.base at hm'
  refine ⟨⟨_, t, u, c, hc, ht⟩, ⟨_, s, u', c', hc', ht'⟩,
    m' ≫ l, m' ≫ r, n' ≫ e, n' ≫ h ≫ m, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i⟩ := nonempty_iso_of_schemePointObject_arrow t C₁.t (m' ≫ l) (m' ≫ l).base rfl
    haveI : Etale (m' ≫ l).base := by
      exact ((congrArg (fun k : p.base ⟶ p.base => Etale (k ≫ l.base)) hm').trans
        (congrArg Etale (Category.id_comp l.base))).mpr hl
    exact isRepresentableWith_of_iso i (compositionRepresentableEtale _ _
      (schemeStackMap_representableEtale (m' ≫ l).base) h₁)
  · exact ((congrArg (fun k : z.base ⟶ z.base => Etale (k ≫ e.base)) hn').trans
      (congrArg Etale (Category.id_comp e.base))).mpr he
  · exact ((congrArg (fun k : z.base ⟶ z.base => Surjective (k ≫ e.base)) hn').trans
      (congrArg Surjective (Category.id_comp e.base))).mpr hs
  · rw [Category.assoc, Category.assoc, ← Category.assoc m m', hmm', Category.id_comp,
      el, Category.assoc]
  · rw [Category.assoc, Category.assoc, ← Category.assoc m m', hmm', Category.id_comp,
      er, Category.assoc]

end HodgeAtoms
