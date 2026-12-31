module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

universe w

/-- For functors F : C → D and H : D → E, whiskering F with the inverse left unitor of H, then the inverse associator of F, the identity of D and H, then whiskering the right unitor of F with H, is the identity of F followed by H. -/
theorem isoWhisker_unitor_triangle {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (H : D ⥤ E) :
    Functor.isoWhiskerLeft F (Functor.leftUnitor H).symm ≪≫
      (Functor.associator F (𝟭 D) H).symm ≪≫
      Functor.isoWhiskerRight (Functor.rightUnitor F).symm.symm H = Iso.refl _ := by
  ext X
  simp

/-- In a category let an isomorphism δ be a composite a, b, c, d, e, g, h of isomorphisms and also a composite a', b', c', d', e', g, h with e' the identity.
If el is e followed by l, and l, r, s compose to the identity, then a', b', c', d' compose to the same isomorphism as a, b, c, d, el, r, s. -/
theorem iso_paste_cancel_tail {C : Type*} [Category* C]
    {x x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ z₁ z₂ : C}
    {δ : x ≅ x₇} {a : x ≅ x₁} {b : x₁ ≅ x₂} {c : x₂ ≅ x₃} {d : x₃ ≅ x₄} {e : x₄ ≅ x₅}
    {g : x₅ ≅ x₆} {h : x₆ ≅ x₇} {a' : x ≅ y₁} {b' : y₁ ≅ y₂} {c' : y₂ ≅ y₃} {d' : y₃ ≅ x₅}
    {e' : x₅ ≅ x₅} {el : x₄ ≅ z₁} {l : x₅ ≅ z₁} {r : z₁ ≅ z₂} {s : z₂ ≅ x₅}
    (h₁ : δ = a ≪≫ b ≪≫ c ≪≫ d ≪≫ e ≪≫ g ≪≫ h)
    (h₂ : δ = a' ≪≫ b' ≪≫ c' ≪≫ d' ≪≫ e' ≪≫ g ≪≫ h)
    (he : e' = Iso.refl _) (hel : el = e ≪≫ l) (ht : l ≪≫ r ≪≫ s = Iso.refl _) :
    a' ≪≫ b' ≪≫ c' ≪≫ d' = a ≪≫ b ≪≫ c ≪≫ d ≪≫ el ≪≫ r ≪≫ s := by
  subst he hel
  have k := congrArg (fun i => i ≪≫ h.symm ≪≫ g.symm) (h₂.symm.trans h₁)
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl,
    Iso.refl_trans] at k
  rw [k]
  simp only [Iso.trans_assoc, ht, Iso.trans_refl]

/-- In a category, a composite of four isomorphisms a, b, c, d does not change when three isomorphisms l, r, s whose composite is the identity are composed after it. -/
theorem iso_paste_insert_triangle {C : Type*} [Category* C] {x y₁ y₂ y₃ y₄ z₁ z₂ : C}
    {a : x ≅ y₁} {b : y₁ ≅ y₂} {c : y₂ ≅ y₃} {d : y₃ ≅ y₄}
    {l : y₄ ≅ z₁} {r : z₁ ≅ z₂} {s : z₂ ≅ y₄} (ht : l ≪≫ r ≪≫ s = Iso.refl _) :
    a ≪≫ b ≪≫ c ≪≫ d = a ≪≫ b ≪≫ c ≪≫ d ≪≫ l ≪≫ r ≪≫ s := by
  rw [ht, Iso.trans_refl]

/-- Suppose the square `F ∘ p ≅ q ∘ F'` is pasted from the squares `d₁`, `d₂` through `p₁`, `p₂`, and also
from `δ₀` and the identity square through `c`, `F'`. Then there is one square `F ∘ p ≅ q₁ ∘ (q₂ ∘ F')` that is
pasted from `d₁` and `d₂` over an identity on the target, and from `δ₀` and the unit square. -/
@[blueprint "HodgeAtoms.Stack.exists_ringedToposChartCellPastes_unit"]
theorem exists_ringedToposChartCellPastes_unit
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm} {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {c : RingedToposMorphism RA TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)} {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    {δ₀ : RingedToposMorphism.Iso (F.comp c) (q₁.comp q₂)}
    {σP' : RingedToposMorphism.Iso p (c.comp F')}
    (h₁ : RingedToposChartCellPastes δ d₁ d₂ σP σQ)
    (h₂ : RingedToposChartCellPastes δ δ₀ (RingedToposMorphism.Iso.refl (q₂.comp F')) σP' σQ) :
    ∃ δ' : RingedToposMorphism.Iso (F.comp p) (q₁.comp (q₂.comp F')),
      RingedToposChartCellPastes δ' d₁
        (d₂.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (q₂.comp F')))) σP
        (ringedToposIsoSymm (RingedToposMorphism.rightUnitor q₁)) ∧
      RingedToposChartCellPastes δ' δ₀
        (ringedToposIsoSymm (RingedToposMorphism.leftUnitor (q₂.comp F'))) σP'
        (ringedToposIsoSymm (RingedToposMorphism.rightUnitor q₁)) := by
  have ht := isoWhisker_unitor_triangle q₁.geometric.L (q₂.comp F').geometric.L
  rw [ringedToposChartCellPastes_iff] at h₁ h₂
  refine ⟨(ringedToposCompWhiskerSecondIso F σP').trans
    ((ringedToposIsoSymm (RingedToposMorphism.associator F c F')).trans
      ((ringedToposCompWhiskerFirstIso δ₀ F').trans
        (RingedToposMorphism.associator q₁ q₂ F'))), ?_, ?_⟩
  · rw [ringedToposChartCellPastes_iff]
    simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposCompWhiskerFirstIso_alpha,
      ringedToposCompWhiskerSecondIso_alpha, ringedToposIsoSymm_alpha]
    refine iso_paste_cancel_tail h₁ h₂ ?_ (Functor.isoWhiskerLeft_trans _ _ _) ht
    exact (congrArg (Functor.isoWhiskerLeft q₁.geometric.L)
      (RingedToposMorphism.Iso.refl_alpha _)).trans (Functor.isoWhiskerLeft_refl _ _)
  · rw [ringedToposChartCellPastes_iff]
    simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposCompWhiskerFirstIso_alpha,
      ringedToposCompWhiskerSecondIso_alpha, ringedToposIsoSymm_alpha]
    exact iso_paste_insert_triangle ht

end HodgeAtoms.Stack
