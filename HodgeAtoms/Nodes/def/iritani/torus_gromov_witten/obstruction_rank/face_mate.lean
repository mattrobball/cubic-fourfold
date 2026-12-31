module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import Mathlib.Logic.Equiv.Defs

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {B : Sheaf J CommRingCat.{w}} {B' : Sheaf J' CommRingCat.{w}}

/-- Evaluate the adjoint of a module map after transport on either side. -/
theorem modulePullbackMate_transport_evaluation
    (g : Sheaf.RingedToposMorphism B B')
    {N Mn : SheafOfModules.{w} (ringCatSheaf B)}
    {M Mk : SheafOfModules.{w} (ringCatSheaf B')} :
    let G := modulePullback B B' g
    let adj := modulePullbackDirectImageAdjunction B B' g
    let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose J' (forget AddCommGrpCat.{w})
    ∀ (b : N ⟶ Mn) (c : Mk ⟶ M) (t₀ : G.obj Mn ⟶ Mk)
      (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U))
      (x : N.val.obj (op V)),
      evaluateDirectImageSection (F := F.obj M) g.geometric p
        ((adj.homEquiv N M (G.map b ≫ t₀ ≫ c)).val.app (op V) x) =
      c.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
        ((modulePullbackMateOnTypes g Mn Mk t₀).hom.app (op V) (b.val.app (op V) x))) := by
  intro G adj F b c t₀ V U p x
  let H := SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let t := modulePullbackMateOnTypes g Mn Mk t₀
  let r := b.val.app (op V) x
  have he : t = H.map (adj.homEquiv Mn Mk t₀) := by
    refine (modulePullbackMateOnTypes_apply g Mn Mk t₀).trans ?_
    exact Category.comp_id _
  have hcomp : adj.homEquiv N M (G.map b ≫ t₀ ≫ c) =
      b ≫ adj.homEquiv Mn Mk t₀ ≫ (moduleDirectImage g).map c := by
    exact (adj.homEquiv_naturality_left b (t₀ ≫ c)).trans
      (congrArg (fun l => b ≫ l) (adj.homEquiv_naturality_right t₀ c))
  have hnat : H.map ((moduleDirectImage g).map c) = g.geometric.R.map (F.map c) := by
    let i := eqToIso (moduleDirectImage_comp_underlying g)
    exact (Category.comp_id _).symm.trans ((i.hom.naturality c).trans (Category.id_comp _))
  have hm : (adj.homEquiv N M (G.map b ≫ t₀ ≫ c)).val.app (op V) x =
      (g.geometric.R.map (F.map c)).hom.app (op V) (t.hom.app (op V) r) := by
    have h : H.map (adj.homEquiv N M (G.map b ≫ t₀ ≫ c)) =
        H.map b ≫ t ≫ g.geometric.R.map (F.map c) := by
      rw [hcomp, H.map_comp, H.map_comp, he, hnat]
      rfl
    have h' := congrArg (fun l => l.hom.app (op V) x) h
    exact h'
  refine Eq.trans (congrArg (evaluateDirectImageSection (F := F.obj M)
    g.geometric p) hm) ?_
  exact evaluateDirectImageSection_map g.geometric (F.map c) p (t.hom.app (op V) r)

end

end HodgeAtoms.Stack
