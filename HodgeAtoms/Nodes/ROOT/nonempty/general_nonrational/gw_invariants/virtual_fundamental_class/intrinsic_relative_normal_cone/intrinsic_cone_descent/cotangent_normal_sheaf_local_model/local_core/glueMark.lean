module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.glueProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.glueTransition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack.CotangentLocal

variable {U : Scheme.{0}} {A C T : Over U} [GrpObj A] [ModObj A C]
  [hsm : Smooth A.hom] [haf : IsAffineHom A.hom]
include hsm haf

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_glue_mark {E : Over U} (p : E ⟶ T)
    [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    (c : E ⟶ C)
    (r : ∀ {W : Over U} (i j : W ⟶ E), i ≫ p = j ≫ p → (W ⟶ A))
    (hr : ∀ {W : Over U} (i j : W ⟶ E) (h), i ≫ c = r i j h • (j ≫ c))
    (hn : ∀ {W V : Over U} (k : V ⟶ W) (i j : W ⟶ E) (h h'),
      r (k ≫ i) (k ≫ j) h' = k ≫ r i j h)
    (hc : ∀ {W : Over U} (i j k : W ⟶ E) (h g l),
      r i j h * r j k g = r i k l) :
    ∃ (y : QuotientStackObj A C T) (u : E ⟶ y.E),
      u ≫ y.π = p ∧ u ≫ y.eps = c ∧
      letI := y.act
      ∀ {W : Over U} (i j : W ⟶ E) (h), i ≫ u = r i j h • (j ≫ u) := by
  obtain ⟨D, s, hs, he, hm⟩ := quotientSlice_marked_descent p c (@r) (@hr) (@hn) (@hc)
  obtain ⟨y, f, hf⟩ := quotientSlice_ordinary_descent p D
  let x := D.obj ()
  letI := x.act
  letI := y.act
  let g : (⟨E, x⟩ : (quotientSlice A C).CoGrothendieck) ⟶ ⟨T, y⟩ := ⟨p, f⟩
  let v := normalQuotientCarrierMap g
  have hp : v ≫ y.π = x.π ≫ p := (normalQuotientCarrierMap_laws g).1
  have hε : v ≫ y.eps = x.eps := (normalQuotientCarrierMap_laws g).2
  refine ⟨y, s ≫ v, by rw [Category.assoc, hp, ← Category.assoc, hs, Category.id_comp],
    by rw [Category.assoc, hε, he], ?_⟩
  intro W i j h
  let l : W ⟶ pullback x.π i :=
    pullback.lift (i ≫ s) (𝟙 W) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  let b := (D.hom (i₁ := ()) (i₂ := ()) (j ≫ p) i j h rfl).u
  have eq : b ≫ pullback.fst x.π j ≫ v = pullback.fst x.π i ≫ v := hf i j h
  have h₁ : l ≫ pullback.fst x.π i = i ≫ s := pullback.lift_fst _ _ _
  have h₂ : l ≫ b ≫ pullback.fst x.π j = r i j h • (j ≫ s) := hm i j h
  have tr : (r i j h • (j ≫ s)) ≫ v = r i j h • ((j ≫ s) ≫ v) :=
    quotientSlice_carrier_smul g _ _
  rw [← Category.assoc i, ← h₁, Category.assoc, ← eq, ← Category.assoc b,
    ← Category.assoc l, h₂, tr, Category.assoc j]

end HodgeAtoms.Stack.CotangentLocal
