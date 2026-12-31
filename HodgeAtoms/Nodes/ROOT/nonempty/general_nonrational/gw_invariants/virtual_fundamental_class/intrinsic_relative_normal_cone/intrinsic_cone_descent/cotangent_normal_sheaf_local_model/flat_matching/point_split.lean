module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_mate_iso_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- At a point with surjective scalar evaluation and bijective mate evaluation,
the pullback values determine a linear section of the module map. -/
theorem modulePullback_section_split
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf R))
    (N' : SheafOfModules.{w} (ringCatSheaf S)) (α : (modulePullback R S φ).obj N ⟶ N')
    {W : C} {U : D}
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U))
    (hs : Function.Surjective (cotangentPulledBackRingSections φ.geometric φ.structureMap p)) :
    let e (m : N.val.obj (op W)) : N'.val.obj (op U) := evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj N')
      φ.geometric p ((modulePullbackMateOnTypes φ N N' α).hom.app (op W) m)
    Function.Bijective e →
      ∃ l : N'.val.obj (op U) →ₗ[(ringCatSheaf S).obj.obj (op U)]
        ((modulePullback R S φ).obj N).val.obj (op U),
        ∀ m, l (e m) = modulePullbackPointValue φ N p m := by
  classical
  intro e he
  let a := (α.val.app (op U)).hom
  let y := modulePullbackPointValue φ N p
  have hy : ∀ m, a (y m) = e m := by
    intro m
    unfold y
    rw [modulePullbackPointValue_eq]
    have h1 := modulePullbackMateOnTypes_section φ N N' α (op W) m
    exact ((congrArg (evaluateDirectImageSection φ.geometric p) h1).trans
      (evaluateDirectImageSection_map φ.geometric _ p _)).symm
  let l := y ∘ (Equiv.ofBijective e he).symm
  have hl (m) : l (e m) = y m :=
    congrArg y ((Equiv.ofBijective e he).symm_apply_apply m)
  obtain ⟨ha, hm⟩ := modulePullbackPointValue_linear φ N p
  refine ⟨{ toFun := l, map_add' := ?_, map_smul' := ?_ }, hl⟩
  · intro x z
    obtain ⟨m, rfl⟩ := he.surjective x
    obtain ⟨n, rfl⟩ := he.surjective z
    have eq : e (m + n) = e m + e n := by
      rw [← hy, ← hy, ← hy]
      unfold y
      rw [ha, map_add]
    rw [← eq, hl, hl, hl]
    exact ha m n
  · intro b x
    obtain ⟨m, rfl⟩ := he.surjective x
    obtain ⟨c, hc⟩ := hs b
    have h : y (c • m) = b • y m := by
      unfold y
      rw [hm, hc]
    have eq : e (c • m) = b • e m := by rw [← hy, ← hy, h, map_smul]
    change l (b • e m) = b • l (e m)
    rw [← eq, hl, hl, h]

end HodgeAtoms.Stack
