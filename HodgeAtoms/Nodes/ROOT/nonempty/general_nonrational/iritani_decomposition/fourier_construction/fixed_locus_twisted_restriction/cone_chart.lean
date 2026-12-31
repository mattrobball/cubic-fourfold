module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_points

public noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open HodgeAtoms.Stack.SmoothAmbientConeGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

/-- Over an affine chart of the ambient scheme, points of the normal cone
correspond to points of the spectrum of the associated graded ring with
the given degree-zero restriction. -/
theorem bigJFixed_cone_chart {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (T : Over U) (a : T.left ⟶ Spec Γ(P,W.1))
    (ha : a ≫ W.property.fromSpec = T.hom ≫ i) :
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := CommRingCat.of (i.ker.ideal W).AssociatedGraded
    let b := Spec.map (CommRingCat.ofHom (algebraMap Γ(P,W.1) (i.ker.ideal W).AssociatedGraded))
    (∀ c : T ⟶ Over.mk i.normalConeToBase, ∃ χ : T.left ⟶ Spec B, χ ≫ b = a ∧
      c.left ≫ (normalConeAmbientGluingIso i).hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W) ∧
    (∀ χ : T.left ⟶ Spec B, χ ≫ b = a → ∃ c : T ⟶ Over.mk i.normalConeToBase,
      c.left ≫ (normalConeAmbientGluingIso i).hom.left ≫ pullback.fst D.toBase i = χ ≫ D.cover.f W) := by
  intro D B b
  let e := normalConeAmbientGluingIso i
  have hb : D.cover.f W ≫ D.toBase = b ≫ W.property.fromSpec :=
    (D.ι_toBase (W : P.AffineZariskiSite)).trans (natTrans_app_f i.ker (W : P.AffineZariskiSite))
  constructor
  · intro c
    let d := c ≫ e.hom
    let t := d.left ≫ pullback.fst D.toBase i
    have ht : t ≫ D.toBase = T.hom ≫ i := by
      change (d.left ≫ pullback.fst _ _) ≫ _ = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ i) (Over.w d)
    have sq := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
      (gradedStructureMap_coequifibered i.ker) (W : P.AffineZariskiSite)
    have he : (a ≫ W.property.isoSpec.inv) ≫ W.1.ι = t ≫ D.toBase := by
      rw [Category.assoc,ht,← ha]
      rfl
    let χ := sq.lift _ _ he
    have hc : χ ≫ D.cover.f W = t := sq.lift_snd _ _ he
    refine ⟨χ, ?_, ?_⟩
    · apply (cancel_mono W.property.isoSpec.inv).mp
      exact (Category.assoc χ b W.property.isoSpec.inv).trans (sq.lift_fst _ _ he)
    · exact (Category.assoc c.left e.hom.left (pullback.fst D.toBase i)).symm.trans hc.symm
  · intro χ hχ
    have comm : (χ ≫ D.cover.f W) ≫ D.toBase = T.hom ≫ i := by
      exact (Category.assoc χ (D.cover.f W) D.toBase).trans
        ((congrArg (χ ≫ ·) hb).trans ((Category.assoc χ b W.property.fromSpec).symm.trans
          ((congrArg (· ≫ W.property.fromSpec) hχ).trans ha)))
    let d : T ⟶ Over.mk (pullback.snd D.toBase i) :=
      Over.homMk (pullback.lift _ _ comm) (pullback.lift_snd _ _ comm)
    refine ⟨d ≫ e.inv, ?_⟩
    rw [← Category.assoc]
    have he : (d ≫ e.inv).left ≫ e.hom.left = d.left :=
      congrArg CommaMorphism.left (by simp : (d ≫ e.inv) ≫ e.hom = d)
    exact (congrArg (· ≫ pullback.fst D.toBase i) he).trans (pullback.lift_fst _ _ comm)

end HodgeAtoms
