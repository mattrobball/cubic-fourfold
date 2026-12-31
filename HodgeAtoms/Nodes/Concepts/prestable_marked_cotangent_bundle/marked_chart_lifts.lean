module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.lift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.split_etale_chart_data

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In a schematic presentation of the marked family, translation from the
constant lift gives the marked lifts, with the perturbation formula on sections. -/
theorem markedCurveInfinitesimalLifts_of_chart {R : CommRingCat.{u}} {n : ℕ}
    (C : MarkedCurveFamily (Spec R) n) (i : Fin n) (N : ModuleCat.{u} R)
    {Y : Scheme.{u}} (q : Y ⟶ Spec R) (a : Spec R ⟶ Y) (ha : a ≫ q = 𝟙 _)
    (e : C.space.left.obj ≅ yoneda.obj Y)
    (hb : e.hom ≫ yoneda.map q = C.space.hom.hom)
    (hm : yoneda.map a ≫ e.inv = (C.marking i).hom) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let T := Spec (CommRingCat.of (TrivSqZeroExt R N))
    let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let D := (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    ∃ E : (D ⟶ J) ≃ markedCurveInfinitesimalLifts C i N,
      ∀ θ, liftPerturbation q k k.ker a (r ≫ a) (e.hom.app (op T) (E θ).val) θ := by
  intro T k r D J
  let : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  have hk := splitEtale_isSquareZero R (Spec R) (Iso.refl _) N
  change HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening (𝟙 _ ≫ k) at hk
  rw [Category.id_comp] at hk
  have hr : k ≫ r = 𝟙 _ := by
    dsimp only [k, r]
    rw [← Spec.map_comp]
    have hbase : CommRingCat.ofHom (TrivSqZeroExt.inlHom R N) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom = 𝟙 R := by
        ext x
        rfl
    rw [hbase]
    exact Spec.map_id R
  obtain ⟨F, hF⟩ := squareZeroSchemeLift_equiv q k hk a (r ≫ a)
    (by rw [← Category.assoc, hr, Category.id_comp])
  let E := (e.app (op T)).toEquiv
  have he (v : C.space.left.obj.obj (op T)) :
      (C.space.hom.hom.app (op T) v = r ∧
       C.space.left.obj.map k.op v = (C.marking i).hom.app (op (Spec R)) (𝟙 _)) ↔
      (k ≫ E v = a ∧ E v ≫ q = (r ≫ a) ≫ q) := by
    have hq : E v ≫ q = C.space.hom.hom.app (op T) v :=
      congrArg (fun l => l.app (op T) v) hb
    have hs : e.hom.app (op (Spec R)) (C.space.left.obj.map k.op v) = k ≫ E v :=
      congrArg (fun l => l v) (e.hom.naturality k.op)
    have hx : e.hom.app (op (Spec R)) ((C.marking i).hom.app (op (Spec R)) (𝟙 _)) = a := by
      have h₀ : e.inv.app (op (Spec R)) a = (C.marking i).hom.app (op (Spec R)) (𝟙 _) := by
        have h := congrArg (fun l => l.app (op (Spec R)) (𝟙 _)) hm
        change e.inv.app (op (Spec R)) (𝟙 _ ≫ a) = _ at h
        rw [Category.id_comp] at h
        exact h
      rw [← h₀]
      exact (e.app (op (Spec R))).toEquiv.apply_symm_apply a
    have hpr : (r ≫ a) ≫ q = r :=
      (Category.assoc r a q).trans ((congrArg (fun z => r ≫ z) ha).trans (Category.comp_id r))
    constructor
    · rintro ⟨hv, hv'⟩
      refine ⟨hs.symm.trans ?_, hq.trans (hv.trans hpr.symm)⟩
      exact (congrArg (fun z => e.hom.app (op (Spec R)) z) hv').trans hx
    · rintro ⟨hv, hv'⟩
      refine ⟨hq.symm.trans (hv'.trans hpr), ?_⟩
      exact (e.app (op (Spec R))).toEquiv.injective (hs.trans (hv.trans hx.symm))
  let G : markedCurveInfinitesimalLifts C i N ≃
      {t : T ⟶ Y // k ≫ t = a ∧ t ≫ q = (r ≫ a) ≫ q} := Equiv.subtypeEquiv E he
  refine ⟨F.trans G.symm, fun θ => ?_⟩
  change liftPerturbation q k k.ker a (r ≫ a) (G (G.symm (F θ))).val θ
  rw [G.apply_symm_apply]
  exact hF θ

end HodgeAtoms.Stack
