module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.lift_comparison
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {n : ℕ} {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
  {Mabs Babs : SchPseudofunctor.{0}}
  (p₀ : M₀ ⟶ prestableCurveStack n S)
  (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
  (iB : prestableCurveStack n S ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
  (p : Mabs ⟶ Babs) (bCurve : Babs ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the comparison at the classifying point of the atlas along a test map. -/
theorem forgettingChartRestriction
    {T W : Over S} (f : W ⟶ T)
    (H : (schemeStack T.left).toSchPseudofunctor ⟶ Mabs)
    (x : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩)
    (u : M₀.obj ⟨op T⟩)
    (σ : (H.app ⟨op T.left⟩).toFunctor.obj x ≅ (iM.app ⟨op T⟩).toFunctor.obj u)
    (w : (schemeStack T.left).toSchPseudofunctor.obj ⟨op W.left⟩)
    (hw : ((schemeStack T.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj x = w) :
    let v := f.left.op.toLoc
    let F := (H ≫ p) ≫ bCurve
    let τ := (H.app ⟨op W.left⟩).toFunctor.mapIso (eqToIso hw.symm) ≪≫
      (Cat.Hom.toNatIso (H.naturality v)).app x ≪≫
      (Mabs.map v).toFunctor.mapIso σ ≪≫
      ((Cat.Hom.toNatIso (iM.naturality f.op.toLoc)).app u).symm
    ((F.naturality v).inv.toNatTrans.app x ≫
      (F.app ⟨op W.left⟩).toFunctor.map (eqToHom hw) ≫
      (bCurve.app ⟨op W.left⟩).toFunctor.map ((p.app ⟨op W.left⟩).toFunctor.map τ.hom) ≫
      liftCurveComparison p₀ iM iB p bCurve ib ip ((M₀.map f.op.toLoc).toFunctor.obj u)) ≫
      (p₀.naturality f.op.toLoc).hom.toNatTrans.app u =
    ((markedCurveStack n).map v).toFunctor.map
      ((bCurve.app ⟨op T.left⟩).toFunctor.map ((p.app ⟨op T.left⟩).toFunctor.map σ.hom) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip u) := by
  subst w
  intro v F τ
  let m := (Cat.Hom.toNatIso (iM.naturality f.op.toLoc)).app u
  let j := (Cat.Hom.toNatIso (H.naturality v)).app x
  let B := (bCurve.app ⟨op W.left⟩).toFunctor
  let P := (p.app ⟨op W.left⟩).toFunctor
  let A := (Mabs.map v).toFunctor
  let K := ((markedCurveStack n).map v).toFunctor
  have hτ : τ.hom ≫ m.hom = j.hom ≫ A.map σ.hom := by
    change ((H.app ⟨op W.left⟩).toFunctor.map (𝟙 _) ≫ j.hom ≫ A.map σ.hom ≫ m.inv) ≫ m.hom = _
    erw [(H.app ⟨op W.left⟩).toFunctor.map_id, Category.id_comp, Category.assoc, Category.assoc,
      m.inv_hom_id, Category.comp_id]
  have hm : m.hom = (iM.naturality f.op.toLoc).hom.toNatTrans.app u := by
    simp only [m, Iso.app_hom, Cat.Hom.toNatIso_hom]
  have hj : j.hom = (H.naturality v).hom.toNatTrans.app x := by
    simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom]
  have hc : (F.naturality v).hom.toNatTrans.app x =
      B.map (P.map j.hom) ≫ B.map ((p.naturality v).hom.toNatTrans.app
        ((H.app ⟨op T.left⟩).toFunctor.obj x)) ≫
        (bCurve.naturality v).hom.toNatTrans.app ((H ≫ p).app ⟨op T.left⟩ |>.toFunctor.obj x) := by
    unfold F
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, hj]
    erw [B.map_comp]
    exact Category.assoc _ _ _
  let e := (Cat.Hom.toNatIso (F.naturality v)).app x
  have ei : e.inv = (F.naturality v).inv.toNatTrans.app x := by
    simp only [e, Iso.app_inv, Cat.Hom.toNatIso_inv]
  have eh : e.hom = (F.naturality v).hom.toNatTrans.app x := by
    simp only [e, Iso.app_hom, Cat.Hom.toNatIso_hom]
  have hr := lift_comparison_restrict_scheme p bCurve v m
    ((p₀.naturality f.op.toLoc).hom.toNatTrans.app u)
    (liftCurveComparison p₀ iM iB p bCurve ib ip u)
    (liftCurveComparison p₀ iM iB p bCurve ib ip ((M₀.map f.op.toLoc).toFunctor.obj u))
    (by rw [hm]; exact liftCurveComparison_restrict p₀ iM iB p bCurve ib ip f.op.toLoc u)
    (𝟙 _) e.inv j (𝟙 _) (by
      erw [← hc, ← eh, e.inv_hom_id, K.map_id, Category.id_comp]; rfl) σ.symm τ.symm (by
        change τ.inv ≫ j.hom = m.hom ≫ A.map σ.inv
        erw [Iso.inv_comp_eq, ← Category.assoc, hτ, Category.assoc, ← A.map_comp,
          σ.hom_inv_id, A.map_id, Category.comp_id])
  erw [eqToHom_refl, (F.app ⟨op W.left⟩).toFunctor.map_id, Category.id_comp, ← ei]
  erw [Category.id_comp, Category.id_comp] at hr
  exact hr

end HodgeAtoms.Stack
