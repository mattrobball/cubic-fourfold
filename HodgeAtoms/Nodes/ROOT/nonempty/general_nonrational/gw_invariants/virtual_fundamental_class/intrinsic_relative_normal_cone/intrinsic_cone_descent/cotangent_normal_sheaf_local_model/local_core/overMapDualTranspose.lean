module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.overMapDualEvaluation
public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The transpose on slice sections agrees with the monoidal comparison
for pullback along a slice map. -/
theorem overMapDualTranspose
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    {U V : C} (j : V ⟶ U) (T : Sheaf J CommRingCat.{u+1})
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u+1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify (J.over V) AddCommGrpCat.{u+1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (M : SheafOfModules.{u+1} (ringCatSheaf (T.over U)))
    (N : SheafOfModules.{u+1} (ringCatSheaf (T.over V)))
    (μ : (SheafOfModules.overMap (ringCatSheaf T) j).obj M ⟶ N)
    (t : SheafOfModules.dual N ⟶
        (SheafOfModules.overMap (ringCatSheaf T) j).obj (SheafOfModules.dual M))
    (h : ∀ (B : Over V) (x : (SheafOfModules.dual N).val.obj (op B))
      (z : M.val.obj (op ((Over.map j).obj B))),
      evaluateSheafDualSection (T.over U) M ((Over.map j).obj B) z (t.val.app (op B) x) =
        evaluateSheafDualSection (T.over V) N B (μ.val.app (op B) z) x) :
    let φ := sliceMapRingedMorphism T j
    let Φ := sliceMapRingedMorphism_modulePullbackIso T j
    let P := modulePullback (T.over U) (T.over V) φ
    letI : P.Monoidal := modulePullbackMonoidal _ _ φ
    t ≫ Φ.inv.app (SheafOfModules.dual M) ≫ monoidalInternalDualComparison P M =
      (pre (Φ.hom.app M ≫ μ)).app (𝟙_ _) := by
  intro φ Φ P
  let : P.Monoidal := modulePullbackMonoidal _ _ φ
  let f := t ≫ Φ.inv.app (SheafOfModules.dual M) ≫ monoidalInternalDualComparison P M
  let g := (pre (Φ.hom.app M ≫ μ)).app (𝟙_ _)
  have pair (B : Over V) (x : (SheafOfModules.dual N).val.obj (op B))
      (z : (P.obj M).val.obj (op B)) :
      evaluateSheafDualSection (T.over V) (P.obj M) B z (f.val.app (op B) x) =
      evaluateSheafDualSection (T.over V) (P.obj M) B z (g.val.app (op B) x) := by
    have e := overMapDualEvaluation j T M B ((Φ.hom.app M).val.app (op B) z) (t.val.app (op B) x)
    have hz : (Φ.inv.app M).val.app (op B) ((Φ.hom.app M).val.app (op B) z) = z :=
      congrArg (fun k => k.val.app (op B) z) (Φ.hom_inv_id_app M)
    refine (congrArg (fun w => evaluateSheafDualSection (T.over V) (P.obj M) B w
      (f.val.app (op B) x)) hz.symm).trans ?_
    exact e.trans ((h B x _).trans (evaluateSheafDualSection_pre (R := T.over V) (Φ.hom.app M ≫ μ) z x).symm)
  change f = g
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro B
  ext x
  apply evaluateSheafDualSection_ext (M := P.obj M)
  intro W k z
  let E := evaluateSheafDualSection (T.over V) (P.obj M) W z
  exact (congrArg E (PresheafOfModules.naturality_apply f.val k.op x).symm).trans
    ((pair W _ z).trans (congrArg E (PresheafOfModules.naturality_apply g.val k.op x)))

end HodgeAtoms.Stack
