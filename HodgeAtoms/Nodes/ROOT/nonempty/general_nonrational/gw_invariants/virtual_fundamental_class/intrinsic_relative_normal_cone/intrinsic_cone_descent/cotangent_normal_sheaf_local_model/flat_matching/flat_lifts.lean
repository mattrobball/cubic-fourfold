module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.affine_lifts

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On affine tests in a big flat slice, restrictions of sections generate,
and linear lifts over the first test extend to the second. -/
theorem flatSlice_section_lifts
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{1} F.CoGrothendieck) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let W := ringCatSheaf (T.over U)
    let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (q.obj U).base
    let G := (flatSlice_vectorModuleRealization F site U).choose_spec.choose
    ∀ (M : QuasicoherentSheaf V) (P : SheafOfModules.{1} W)
      (B C : Over U) (k : C ⟶ B), IsAffine (p.obj B).left → IsAffine (p.obj C).left →
      ∀ l : (G.obj M).val.obj (op B) →ₗ[W.obj.obj (op B)] P.val.obj (op B),
      let e := fun m => (show (G.obj M).val.obj (op C) from (G.obj M).val.map k.op m)
      Submodule.span (W.obj.obj (op C)) (Set.range e) = ⊤ ∧
      ∃ L : (G.obj M).val.obj (op C) →ₗ[W.obj.obj (op C)] P.val.obj (op C),
        ∀ m, L (e m) = P.val.map k.op (l m) := by
  intro T W q V p G M P B C k hB hC l e
  let r := (flatSlice_vectorModuleRealization F site U).choose
  obtain ⟨a, ha⟩ := (flatSlice_vectorModuleRealization F site U).choose_spec.choose_spec.2
  let X := p.obj B
  let Y := p.obj C
  let f := p.map k
  let N := (Scheme.Modules.pullback X.hom).obj M.obj
  have : N.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback X.hom M.obj
  let isoPull : (Scheme.Modules.pullback f.left).obj N ≅ (Scheme.Modules.pullback Y.hom).obj M.obj :=
    (Scheme.Modules.pullbackComp f.left X.hom).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr (Over.w f)).app M.obj
  let d : Γ((Scheme.Modules.pullback f.left).obj N, ⊤) ≃ₗ[Γ(Y.left, ⊤)] Γ((Scheme.Modules.pullback Y.hom).obj M.obj, ⊤) := LinearEquiv.ofLinearMap (Scheme.Modules.Hom.appₗ isoPull.hom ⊤)
    (Scheme.Modules.Hom.appₗ isoPull.inv ⊤)
    (by rw [← Scheme.Modules.Hom.appₗ_comp, Iso.inv_hom_id, Scheme.Modules.Hom.appₗ_id])
    (by rw [← Scheme.Modules.Hom.appₗ_comp, Iso.hom_inv_id, Scheme.Modules.Hom.appₗ_id])
  let u (Z : Over U) : (G.obj M).val.obj (op Z) ≃+
      Γ((Scheme.Modules.pullback (p.obj Z).hom).obj M.obj, ⊤) :=
    { toEquiv := ((forget AddCommGrpCat.{1}).mapIso ((a.app M).app (op Z))).toEquiv.trans Equiv.ulift
      map_add' := fun x y => congrArg ULift.down (map_add ((a.hom.app M).app (op Z)).hom x y) }
  let t (Z : Over U) : W.obj.obj (op Z) ≃+* Γ((p.obj Z).left, ⊤) :=
    (r.app (op Z)).ringCatIsoToRingEquiv.trans ULift.ringEquiv
  have compat (Z : Over U) (b : Γ((p.obj Z).left, ⊤)) (x) :
      (u Z).symm (b • x) = (t Z).symm b • (u Z).symm x := by
    apply (u Z).injective
    rw [AddEquiv.apply_symm_apply]
    have hu (b' : W.obj.obj (op Z)) (z) :
        u Z (b' • z) = t Z b' • u Z z := congrArg ULift.down (ha M (op Z) b' z)
    rw [hu, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let j := d.toAddEquiv.trans (u C).symm
  refine affine_pullback_section_lifts f.left N (A := (T.over U).obj.obj (op C)) (Q := P.val.obj (op C)) (P := (G.obj M).val.obj (op C))
    (t C).symm (u B).symm.toEquiv j ?_ e (fun m => (show P.val.obj (op C) from P.val.map k.op (l m))) ?_ ?_ ?_
  · intro b x
    change (u C).symm (d (b • x)) = _
    rw [map_smul, compat]
    rfl
  · intro m
    apply (u C).injective
    have nat (z : (G.obj M).val.obj (op B)) :
        u C (e z) = Scheme.Modules.bigSectionsRestrict M.obj f (u B z) :=
      congrArg ULift.down (NatTrans.naturality_apply (a.hom.app M) k.op z)
    change u C (e ((u B).symm m)) = u C ((u C).symm _)
    rw [nat, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    change _ = Scheme.Modules.Hom.appₗ isoPull.hom ⊤ (f.left.pullbackSections N ⊤ m)
    rw [Scheme.Modules.Hom.appₗ_apply]
    exact Scheme.Modules.bigSectionsRestrict_apply M.obj f m
  · intro m n
    change P.val.map k.op (l ((u B).symm (m + n))) = _
    rw [map_add, map_add, map_add (P.val.map k.op).hom]
    rfl
  · intro b m
    change P.val.map k.op (l ((u B).symm (b • m))) = _
    rw [compat, map_smul, P.val.map_smul]
    have ht : W.obj.map k.op ((t B).symm b) = (t C).symm (f.left.appTop b) := by
      apply (t C).injective
      rw [RingEquiv.apply_symm_apply]
      have hn (z : W.obj.obj (op B)) :
          t C (W.obj.map k.op z) = f.left.appTop (t B z) :=
        congrArg ULift.down (NatTrans.naturality_apply r.hom k.op z)
      rw [hn, RingEquiv.apply_symm_apply]
    rw [ht]
    rfl

end HodgeAtoms.Stack
