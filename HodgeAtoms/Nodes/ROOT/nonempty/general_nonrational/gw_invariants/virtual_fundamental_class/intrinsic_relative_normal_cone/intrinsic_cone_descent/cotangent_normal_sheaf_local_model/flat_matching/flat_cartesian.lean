module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.affine_lifts

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack


open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false in
theorem IsBaseChange_of_semilinearEquiv
    {R S R' S' M N M' N' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S'] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module R' M'] [Module R' N'] [Module S' N'] [IsScalarTower R' S' N']
    (f : M →ₗ[R] N) (f' : M' →ₗ[R'] N') (hf : IsBaseChange S' f')
    (σ : R ≃+* R') (τ : S ≃+* S') (i : M ≃+ M') (j : N ≃+ N')
    (hτ : ∀ r, τ (algebraMap R S r) = algebraMap R' S' (σ r))
    (hi : ∀ (r : R) x, i (r • x) = σ r • i x)
    (hj : ∀ (s : S) y, j (s • y) = τ s • j y)
    (comm : ∀ x, j (f x) = f' (i x)) : IsBaseChange S f := by
  let _ : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let _ : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ
  let a : LinearEquiv σ.toRingHom (σ' := σ.symm.toRingHom) S S' :=
    { τ.toAddEquiv with
      map_smul' := fun r s => by
        show τ (r • s) = σ r • τ s
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ] }
  let b : LinearEquiv σ.toRingHom (σ' := σ.symm.toRingHom) M M' :=
    { i with map_smul' := hi }
  let e := ((TensorProduct.congr a b).toAddEquiv.trans hf.equiv.toAddEquiv).trans j.symm
  have he (s : S) (x : M) : e (s ⊗ₜ[R] x) = s • f x := by
    apply j.injective
    change j (j.symm (hf.equiv (τ s ⊗ₜ[R'] i x))) = _
    rw [AddEquiv.apply_symm_apply, hf.equiv_tmul, hj, comm]
  refine IsBaseChange.of_equiv (f := f) (S := S) { e with map_smul' := ?_ } ?_
  · intro s z
    change e (s • z) = s • e z
    induction z using TensorProduct.inductionOn with
    | tmul t x => rw [TensorProduct.smul_tmul', he, he, smul_eq_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  · intro x
    exact (he 1 x).trans (one_smul _ _)


set_option backward.isDefEq.respectTransparency false in

theorem flatSliceAffineBaseChange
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
    ∀ (M : QuasicoherentSheaf V)
      (B C : Over U) (k : C ⟶ B), IsAffine (p.obj B).left → IsAffine (p.obj C).left →
      let O := (T.over U).obj
      letI : Algebra (O.obj (op B)) (O.obj (op C)) := (O.map k.op).hom.toAlgebra
      letI : Module (O.obj (op B)) ((G.obj M).val.obj (op C)) := Module.compHom _ (O.map k.op).hom
      ∀ [IsScalarTower (O.obj (op B)) (O.obj (op C)) ((G.obj M).val.obj (op C))],
        IsBaseChange (O.obj (op C)) (show (G.obj M).val.obj (op B) →ₗ[O.obj (op B)]
          (G.obj M).val.obj (op C) from ((G.obj M).val.map k.op).hom) := by
  intro T W q V p G M B C k hB hC O tower
  letI : Algebra (O.obj (op B)) (O.obj (op C)) := (O.map k.op).hom.toAlgebra
  letI : Module (O.obj (op B)) ((G.obj M).val.obj (op C)) := Module.compHom _ (O.map k.op).hom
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

  let g := f.left
  have h : (⊤ : Y.left.Opens) ≤ g ⁻¹ᵁ ⊤ := le_rfl
  let _ : Algebra Γ(X.left, ⊤) Γ(Y.left, ⊤) := (g.appLE ⊤ ⊤ h).hom.toAlgebra
  let _ : Module Γ(X.left, ⊤) Γ((Scheme.Modules.pullback g).obj N, ⊤) :=
    Module.compHom _ (algebraMap Γ(X.left, ⊤) Γ(Y.left, ⊤))
  have : IsScalarTower Γ(X.left, ⊤) Γ(Y.left, ⊤) Γ((Scheme.Modules.pullback g).obj N, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  let φ : Γ(N, ⊤) →ₗ[Γ(X.left, ⊤)] Γ((Scheme.Modules.pullback g).obj N, ⊤) :=
    { toFun := fun x => g.pullbackSectionsLE N ⊤ ⊤ h x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a b => (g.pullbackSectionsLE N ⊤ ⊤ h).map_smulₛₗ a b }
  have hφ := g.isBaseChange_pullbackSectionsLE N (isAffineOpen_top X.left)
    (isAffineOpen_top Y.left) h (fun _ => rfl) φ (fun _ => rfl)
  refine IsBaseChange_of_semilinearEquiv _ φ hφ (t B) (t C) (u B)
    ((u C).trans d.symm.toAddEquiv) ?_ ?_ ?_ ?_
  · intro z
    have hn : t C (W.obj.map k.op z) = f.left.appTop (t B z) :=
      congrArg ULift.down (NatTrans.naturality_apply r.hom k.op z)
    refine hn.trans ?_
    change g.appTop _ = g.appLE ⊤ ⊤ h _
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rfl
  · intro b x
    exact congrArg ULift.down (ha M (op B) b x)
  · intro b x
    change d.symm (u C (b • x)) = t C b • d.symm (u C x)
    rw [← map_smul]
    exact congrArg d.symm (congrArg ULift.down (ha M (op C) b x))
  · intro x
    apply d.injective
    change d (d.symm (u C _)) = d (g.pullbackSectionsLE N ⊤ ⊤ h (u B x))
    rw [LinearEquiv.apply_symm_apply]
    erw [Scheme.Hom.pullbackSectionsLE_self]
    refine (congrArg ULift.down (NatTrans.naturality_apply (a.hom.app M) k.op x)).trans ?_
    change Scheme.Modules.bigSectionsRestrict M.obj f (u B x) =
      Scheme.Modules.Hom.appₗ isoPull.hom ⊤ (g.pullbackSections N ⊤ (u B x))
    rw [Scheme.Modules.Hom.appₗ_apply]
    exact Scheme.Modules.bigSectionsRestrict_apply M.obj f (u B x)

end HodgeAtoms.Stack
