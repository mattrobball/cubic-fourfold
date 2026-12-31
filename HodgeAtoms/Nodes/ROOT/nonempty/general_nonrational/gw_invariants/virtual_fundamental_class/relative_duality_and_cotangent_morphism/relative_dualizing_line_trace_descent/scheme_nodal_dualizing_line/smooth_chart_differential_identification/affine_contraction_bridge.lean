module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_wedge_tensor_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_contraction_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tilde_dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.tilde_tensor_square
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_contraction_bridge"]
theorem affine_contraction_bridge {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f] (N Q E : Y.Modules) [N.IsFinitePresentation]
    (w : N ⊗ Q ≅ E) (N' Q' P : ModuleCat.{u} R) (m : ℕ)
    [Module.FinitePresentation R (N'.exteriorPower m)]
    (e : ((⋀[R]^m N') ⊗[R] (⋀[R]^1 Q')) ≃ₗ[R] P)
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde (N'.exteriorPower m))
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde (Q'.exteriorPower 1))
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde P)
    (k : P ⊗[R] (Module.Dual R (⋀[R]^m N')) →ₗ[R] (⋀[R]^1 Q'))
    (hk : ∀ (u : Fin m → N') (v : Fin 1 → Q') (ψ : Module.Dual R (⋀[R]^m N')),
      k (e (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) ⊗ₜ[R] ψ) =
        ψ (ιMulti R m u) • ιMulti R 1 v) :
    let G := Scheme.Modules.pullback f
    let T := tilde.functor R
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let D' := ModuleCat.of R (Module.Dual R (⋀[R]^m N'))
    let j : D' ≅ (ihom (N'.exteriorPower m)).obj (𝟙_ (ModuleCat R)) :=
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := N'.exteriorPower m)
        (N := 𝟙_ (ModuleCat R))).toModuleIso.symm
    let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
      (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
      (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
    let d := T.mapIso j ≪≫ (TauCeti.AlgebraicGeometry.tildeIhomIso (N'.exteriorPower m)).app
      (𝟙_ (ModuleCat R)) ≪≫ (ihom (T.obj (N'.exteriorPower m))).mapIso
        (Functor.Monoidal.εIso T).symm
    let ed := c ≪≫ (MonoidalClosed.internalHom.mapIso eN.symm.op).app (𝟙_ (Spec R).Modules) ≪≫ d.symm
    let μN := Functor.Monoidal.μIso G N Q
    let μE := Functor.Monoidal.μIso G E D
    let α := μE.symm ≪≫ MonoidalCategory.tensorIso eE ed ≪≫ Functor.Monoidal.μIso T P D'
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    μN.hom ≫ G.map w.hom ≫ eE.hom =
      (eN.hom ⊗ₘ eQ.hom) ≫ (Functor.Monoidal.μIso T (N'.exteriorPower m)
        (Q'.exteriorPower 1)).hom ≫ T.map (ModuleCat.ofHom e.toLinearMap) →
    α.inv ≫ G.map σ ≫ eQ.hom = T.map (ModuleCat.ofHom k) := by
  classical
  intro G T D D' j c d ed μN μE α σ hw
  apply affine_wedge_tensor_tilde_hom_ext N' Q' P D' (Q'.exteriorPower 1) m e _ k
  intro u v ψ
  let x := ιMulti R m u
  let y := ιMulti R 1 v
  let U := f ''ᵁ (⊤ : (Spec R).Opens)
  have hU : (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ U := by
    dsimp only [U]
    rw [Scheme.Hom.preimage_image_eq]
  let sx := Classical.choose (openImmersion_pullbackSectionsLE_image_top_surjective f N
    (eN.inv.app ⊤ (tilde.toOpen (N'.exteriorPower m) ⊤ x)))
  let sy := Classical.choose (openImmersion_pullbackSectionsLE_image_top_surjective f Q
    (eQ.inv.app ⊤ (tilde.toOpen (Q'.exteriorPower 1) ⊤ y)))
  let sψ := Classical.choose (openImmersion_pullbackSectionsLE_image_top_surjective f D
    (ed.inv.app ⊤ (tilde.toOpen D' ⊤ ψ)))
  let px := f.pullbackSectionsLE N U ⊤ hU sx
  let py := f.pullbackSectionsLE Q U ⊤ hU sy
  let pψ := f.pullbackSectionsLE D U ⊤ hU sψ
  have hx : px = eN.inv.app ⊤ (tilde.toOpen (N'.exteriorPower m) ⊤ x) := Classical.choose_spec (openImmersion_pullbackSectionsLE_image_top_surjective f N
      (eN.inv.app ⊤ (tilde.toOpen (N'.exteriorPower m) ⊤ x)))
  have hy : py = eQ.inv.app ⊤ (tilde.toOpen (Q'.exteriorPower 1) ⊤ y) := Classical.choose_spec (openImmersion_pullbackSectionsLE_image_top_surjective f Q
      (eQ.inv.app ⊤ (tilde.toOpen (Q'.exteriorPower 1) ⊤ y)))
  have hψ : pψ = ed.inv.app ⊤ (tilde.toOpen D' ⊤ ψ) := Classical.choose_spec (openImmersion_pullbackSectionsLE_image_top_surjective f D
      (ed.inv.app ⊤ (tilde.toOpen D' ⊤ ψ)))
  let z := μE.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj E) pψ
    ((G.map w.hom).app ⊤ (μN.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj N) py px))))
  have hN : eN.hom.app ⊤ px = tilde.toOpen (N'.exteriorPower m) ⊤ x := by
    rw [hx]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply eN.symm (op ⊤) _
  have hQ : eQ.hom.app ⊤ py = tilde.toOpen (Q'.exteriorPower 1) ⊤ y := by
    rw [hy]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply eQ.symm (op ⊤) _
  have hD : ed.hom.app ⊤ pψ = tilde.toOpen D' ⊤ ψ := by
    rw [hψ]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply ed.symm (op ⊤) _
  have hE : eE.hom.app ⊤ ((G.map w.hom).app ⊤
      (μN.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj N) py px))) =
      tilde.toOpen P ⊤ (e (x ⊗ₜ[R] y)) := by
    exact tilde_tensor_square_on_sections (G.obj N) (G.obj Q) (G.obj E)
      (N'.exteriorPower m) (Q'.exteriorPower 1) P eN eQ eE
      (μN.hom ≫ G.map w.hom) e.toLinearMap (by simpa only [Category.assoc] using hw)
      px py x y hN hQ
  have hα : α.hom.app ⊤ z = tilde.toOpen (ModuleCat.of R (P ⊗[R] D')) ⊤ (e (x ⊗ₜ[R] y) ⊗ₜ[R] ψ) := by
    change (Functor.Monoidal.μIso T P D').hom.app ⊤
      ((eE.hom ⊗ₘ ed.hom).app ⊤ (μE.inv.app ⊤
        (μE.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj E) pψ
          ((G.map w.hom).app ⊤ (μN.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj N) py px))))))) = _
    let t := Scheme.Modules.tmulRight (G.obj E) pψ
      ((G.map w.hom).app ⊤ (μN.hom.app ⊤ (Scheme.Modules.tmulRight (G.obj N) py px)))
    have hc : μE.inv.app ⊤ (μE.hom.app ⊤ t) = t :=
      Stacks.SheafOfModules.iso_inv_hom_app_apply μE (op ⊤) t
    change (Functor.Monoidal.μIso T P D').hom.app ⊤
      ((eE.hom ⊗ₘ ed.hom).app ⊤ (μE.inv.app ⊤ (μE.hom.app ⊤ t))) = _
    rw [hc]
    dsimp only [t]
    erw [sheafTensorHom_app_tmulRight ⊤ eE.hom ed.hom pψ _]
    rw [hE, hD]
    let μT := Functor.Monoidal.μIso T P D'
    let p := tilde.toOpen (ModuleCat.of R (P ⊗[R] D')) ⊤ (e (x ⊗ₜ[R] y) ⊗ₜ[R] ψ)
    let t := Scheme.Modules.tmulRight (T.obj P) (tilde.toOpen D' ⊤ ψ) (tilde.toOpen P ⊤ (e (x ⊗ₜ[R] y)))
    have hinv : μT.inv.app ⊤ p = t := tilde_tensor_delta_tmul P D' (e (x ⊗ₜ[R] y)) ψ
    change μT.hom.app ⊤ t = p
    rw [← hinv]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply μT.symm (op ⊤) _
  have hσ : eQ.hom.app ⊤ ((G.map σ).app ⊤ z) =
      tilde.toOpen (Q'.exteriorPower 1) ⊤ (ψ x • y) := by
    have hcon := pullback_contraction_eval f N Q E w U ⊤ hU sx sy sψ
    have hc : c.hom = (G.ihomComparison N).app (𝟙_ Y.Modules) ≫
        (ihom (G.obj N)).map (Functor.OplaxMonoidal.η G) := by
      dsimp only [c, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
      rw [Scheme.Modules.pullback_η]
    have hdual : ((pre eN.inv).app (𝟙_ (Spec R).Modules)).app ⊤ (c.hom.app ⊤ pψ) =
        d.hom.app ⊤ (tilde.toOpen D' ⊤ ψ) := by
      have hd := congrArg (d.hom.app ⊤) hD
      dsimp only [ed, Iso.trans_hom, Functor.mapIso_hom, MonoidalClosed.internalHom_map] at hd
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hd
      have hcancel : d.hom.app ⊤ (d.inv.app ⊤
          (((pre eN.inv).app (𝟙_ (Spec R).Modules)).app ⊤ (c.hom.app ⊤ pψ))) =
          ((pre eN.inv).app (𝟙_ (Spec R).Modules)).app ⊤ (c.hom.app ⊤ pψ) :=
        Stacks.SheafOfModules.iso_inv_hom_app_apply d.symm (op ⊤) _
      change d.hom.app ⊤ (d.inv.app ⊤
        (((pre eN.inv).app (𝟙_ (Spec R).Modules)).app ⊤ (c.hom.app ⊤ pψ))) = _ at hd
      exact hcancel.symm.trans hd
    have he := sheaf_dual_eval_iso (G.obj N) (T.obj (N'.exteriorPower m)) eN ⊤ px (c.hom.app ⊤ pψ)
    have hpair : Scheme.Modules.tmulRight (T.obj (N'.exteriorPower m))
        (((pre eN.inv).app (𝟙_ (Spec R).Modules)).app ⊤ (c.hom.app ⊤ pψ)) (eN.hom.app ⊤ px) =
        Scheme.Modules.tmulRight (T.obj (N'.exteriorPower m))
          (d.hom.app ⊤ (tilde.toOpen D' ⊤ ψ)) (tilde.toOpen (N'.exteriorPower m) ⊤ x) :=
      congrArg₂ (fun a b => Scheme.Modules.tmulRight (T.obj (N'.exteriorPower m)) a b) hdual hN
    have heval : ((ihom.ev (G.obj N)).app (𝟙_ (Spec R).Modules)).app ⊤
        (Scheme.Modules.tmulRight (G.obj N) (c.hom.app ⊤ pψ) px) =
        (Functor.OplaxMonoidal.η T).app ⊤ (tilde.toOpen (𝟙_ (ModuleCat R)) ⊤ (ψ x)) := by
      exact he.symm.trans ((congrArg (((ihom.ev (T.obj (N'.exteriorPower m))).app
        (𝟙_ (Spec R).Modules)).app ⊤) hpair).trans (tilde_dual_eval_tmul (N'.exteriorPower m) x ψ))
    let r := ((ihom.ev (G.obj N)).app (𝟙_ (Spec R).Modules)).app ⊤
      (Scheme.Modules.tmulRight (G.obj N) (c.hom.app ⊤ pψ) px)
    have hcon' : (G.map σ).app ⊤ z = (ρ_ (G.obj Q)).hom.app ⊤
        (Scheme.Modules.tmulRight (G.obj Q) r py) := by
      change _ = _ at hcon
      rw [← hc] at hcon
      exact hcon
    rw [hcon']
    have hnat := congrArg (fun k : G.obj Q ⊗ 𝟙_ (Spec R).Modules ⟶ T.obj (Q'.exteriorPower 1) =>
      k.app ⊤ (Scheme.Modules.tmulRight (G.obj Q) r py))
      (MonoidalCategory.rightUnitor_naturality eQ.hom)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hnat
    rw [← MonoidalCategory.tensorHom_id] at hnat
    erw [sheafTensorHom_app_tmulRight ⊤ eQ.hom (𝟙 (𝟙_ (Spec R).Modules)) r py] at hnat
    simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hnat
    change r = (Functor.OplaxMonoidal.η T).app ⊤
      (tilde.toOpen (𝟙_ (ModuleCat R)) ⊤ (ψ x)) at heval
    rw [hQ, heval] at hnat
    rw [heval]
    exact hnat.symm.trans (tilde_rightUnitor_tmul (Q'.exteriorPower 1) y (ψ x))
  have hz : α.inv.app ⊤ (tilde.toOpen (ModuleCat.of R (P ⊗[R] D')) ⊤
      (e (x ⊗ₜ[R] y) ⊗ₜ[R] ψ)) = z := by
    rw [← hα]
    have h := congrArg (fun k : G.obj (E ⊗ D) ⟶ G.obj (E ⊗ D) => k.app ⊤ z) α.hom_inv_id
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using h
  change eQ.hom.app ⊤ ((G.map σ).app ⊤ (α.inv.app ⊤
    (tilde.toOpen (ModuleCat.of R (P ⊗[R] D')) ⊤ (e (x ⊗ₜ[R] y) ⊗ₜ[R] ψ)))) = _
  rw [hz, hσ]
  exact congrArg (tilde.toOpen (Q'.exteriorPower 1) ⊤) (hk u v ψ).symm
end HodgeAtoms
