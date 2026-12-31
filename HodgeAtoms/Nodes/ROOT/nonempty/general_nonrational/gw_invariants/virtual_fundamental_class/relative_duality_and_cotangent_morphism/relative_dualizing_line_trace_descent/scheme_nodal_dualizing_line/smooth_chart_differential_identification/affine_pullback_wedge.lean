module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_ses_determinant_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.pullback_sections_le_delta_tmul
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite exteriorPower
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem pullback_sections_conjugate {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) (M N : Y.Modules) (α : M ⟶ N)
    (P Q : ModuleCat.{u} R) (eM : (Scheme.Modules.pullback f).obj M ≅ tilde P)
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde Q) (φ : P ⟶ Q)
    (hc : (Scheme.Modules.pullback f).map α ≫ eN.hom = eM.hom ≫ tilde.map φ)
    (U : Y.Opens) (V : (Spec R).Opens) (hV : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :
    eN.hom.app V (f.pullbackSectionsLE N U V hV (α.app U s)) =
      (tilde.map φ).app V (eM.hom.app V (f.pullbackSectionsLE M U V hV s)) := by
  rw [← Scheme.Hom.pullbackSectionsLE_naturality]
  have h := congrArg (fun k => k.app V (f.pullbackSectionsLE M U V hV s)) hc
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using h
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem pullback_exterior_factor_wedge {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) (M : Y.Modules) (P : ModuleCat.{u} R)
    (e : (Scheme.Modules.pullback f).obj M ≅ tilde P) (n : ℕ)
    (U : Y.Opens) (V : (Spec R).Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (s : Fin n → Γ(M, U)) (x : Fin n → P)
    (hs : ∀ j, e.hom.app V (f.pullbackSectionsLE M U V hV (s j)) = tilde.toOpen P V (x j)) :
    Scheme.Modules.Hom.app (((Scheme.Modules.pullbackExteriorPowerComparison f n).app M) ≫
      (SheafOfModules.exteriorPower (Spec R).sheaf n).map e.hom) V
      (f.pullbackSectionsLE ((SheafOfModules.exteriorPower Y.sheaf n).obj M) U V hV
        (M.exteriorPowerSections U n (ModuleCat.exteriorPower.mk s))) =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n P).hom.app V
        (tilde.toOpen (P.exteriorPower n) V (ModuleCat.exteriorPower.mk x)) := by
  have hp := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk f M n U V hV s
  have hn := congrArg (fun φ => φ (ModuleCat.exteriorPower.mk
    (fun j => f.pullbackSectionsLE M U V hV (s j))))
    (((Scheme.Modules.pullback f).obj M).exteriorPowerSections_naturality e.hom V n)
  simp only [ModuleCat.comp_apply, ModuleCat.exteriorPower.map_mk] at hn
  change (tilde P).exteriorPowerSections V n (ModuleCat.exteriorPower.mk
      (fun j => e.hom.app V (f.pullbackSectionsLE M U V hV (s j)))) =
    Scheme.Modules.Hom.app ((SheafOfModules.exteriorPower (Spec R).sheaf n).map e.hom) V
      (((Scheme.Modules.pullback f).obj M).exteriorPowerSections V n
        (ModuleCat.exteriorPower.mk (fun j => f.pullbackSectionsLE M U V hV (s j)))) at hn
  have hfun : (fun j => e.hom.app V (f.pullbackSectionsLE M U V hV (s j))) =
      (fun j => tilde.toOpen P V (x j)) := funext hs
  have ht := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk n P V x
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hp]
  refine hn.symm.trans ?_
  rw [hfun, Scheme.Modules.exteriorPowerSections_mk]
  exact ht.symm
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_mu_tmul"]
theorem pullback_mu_tmul {X Y : Scheme.{u}} (f : X ⟶ Y) (M N : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (hV : V ≤ f ⁻¹ᵁ U) (x : Γ(M, U)) (y : Γ(N, U)) :
    (Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).hom.app V
      (Scheme.Modules.tmulRight ((Scheme.Modules.pullback f).obj M)
        (f.pullbackSectionsLE N U V hV y) (f.pullbackSectionsLE M U V hV x)) =
    f.pullbackSectionsLE (M ⊗ N) U V hV (Scheme.Modules.tmulRight M y x) := by
  let e := Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N
  have hδ := HodgeAtoms.pullbackSectionsLE_delta_tmul f M N U V hV x y
  have hδ' : e.inv.app V (f.pullbackSectionsLE (M ⊗ N) U V hV (Scheme.Modules.tmulRight M y x)) =
      Scheme.Modules.tmulRight ((Scheme.Modules.pullback f).obj M)
        (f.pullbackSectionsLE N U V hV y) (f.pullbackSectionsLE M U V hV x) := by
    simpa only [e, Functor.Monoidal.μIso_inv, Scheme.Modules.tmulRight_apply] using hδ
  have hc : e.hom.app V (e.inv.app V
      (f.pullbackSectionsLE (M ⊗ N) U V hV (Scheme.Modules.tmulRight M y x))) =
      f.pullbackSectionsLE (M ⊗ N) U V hV (Scheme.Modules.tmulRight M y x) :=
    Stacks.SheafOfModules.iso_inv_hom_app_apply e.symm (op V) _
  exact (congrArg (e.hom.app V) hδ').symm.trans hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.pullback_affine_wedge_transport"]
theorem pullback_affine_wedge_transport {R : CommRingCat.{u}} {Y : Scheme.{u}} (f : Spec R ⟶ Y) [IsOpenImmersion f]
    (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (N' E' Q' : ModuleCat.{u} R) (a' : N' ⟶ E') (b' : E' ⟶ Q')
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde N')
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde E')
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde Q')
    (ha : (Scheme.Modules.pullback f).map a ≫ eE.hom = eN.hom ≫ tilde.map a')
    (hb : (Scheme.Modules.pullback f).map b ≫ eQ.hom = eE.hom ≫ tilde.map b') :
    let G := Scheme.Modules.pullback f
    let cN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f m).app N) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf m).mapIso eN
    let cE := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (m+1)).app E) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf (m+1)).mapIso eE
    let μ := Functor.Monoidal.μIso G ((SheafOfModules.exteriorPower Y.sheaf m).obj N) Q
    let wF := (cN.inv ⊗ₘ eQ.inv) ≫ μ.hom ≫ G.map w ≫ cE.hom
    ∀ (x : Fin m → N') (v : Fin 1 → E'),
      Scheme.Modules.Hom.app wF ⊤
        (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N'))
          (tilde.toOpen Q' ⊤ (b'.hom (v 0)))
          ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N').hom.app ⊤
            (tilde.toOpen (N'.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk x)))) =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m+1) E').hom.app ⊤
        (tilde.toOpen (E'.exteriorPower (m+1)) ⊤
          (ModuleCat.exteriorPower.mk (Fin.append (a'.hom ∘ x) v))) := by
  classical
  intro G cN cE μ wF x v
  let U := f ''ᵁ (⊤ : (Spec R).Opens)
  have hU : (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ U := by
    dsimp only [U]
    rw [Scheme.Hom.preimage_image_eq]
  have surjN := openImmersion_pullbackSectionsLE_image_top_surjective f N
  have surjE := openImmersion_pullbackSectionsLE_image_top_surjective f E
  let xN : Fin m → Γ(N, U) := fun j => Classical.choose (surjN (eN.inv.app ⊤ (tilde.toOpen N' ⊤ (x j))))
  let vE : Fin 1 → Γ(E, U) := fun j => Classical.choose (surjE (eE.inv.app ⊤ (tilde.toOpen E' ⊤ (v j))))
  have hx (j : Fin m) : f.pullbackSectionsLE N U ⊤ hU (xN j) =
      eN.inv.app ⊤ (tilde.toOpen N' ⊤ (x j)) := Classical.choose_spec (surjN _)
  have hv (j : Fin 1) : f.pullbackSectionsLE E U ⊤ hU (vE j) =
      eE.inv.app ⊤ (tilde.toOpen E' ⊤ (v j)) := Classical.choose_spec (surjE _)
  let dN := N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk xN)
  let dE := E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk vE)
  let eOne : Iso (C := Y.Modules) ((SheafOfModules.exteriorPower Y.sheaf 1).obj E) E :=
    (SheafOfModules.exteriorPowerOneIso Y.sheaf).app E
  let yQ := b.app U (eOne.hom.app U dE)
  have hN : cN.inv.app ⊤ ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N').hom.app ⊤
      (tilde.toOpen (N'.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk x))) =
      f.pullbackSectionsLE ((SheafOfModules.exteriorPower Y.sheaf m).obj N) U ⊤ hU dN := by
    have hnx (j : Fin m) : eN.hom.app ⊤ (f.pullbackSectionsLE N U ⊤ hU (xN j)) =
        tilde.toOpen N' ⊤ (x j) := by
      rw [hx]
      exact Stacks.SheafOfModules.iso_inv_hom_app_apply eN.symm (op ⊤) _
    have hn := pullback_exterior_factor_wedge f N N' eN m U ⊤ hU xN x hnx
    change cN.hom.app ⊤ (f.pullbackSectionsLE _ U ⊤ hU dN) = _ at hn
    exact (congrArg (cN.inv.app ⊤) hn).symm.trans
      (Stacks.SheafOfModules.iso_inv_hom_app_apply cN (op ⊤) _)
  have hQ : eQ.inv.app ⊤ (tilde.toOpen Q' ⊤ (b'.hom (v 0))) =
      f.pullbackSectionsLE Q U ⊤ hU yQ := by
    have h1 : eOne.hom.app U dE = vE 0 :=
      exteriorPowerOneIso_hom_app_sections_mk E U vE
    have hqq := pullback_sections_conjugate f E Q b E' Q' eE eQ b' hb U ⊤ hU (vE 0)
    rw [hv 0] at hqq
    have hc : eE.hom.app ⊤ (eE.inv.app ⊤ (tilde.toOpen E' ⊤ (v 0))) = tilde.toOpen E' ⊤ (v 0) :=
      Stacks.SheafOfModules.iso_inv_hom_app_apply eE.symm (op ⊤) _
    rw [hc] at hqq
    have ht := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen b' ⊤ (v 0)
    change (tilde.map b').app ⊤ (tilde.toOpen E' ⊤ (v 0)) = _ at ht
    rw [ht] at hqq
    dsimp only [yQ]
    rw [h1]
    exact (congrArg (eQ.inv.app ⊤) hqq).symm.trans
      (Stacks.SheafOfModules.iso_inv_hom_app_apply eQ (op ⊤) _)
  have hE : cE.hom.app ⊤ (f.pullbackSectionsLE
      ((SheafOfModules.exteriorPower Y.sheaf (m+1)).obj E) U ⊤ hU
      (E.exteriorPowerSections U (m+1) (ModuleCat.exteriorPower.mk
        (Fin.append (fun j => a.app U (xN j)) vE)))) =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m+1) E').hom.app ⊤
        (tilde.toOpen (E'.exteriorPower (m+1)) ⊤
          (ModuleCat.exteriorPower.mk (Fin.append (a'.hom ∘ x) v))) := by
    have hes (j : Fin (m+1)) : eE.hom.app ⊤ (f.pullbackSectionsLE E U ⊤ hU
        (Fin.append (fun k => a.app U (xN k)) vE j)) =
        tilde.toOpen E' ⊤ (Fin.append (a'.hom ∘ x) v j) := by
      refine Fin.addCases ?_ ?_ j
      · intro k
        simp only [Fin.append_left, Function.comp_apply]
        have hk := pullback_sections_conjugate f N E a N' E' eN eE a' ha U ⊤ hU (xN k)
        rw [hx k] at hk
        have hc : eN.hom.app ⊤ (eN.inv.app ⊤ (tilde.toOpen N' ⊤ (x k))) = tilde.toOpen N' ⊤ (x k) :=
          Stacks.SheafOfModules.iso_inv_hom_app_apply eN.symm (op ⊤) _
        rw [hc] at hk
        have ht := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen a' ⊤ (x k)
        change (tilde.map a').app ⊤ (tilde.toOpen N' ⊤ (x k)) = _ at ht
        exact hk.trans ht
      · intro k
        simp only [Fin.append_right]
        rw [hv k]
        exact Stacks.SheafOfModules.iso_inv_hom_app_apply eE.symm (op ⊤) _
    exact pullback_exterior_factor_wedge f E E' eE (m+1) U ⊤ hU _ _ hes
  have hW := sheaf_wedge_equation_sections N E Q m a b w hw U xN vE
  change wF.app ⊤ _ = _
  dsimp only [wF]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [sheafTensorHom_app_tmulRight ⊤ cN.inv eQ.inv _ _, hN, hQ]
  erw [pullback_mu_tmul f ((SheafOfModules.exteriorPower Y.sheaf m).obj N) Q U ⊤ hU dN yQ]
  erw [Scheme.Hom.pullbackSectionsLE_naturality, hW, hE]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_pullback_wedge_determinant"]
theorem affine_pullback_wedge_determinant {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f]
    (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (N' E' Q' : ModuleCat.{u} R)
    [Module.Finite R N'] [Module.Projective R N'] [Module.Finite R Q'] [Module.Projective R Q']
    (hN : ∀ p, Module.rankAtStalk (R := R) N' p = m)
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q' p = 1)
    (a' : N' ⟶ E') (b' : E' ⟶ Q')
    (ha' : Function.Injective a'.hom) (hab' : Function.Exact a'.hom b'.hom)
    (hb' : Function.Surjective b'.hom)
    (eN : (Scheme.Modules.pullback f).obj N ≅ tilde N')
    (eE : (Scheme.Modules.pullback f).obj E ≅ tilde E')
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde Q')
    (ha : (Scheme.Modules.pullback f).map a ≫ eE.hom = eN.hom ≫ tilde.map a')
    (hb : (Scheme.Modules.pullback f).map b ≫ eQ.hom = eE.hom ≫ tilde.map b') :
    let G := Scheme.Modules.pullback f
    let cN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f m).app N) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf m).mapIso eN
    let cE := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (m+1)).app E) ≪≫
      (SheafOfModules.exteriorPower (Spec R).sheaf (m+1)).mapIso eE
    let μ := Functor.Monoidal.μIso G ((SheafOfModules.exteriorPower Y.sheaf m).obj N) Q
    let wF := (cN.inv ⊗ₘ eQ.inv) ≫ μ.hom ≫ G.map w ≫ cE.hom
    (tilde.functor R).map (ModuleCat.ofHom (sesDetIso hN hQ a'.hom b'.hom ha' hab' hb').toLinearMap) =
      (Functor.Monoidal.μIso (tilde.functor R) (N'.exteriorPower m) (Q'.exteriorPower 1)).inv ≫
      ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N').hom ⊗ₘ
        (tilde.functor R).map (ModuleCat.exteriorPower.iso₁ Q').hom) ≫ wF ≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E').inv := by
  intro G cN cE μ wF
  apply affine_ses_determinant_compatibility_of_sections N' E' Q' m hN hQ a' b' ha' hab' hb' wF
  exact pullback_affine_wedge_transport f N E Q m a b w hw N' E' Q' a' b' eN eE eQ ha hb
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.wedge_equation_remove_degree_cast"]
theorem wedge_equation_remove_degree_cast {Y : Scheme.{u}}
    (N E Q : Y.Modules) (m k : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (h : m + 1 = k)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ≅
      (SheafOfModules.exteriorPower Y.sheaf k).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w.hom =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1 ≫
        eqToHom (congrArg (fun j => (SheafOfModules.exteriorPower Y.sheaf j).obj E) h)) :
    let w' := w ≪≫ eqToIso (congrArg (fun j => (SheafOfModules.exteriorPower Y.sheaf j).obj E) h.symm)
    (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w'.hom =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1 := by
  intro w'
  dsimp only [w', Iso.trans_hom]
  rw [← Category.assoc, hw]
  simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
end HodgeAtoms
