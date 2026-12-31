module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_tilde_tensor_sections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite exteriorPower
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem affineExteriorTensor_tilde_hom_ext {R : CommRingCat.{u}}
    (N Q P : ModuleCat.{u} R) (m : ℕ)
    (t : (tilde.functor R).obj (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⟶
      (tilde.functor R).obj P)
    (g : ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q)) →ₗ[R] P)
    (hgen : ∀ (u : Fin m → N) (v : Fin 1 → Q),
      t.val.app (op ⊤) (tilde.toOpen (R := R)
        (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⊤
          (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v)) =
      tilde.toOpen (R := R) P ⊤ (g (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v))) :
    t = (tilde.functor R).map (ModuleCat.ofHom g) := by
  let F := tilde.functor R
  letI : F.Full := (tilde.fullyFaithfulFunctor (R := R)).full
  let h := F.preimage t
  have hgen' (u : Fin m → N) (v : Fin 1 → Q) :
      h.hom (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) =
        g (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v) := by
    apply (tilde.isoTop (R := R) P).toLinearEquiv.injective
    simp only [Iso.toLinearEquiv_apply, tilde.isoTop_hom]
    have hg := hgen u v
    rw [← Functor.map_preimage F t] at hg
    have hm := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
      (R := R) (M := ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) (N := P)
      h ⊤ (ιMulti R m u ⊗ₜ[R] ιMulti R 1 v)
    exact hm.symm.trans hg
  have hlin : h.hom = g := by
    apply TensorProduct.ext'
    intro x y
    let lx : (⋀[R]^m N) →ₗ[R] P := h.hom.comp ((TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q)).flip y)
    let rx : (⋀[R]^m N) →ₗ[R] P := g.comp ((TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q)).flip y)
    have he : lx = rx := by
      apply LinearMap.ext_on (exteriorPower.ιMulti_span R m N)
      rintro _ ⟨u, rfl⟩
      let ly : (⋀[R]^1 Q) →ₗ[R] P := h.hom.comp (TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q) (ιMulti R m u))
      let ry : (⋀[R]^1 Q) →ₗ[R] P := g.comp (TensorProduct.mk R (⋀[R]^m N) (⋀[R]^1 Q) (ιMulti R m u))
      have he' : ly = ry := by
        apply LinearMap.ext_on (exteriorPower.ιMulti_span R 1 Q)
        rintro _ ⟨v, rfl⟩
        exact hgen' u v
      exact LinearMap.congr_fun he' y
    exact LinearMap.congr_fun he x
  rw [← Functor.map_preimage F t]
  exact congrArg F.map (ModuleCat.hom_ext hlin)
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_ses_determinant_compatibility"]
theorem affine_ses_determinant_compatibility {R : CommRingCat.{u}} (N E Q : ModuleCat.{u} R) (m : ℕ)
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    (hN : ∀ p, Module.rankAtStalk (R := R) N p = m)
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q p = 1)
    (a : N ⟶ E) (b : E ⟶ Q)
    (ha : Function.Injective a.hom) (hab : Function.Exact a.hom b.hom) (hb : Function.Surjective b.hom)
    (w : (SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N) ⊗ tilde Q ⟶
      (SheafOfModules.exteriorPower (Spec R).sheaf (m + 1)).obj (tilde E))
    (hw : (𝟙 ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N)) ⊗ₘ tilde.map b) ≫ w =
      (((SheafOfModules.exteriorPower (Spec R).sheaf m).map (tilde.map a)) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso (Spec R).sheaf).inv.app (tilde E))) ≫
        SheafOfModules.exteriorPowerMul (tilde E) m 1) :
    (tilde.functor R).map (ModuleCat.ofHom (sesDetIso hN hQ a.hom b.hom ha hab hb).toLinearMap) =
      (Functor.Monoidal.μIso (tilde.functor R) (N.exteriorPower m) (Q.exteriorPower 1)).inv ≫
      ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).hom ⊗ₘ
        (tilde.functor R).map (ModuleCat.exteriorPower.iso₁ Q).hom) ≫ w ≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E).inv := by
  let F := tilde.functor R
  let eN := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N
  let eE := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E
  let eQ := ModuleCat.exteriorPower.iso₁ Q
  let t := (Functor.Monoidal.μIso F (N.exteriorPower m) (Q.exteriorPower 1)).inv ≫
    (eN.hom ⊗ₘ F.map eQ.hom) ≫ w ≫ eE.inv
  have hgen (u : Fin m → N) (z : Fin 1 → Q) :
      t.val.app (op ⊤) (tilde.toOpen (R := R)
        (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⊤
          (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) =
      tilde.toOpen (R := R) (E.exteriorPower (m+1)) ⊤
        ((sesDetIso hN hQ a.hom b.hom ha hab hb) (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) := by
    classical
    let v : Fin 1 → E := fun j => Classical.choose (hb (z j))
    have hv (j : Fin 1) : b.hom (v j) = z j := Classical.choose_spec (hb (z j))
    have hsec := affine_ses_wedge_sections N E Q m hN hQ a b ha hab hb w hw u z v hv
    change t.app ⊤ (tilde.toOpen (R := R)
      (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⊤
        (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) = _
    dsimp only [t]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hdelta := tilde_tensor_delta_tmul (N.exteriorPower m) (Q.exteriorPower 1)
      (ModuleCat.exteriorPower.mk u) (ModuleCat.exteriorPower.mk z)
    erw [hdelta]
    erw [sheafTensorHom_app_tmulRight ⊤ eN.hom (F.map eQ.hom)
      (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z))
      (tilde.toOpen (N.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk u))]
    have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eQ.hom ⊤ (ModuleCat.exteriorPower.mk z)
    have hmap' : (F.map eQ.hom).app ⊤
        (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)) =
        tilde.toOpen Q ⊤ (z 0) := by
      change (F.map eQ.hom).app ⊤
          (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)) =
          tilde.toOpen Q ⊤ ((ModuleCat.exteriorPower.iso₁ Q).hom (ModuleCat.exteriorPower.mk z)) at hmap
      simpa only [ModuleCat.exteriorPower.iso₁_hom_apply] using hmap
    erw [hmap', hsec]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply eE (op ⊤) _
  have ht := affineExteriorTensor_tilde_hom_ext N Q (E.exteriorPower (m+1)) m t
    (sesDetIso hN hQ a.hom b.hom ha hab hb).toLinearMap hgen
  exact ht.symm
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_ses_determinant_compatibility_of_sections"]
theorem affine_ses_determinant_compatibility_of_sections {R : CommRingCat.{u}} (N E Q : ModuleCat.{u} R) (m : ℕ)
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    (hN : ∀ p, Module.rankAtStalk (R := R) N p = m)
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q p = 1)
    (a : N ⟶ E) (b : E ⟶ Q)
    (ha : Function.Injective a.hom) (hab : Function.Exact a.hom b.hom) (hb : Function.Surjective b.hom)
    (w : (SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N) ⊗ tilde Q ⟶
      (SheafOfModules.exteriorPower (Spec R).sheaf (m + 1)).obj (tilde E))
    (hsections : ∀ (u : Fin m → N) (v : Fin 1 → E),
      Scheme.Modules.Hom.app w ⊤
        (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N))
          (tilde.toOpen Q ⊤ (b.hom (v 0)))
          ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).hom.app ⊤
            (tilde.toOpen (N.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk u)))) =
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m+1) E).hom.app ⊤
        (tilde.toOpen (E.exteriorPower (m+1)) ⊤
          (ModuleCat.exteriorPower.mk (Fin.append (a.hom ∘ u) v)))) :
    (tilde.functor R).map (ModuleCat.ofHom (sesDetIso hN hQ a.hom b.hom ha hab hb).toLinearMap) =
      (Functor.Monoidal.μIso (tilde.functor R) (N.exteriorPower m) (Q.exteriorPower 1)).inv ≫
      ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).hom ⊗ₘ
        (tilde.functor R).map (ModuleCat.exteriorPower.iso₁ Q).hom) ≫ w ≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E).inv := by
  let F := tilde.functor R
  let eN := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N
  let eE := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E
  let eQ := ModuleCat.exteriorPower.iso₁ Q
  let t := (Functor.Monoidal.μIso F (N.exteriorPower m) (Q.exteriorPower 1)).inv ≫
    (eN.hom ⊗ₘ F.map eQ.hom) ≫ w ≫ eE.inv
  have hgen (u : Fin m → N) (z : Fin 1 → Q) :
      t.val.app (op ⊤) (tilde.toOpen (R := R)
        (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⊤
          (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) =
      tilde.toOpen (R := R) (E.exteriorPower (m+1)) ⊤
        ((sesDetIso hN hQ a.hom b.hom ha hab hb) (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) := by
    classical
    let v : Fin 1 → E := fun j => Classical.choose (hb (z j))
    have hv (j : Fin 1) : b.hom (v j) = z j := Classical.choose_spec (hb (z j))
    have hsec := hsections u v
    rw [hv 0] at hsec
    change t.app ⊤ (tilde.toOpen (R := R)
      (ModuleCat.of R ((⋀[R]^m N) ⊗[R] (⋀[R]^1 Q))) ⊤
        (ιMulti R m u ⊗ₜ[R] ιMulti R 1 z)) = _
    dsimp only [t]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hdelta := tilde_tensor_delta_tmul (N.exteriorPower m) (Q.exteriorPower 1)
      (ModuleCat.exteriorPower.mk u) (ModuleCat.exteriorPower.mk z)
    erw [hdelta]
    erw [sheafTensorHom_app_tmulRight ⊤ eN.hom (F.map eQ.hom)
      (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z))
      (tilde.toOpen (N.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk u))]
    have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen eQ.hom ⊤ (ModuleCat.exteriorPower.mk z)
    have hmap' : (F.map eQ.hom).app ⊤
        (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)) =
        tilde.toOpen Q ⊤ (z 0) := by
      change (F.map eQ.hom).app ⊤
          (tilde.toOpen (Q.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)) =
          tilde.toOpen Q ⊤ ((ModuleCat.exteriorPower.iso₁ Q).hom (ModuleCat.exteriorPower.mk z)) at hmap
      simpa only [ModuleCat.exteriorPower.iso₁_hom_apply] using hmap
    erw [hmap', hsec]
    rw [sesDetIso_lift_formula hN hQ a.hom b.hom ha hab hb u z v hv]
    exact Stacks.SheafOfModules.iso_inv_hom_app_apply eE (op ⊤) _
  have ht := affineExteriorTensor_tilde_hom_ext N Q (E.exteriorPower (m+1)) m t
    (sesDetIso hN hQ a.hom b.hom ha hab hb).toLinearMap hgen
  exact ht.symm
end HodgeAtoms
