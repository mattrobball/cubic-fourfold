module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

private theorem affineHom_aux {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (N : ModuleCat.{u} R) :
    ∃ e : (moduleSpecΓFunctor.obj M ⟶ N) ≃ (M ⟶ tilde N),
      ∀ ω s, (e ω).app ⊤ s = tilde.toOpen N ⊤ (ω s) := by
  let A := tilde.adjunction (R := R)
  let : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  let c : (tilde.functor R).obj (moduleSpecΓFunctor.obj M) ≅ M := asIso M.fromTildeΓ
  refine ⟨((Iso.homCongr (Iso.refl _) (tilde.isoTop N)).trans
    (A.homEquiv _ _).symm).trans (Iso.homCongr c (Iso.refl _)), fun ω s => ?_⟩
  let b := (A.homEquiv (moduleSpecΓFunctor.obj M) (tilde N)).symm (ω ≫ (tilde.isoTop N).hom)
  have hb : A.unit.app (moduleSpecΓFunctor.obj M) ≫ moduleSpecΓFunctor.map b =
      ω ≫ (tilde.isoTop N).hom := (A.homEquiv _ _).apply_symm_apply _
  have hc : A.unit.app (moduleSpecΓFunctor.obj M) ≫ moduleSpecΓFunctor.map c.hom =
      𝟙 _ := A.right_triangle_components M
  have h : moduleSpecΓFunctor.map c.inv = A.unit.app (moduleSpecΓFunctor.obj M) := by
    rw [← cancel_mono (moduleSpecΓFunctor.map c.hom), hc, ← Functor.map_comp, c.inv_hom_id,
      CategoryTheory.Functor.map_id]
    rfl
  have H : moduleSpecΓFunctor.map (c.inv ≫ b ≫ 𝟙 _) = ω ≫ (tilde.isoTop N).hom := by
    rw [Category.comp_id, Functor.map_comp, h, hb]
  change (c.inv ≫ (A.homEquiv _ _).symm (𝟙 _ ≫ ω ≫ (tilde.isoTop N).hom) ≫ 𝟙 _).app ⊤ s = _
  rw [Category.id_comp]
  exact congrArg (fun g => g s) H

/-- On an affine test the maps out of the carrier correspond to sheaf maps
out of the test pullback, evaluated by the identity slice comparison. -/
theorem stackFiniteLocallyFree_affineHom {X : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule X) {R : CommRingCat.{u}}
    (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R) :
    let z : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
    let S := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op z))
    ∃ E : (S ⟶ N) ≃ ((L.pullback z).obj ⟶ tilde N), ∀ ω s,
      (E ω).app ⊤ s = tilde.toOpen N ⊤ (ω
        ((L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
          (((Scheme.Modules.pullbackId z.base).inv.app (L.pullback z).obj).val.app (op ⊤) s))) := by
  intro z S
  let M : (Spec R).Modules := (L.pullback z).obj
  have : M.IsLocallyFree := (L.pullback z).property.1
  let a := (Scheme.Modules.pullbackId z.base).app (L.pullback z).obj
  let b := (L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
  let d := (L.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))
  let B : ((Scheme.Modules.pullback (𝟙 z.base)).obj (L.pullback z).obj).val.obj (op ⊤) ≅
      L.carrier.val.obj (op z) :=
    { hom := b
      inv := d
      hom_inv_id := congrArg (fun η => η.app (op (Over.mk (𝟙 z)))) (L.pullbackIso z).inv_hom_id
      inv_hom_id := congrArg (fun η => η.app (op (Over.mk (𝟙 z)))) (L.pullbackIso z).hom_inv_id }
  let D : (L.pullback z).obj.val.obj (op ⊤) ≅ ((Scheme.Modules.pullback (𝟙 z.base)).obj (L.pullback z).obj).val.obj (op ⊤) :=
    { hom := a.inv.val.app (op ⊤)
      inv := a.hom.val.app (op ⊤)
      hom_inv_id := congrArg (fun f => f.val.app (op ⊤)) a.inv_hom_id
      inv_hom_id := congrArg (fun f => f.val.app (op ⊤)) a.hom_inv_id }
  let J := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).mapIso (D ≪≫ B)
  let I : moduleSpecΓFunctor.obj M ≅ S := J
  obtain ⟨F, hF⟩ := affineHom_aux M N
  refine ⟨(Iso.homCongr I.symm (Iso.refl _)).trans F, fun ω s => ?_⟩
  change (F (I.hom ≫ ω ≫ 𝟙 _)).app ⊤ s = _
  rw [Category.comp_id]
  exact hF (I.hom ≫ ω) s

end HodgeAtoms.Stack
