module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.sheafificationUnit_tensor_map

public noncomputable section

open CategoryTheory Category MonoidalCategory
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u

/-- Two morphisms out of a sheaf tensor product `Sh P ⊗ Sh Q` are equal as soon as they agree on
all pure tensors of sheafification-unit sections of `P` and `Q`. -/
theorem sheafificationUnit_tensor_tmul_ext
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    {P Q : PresheafOfModules.{u} (ringCatSheaf R).obj}
    {Z : SheafOfModules.{u} (ringCatSheaf R)}
    {f g : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P ⊗
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj Q ⟶ Z}
    (h : ∀ (U : Cᵒᵖ) (x : P.obj U) (y : Q.obj U),
      f.val.app U
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P)
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj Q)).app U
          ((((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P).app U x) ⊗ₜ[
              R.obj.obj U]
            (((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q).app U y))) =
      g.val.app U
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P)
          ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj Q)).app U
          ((((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app P).app U x) ⊗ₜ[
              R.obj.obj U]
            (((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app Q).app U y)))) :
    f = g := by
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let η := adj.unit
  let Sh := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let U := SheafOfModules.forget (ringCatSheaf R)
  let M : SheafOfModules.{u} (ringCatSheaf R) := Sh.obj P
  let N : SheafOfModules.{u} (ringCatSheaf R) := Sh.obj Q
  have hcomp :
      (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫ U.map f =
        (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫ U.map g := by
    apply PresheafOfModules.hom_ext
    intro U₀
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine TensorProduct.inductionOn z ?_ ?_
    · intro x y
      have htmul :
          ((η.app P ⊗ₘ η.app Q).app U₀) (x ⊗ₜ[R.obj.obj U₀] y) =
            (η.app P).app U₀ x ⊗ₜ[R.obj.obj U₀] (η.app Q).app U₀ y := by
        rfl
      dsimp only [U, M, N, Sh]
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
        SheafOfModules.forget_map]
      rw [htmul]
      exact h U₀ x y
    · intro z₁ z₂ h₁ h₂
      dsimp only [U, M, N, Sh] at h₁ h₂ ⊢
      simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
        SheafOfModules.forget_map] at h₁ h₂ ⊢
      simp only [map_add, h₁, h₂]
  have hstep :
      (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫
        U.map (Functor.LaxMonoidal.μ Sh P Q) = η.app (P ⊗ Q) := by
    have h0 := HodgeAtoms.sheafificationUnit_tensor_map (R := R) P Q (P ⊗ Q)
      (𝟙 (P ⊗ Q))
    have hmapid : Sh.map (𝟙 (P ⊗ Q)) = 𝟙 (Sh.obj (P ⊗ Q)) :=
      CategoryTheory.Functor.map_id Sh (P ⊗ Q)
    rw [hmapid, Category.comp_id, Category.id_comp] at h0
    exact h0
  have hδ (q : M ⊗ N ⟶ Z) :
      η.app (P ⊗ Q) ≫ U.map (Functor.OplaxMonoidal.δ Sh P Q ≫ q) =
        (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫ U.map q := by
    have hinner :
        Functor.LaxMonoidal.μ Sh P Q ≫
            (Functor.OplaxMonoidal.δ Sh P Q ≫ q) = q := by
      rw [← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
    rw [← hstep]
    calc
      ((η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫
            U.map (Functor.LaxMonoidal.μ Sh P Q)) ≫
          U.map (Functor.OplaxMonoidal.δ Sh P Q ≫ q)
          = (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫
              (U.map (Functor.LaxMonoidal.μ Sh P Q) ≫
                U.map (Functor.OplaxMonoidal.δ Sh P Q ≫ q)) := by
              rw [Category.assoc, Category.assoc]
      _ = (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫
              U.map (Functor.LaxMonoidal.μ Sh P Q ≫
                (Functor.OplaxMonoidal.δ Sh P Q ≫ q)) := by
              rw [← Functor.map_comp]
      _ = (η.app P ⊗ₘ η.app Q) ≫ Functor.LaxMonoidal.μ U M N ≫ U.map q := by
              rw [hinner]
  have heq :
      η.app (P ⊗ Q) ≫ U.map (Functor.OplaxMonoidal.δ Sh P Q ≫ f) =
        η.app (P ⊗ Q) ≫ U.map (Functor.OplaxMonoidal.δ Sh P Q ≫ g) := by
    rw [hδ f, hδ g]
    exact hcomp
  have hhom :
      adj.homEquiv (P ⊗ Q) Z (Functor.OplaxMonoidal.δ Sh P Q ≫ f) =
        adj.homEquiv (P ⊗ Q) Z (Functor.OplaxMonoidal.δ Sh P Q ≫ g) := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact heq
  have hcancel :
      Functor.OplaxMonoidal.δ Sh P Q ≫ f =
        Functor.OplaxMonoidal.δ Sh P Q ≫ g :=
    (adj.homEquiv (P ⊗ Q) Z).injective hhom
  have hμδ :
      Functor.LaxMonoidal.μ Sh P Q ≫ Functor.OplaxMonoidal.δ Sh P Q =
        𝟙 (M ⊗ N) :=
    Functor.Monoidal.μ_δ Sh P Q
  calc
    f = 𝟙 (M ⊗ N) ≫ f := (Category.id_comp f).symm
    _ = (Functor.LaxMonoidal.μ Sh P Q ≫ Functor.OplaxMonoidal.δ Sh P Q) ≫ f := by
          rw [hμδ]
    _ = Functor.LaxMonoidal.μ Sh P Q ≫
          (Functor.OplaxMonoidal.δ Sh P Q ≫ f) := Category.assoc _ _ _
    _ = Functor.LaxMonoidal.μ Sh P Q ≫
          (Functor.OplaxMonoidal.δ Sh P Q ≫ g) := by rw [hcancel]
    _ = (Functor.LaxMonoidal.μ Sh P Q ≫ Functor.OplaxMonoidal.δ Sh P Q) ≫ g :=
          (Category.assoc _ _ _).symm
    _ = 𝟙 (M ⊗ N) ≫ g := by rw [hμδ]
    _ = g := Category.id_comp g

end HodgeAtoms
