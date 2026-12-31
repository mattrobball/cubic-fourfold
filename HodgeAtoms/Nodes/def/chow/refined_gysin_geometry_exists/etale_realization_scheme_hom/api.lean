module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_realization_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- A square of étale realizations compatible on all test charts yields
the corresponding square of scheme modules. -/
theorem etaleRealizationToSchemeIso_transition {F : StackInGroupoids.{u}}
    (A B : SchemeChartEtaleObjectData F.toSchPseudofunctor) (f : A.object ⟶ B.object)
    (M N : B.U.Modules) (M' N' : A.U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (hM' : M'.IsQuasicoherent) (hN' : N'.IsQuasicoherent)
    (φ : etaleModuleRealization B.object.V B.U B.chart.hom M hM ≅
      etaleModuleRealization B.object.V B.U B.chart.hom N hN)
    (φ' : etaleModuleRealization A.object.V A.U A.chart.hom M' hM' ≅
      etaleModuleRealization A.object.V A.U A.chart.hom N' hN')
    (τ : (Scheme.Modules.pullback (dmEtaleChartMap (W := B) (W' := A) f)).obj M ⟶ M')
    (σ : (Scheme.Modules.pullback (dmEtaleChartMap (W := B) (W' := A) f)).obj N ⟶ N')
    (hs : ∀ (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A.object.V).toSchPseudofunctor)
        (fun W : SchemeChartEtaleObjectData (ofAlgSpace A.object.V).toSchPseudofunctor => W.object)),
      let S := etaleChartPush A B f T
      let g := dmEtaleChartMap (W := B) (W' := A) f
      let a := schemeChartToBase T (ofPresheafHom A.chart.hom.hom)
      let b := schemeChartToBase S (ofPresheafHom B.chart.hom.hom)
      let h : b = a ≫ g := schemeChartToBase_etaleChartPush A B f T
      ∀ x : Γ((Scheme.Modules.pullback b).obj M, ⊤),
        ((Scheme.Modules.pullback a).map σ).app ⊤
          (((Scheme.Modules.pullbackComp a g).inv.app N).app ⊤
            (((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤
              (φ.hom.val.app (op S) (ULift.up x)).down)) =
        (φ'.hom.val.app (op T) (ULift.up (((Scheme.Modules.pullback a).map τ).app ⊤
          (((Scheme.Modules.pullbackComp a g).inv.app M).app ⊤
            (((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤ x))))).down) :
    (Scheme.Modules.pullback (dmEtaleChartMap (W := B) (W' := A) f)).map
        (etaleRealizationToSchemeIso B.object.V B.U B.chart M N hM hN φ).hom ≫ σ =
      τ ≫ (etaleRealizationToSchemeIso A.object.V A.U A.chart M' N' hM' hN' φ').hom := by
  let g := dmEtaleChartMap (W := B) (W' := A) f
  let u := etaleRealizationToSchemeHom B.object.V B.U B.chart M N hM hN φ.hom
  let v := etaleRealizationToSchemeHom A.object.V A.U A.chart M' N' hM' hN' φ'.hom
  change (Scheme.Modules.pullback g).map u ≫ σ = τ ≫ v
  apply Scheme.Modules.pullback_hom_ext
  intro V s
  let O := g ⁻¹ᵁ V
  let T := openChartObj A.object.V A.U A.chart O
  let S := etaleChartPush A B f T
  let a : O.toScheme ⟶ A.U := schemeChartToBase T (ofPresheafHom A.chart.hom.hom)
  let b : O.toScheme ⟶ B.U := schemeChartToBase S (ofPresheafHom B.chart.hom.hom)
  have ha : a = O.ι := schemeChartToBase_openChartObj A.object.V A.U A.chart O
  have h : b = a ≫ g := schemeChartToBase_etaleChartPush A B f T
  have hO : (⊤ : O.toScheme.Opens) ≤ a ⁻¹ᵁ O := by rw [ha]; exact fun x _ => x.2
  have hV : (⊤ : O.toScheme.Opens) ≤ b ⁻¹ᵁ V := by rw [h]; exact hO
  have inj : Function.Injective (a.pullbackSectionsLE N' O ⊤ hO) := by
    revert hO
    rw [ha]
    intro _
    exact (Scheme.Modules.bijective_pullbackSectionsLE_ι N' O ⊤ rfl).1
  have transport (P : B.U.Modules) (t : Γ(P, V)) :
      ((Scheme.Modules.pullbackComp a g).inv.app P).app ⊤
        (((Scheme.Modules.pullbackCongr h).hom.app P).app ⊤ (b.pullbackSectionsLE P V ⊤ hV t)) =
      a.pullbackSectionsLE ((Scheme.Modules.pullback g).obj P) O ⊤ hO (g.pullbackSections P V t) := by
    rw [Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_comp g P V a O
      (le_refl O) hO, Scheme.Hom.pullbackSectionsLE_self]
  have hs₀ := hs T (b.pullbackSectionsLE M V ⊤ hV s)
  dsimp only at hs₀
  have hu := etaleRealizationToSchemeHom_app_spec B.object.V B.U B.chart M N hM hN φ.hom S V hV s
  have hv := etaleRealizationToSchemeHom_app_spec A.object.V A.U A.chart M' N' hM' hN' φ'.hom T O hO
    (τ.app O (g.pullbackSections M V s))
  rw [← hu, transport, transport, Scheme.Hom.pullbackSectionsLE_naturality,
    Scheme.Hom.pullbackSectionsLE_naturality, ← hv] at hs₀
  apply inj
  change a.pullbackSectionsLE N' O ⊤ hO
    (σ.app O (((Scheme.Modules.pullback g).map u).app O (g.pullbackSections M V s))) = _
  rw [Scheme.Hom.pullbackSections_naturality]
  exact hs₀

end HodgeAtoms.Stack
