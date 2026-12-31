module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_transport
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDerivationActionGlobalBaseNaturality

public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentials universalRelativeDerivation
  relativeDifferentialsMap isIso_relativeDifferentialsMap_of_etale
  isIso_relativeDifferentialsMap_of_isPullback)
namespace HodgeAtoms.Stack

theorem newMarkingLine_change_chart {T D X S Y B : Scheme.{0}}
    (π : T ⟶ X) (ρ : D ⟶ S) (φ : T ⟶ D) (j : Y ⟶ T)
    (q : Y ⟶ B) (i : B ⟶ X) (a : B ⟶ S)
    (hj : j ≫ π = q ≫ i) (hφ : (j ≫ φ) ≫ ρ = q ≫ a)
    (h₁ : IsIso (relativeDifferentialsMap j π q i hj))
    (h₂ : IsIso (relativeDifferentialsMap (j ≫ φ) ρ q a hφ))
    (N : T.Modules) (e : relativeDifferentials π ≅ N) :
    ∃ d : (pullback (j ≫ φ)).obj (relativeDifferentials ρ) ≅ (pullback j).obj N,
      ∀ (U : D.Opens) (x : Γ(D, U)) (L : T.Opens) (hL : L ≤ φ ⁻¹ᵁ U)
        (V : Y.Opens) (hV : V ≤ j ⁻¹ᵁ L) (hU : V ≤ (j ≫ φ) ⁻¹ᵁ U),
        d.hom.app V ((j ≫ φ).pullbackSectionsLE _ U V hU ((universalRelativeDerivation ρ).d x)) =
          j.pullbackSectionsLE N L V hV (e.hom.app L
            ((universalRelativeDerivation π).d (φ.appLE U L hL x))) := by
  let d₁ := asIso (relativeDifferentialsMap j π q i hj)
  let d₂ := asIso (relativeDifferentialsMap (j ≫ φ) ρ q a hφ)
  refine ⟨d₂ ≪≫ d₁.symm ≪≫ (pullback j).mapIso e, ?_⟩
  intro U x L hL V hV hU
  let s := (universalRelativeDerivation π).d (φ.appLE U L hL x)
  let m := j.pullbackSectionsLE (relativeDifferentials π) L V hV s
  have h : d₂.hom.app V ((j ≫ φ).pullbackSectionsLE _ U V hU
      ((universalRelativeDerivation ρ).d x)) = d₁.hom.app V m := by
    refine (newMarkingLine_relative_map (j ≫ φ) ρ q a hφ U V hU x).trans ?_
    refine Eq.trans ?_ (newMarkingLine_relative_map j π q i hj L V hV (φ.appLE U L hL x)).symm
    exact congrArg (fun y : Γ(Y, V) => (universalRelativeDerivation q).d y)
      (Stacks.Thickenings.comp_appLE_apply j φ U L V hL hV hU x)
  have hc : d₁.inv.app V (d₁.hom.app V m) = m :=
    congrArg (fun z : (pullback j).obj (relativeDifferentials π) ⟶
      (pullback j).obj (relativeDifferentials π) => z.app V m) d₁.hom_inv_id
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Hom.comp_app,
    ConcreteCategory.comp_apply, h, hc]
  exact j.pullbackSectionsLE_naturality _ L V hV e.hom s

theorem newMarkingLine_section_iso {T D X S Y B : Scheme.{0}}
    (ρ : D ⟶ S) (φ : T ⟶ D) (j : Y ⟶ T) (i : B ⟶ X)
    (σ : X ⟶ T) (τ : B ⟶ Y) (ν : X ⟶ D)
    (hτ : τ ≫ j = i ≫ σ) (hσ : σ ≫ φ = ν)
    (N : T.Modules) (M : X.Modules) (e : (pullback σ).obj N ≅ M)
    (d : (pullback (j ≫ φ)).obj (relativeDifferentials ρ) ≅ (pullback j).obj N) :
    ∃ c : (pullback (i ≫ ν)).obj (relativeDifferentials ρ) ≅ (pullback i).obj M,
      ∀ (U : D.Opens) (x : Γ(D, U)) (L : T.Opens) (hL : L ≤ φ ⁻¹ᵁ U)
        (A : X.Opens) (hAL : A ≤ σ ⁻¹ᵁ L) (hAU : A ≤ ν ⁻¹ᵁ U)
        (s : Γ(N, L))
        (hd : ∀ (V : Y.Opens) (hV : V ≤ j ⁻¹ᵁ L) (hU : V ≤ (j ≫ φ) ⁻¹ᵁ U),
          d.hom.app V ((j ≫ φ).pullbackSectionsLE _ U V hU ((universalRelativeDerivation ρ).d x)) =
            j.pullbackSectionsLE N L V hV s),
        c.hom.app _ ((i ≫ ν).pullbackSectionsLE _ U (i ⁻¹ᵁ A) (Set.preimage_mono hAU)
          ((universalRelativeDerivation ρ).d x)) =
          i.pullbackSections M A (e.hom.app A (σ.pullbackSectionsLE N L A hAL s)) := by
  have hc : i ≫ ν = τ ≫ j ≫ φ := by rw [← Category.assoc, hτ, Category.assoc, hσ]
  let P := relativeDifferentials ρ
  let sq : CommSq τ i j σ := ⟨hτ⟩
  refine ⟨(pullbackCongr hc).app P ≪≫ ((pullbackComp τ (j ≫ φ)).app P).symm ≪≫
    (pullback τ).mapIso d ≪≫ (pullbackCompIsoOfCommSq sq).app N ≪≫ (pullback i).mapIso e, ?_⟩
  intro U x L hL A hAL hAU s hd
  let V := j ⁻¹ᵁ L
  let W := i ⁻¹ᵁ A
  have hWV : W ≤ τ ⁻¹ᵁ V := by
    change W ≤ (τ ≫ j) ⁻¹ᵁ L
    rw [hτ]
    exact Set.preimage_mono hAL
  have hVU : V ≤ (j ≫ φ) ⁻¹ᵁ U := Set.preimage_mono hL
  let dx := (universalRelativeDerivation ρ).d x
  have hW : W ≤ (i ≫ ν) ⁻¹ᵁ U := Set.preimage_mono hAU
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_congr _ P U W hW hc dx,
    Scheme.Hom.pullbackSectionsLE_comp _ P U τ V hVU hWV dx,
    Scheme.Hom.pullbackSectionsLE_naturality, hd V le_rfl hVU,
    pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq N L V le_rfl A hAL W hWV le_rfl s,
    Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_naturality]

end HodgeAtoms.Stack
