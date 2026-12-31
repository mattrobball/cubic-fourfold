module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Let `f : Y ⟶ X` be a morphism of schemes, `Q, D` modules on `X`, and `φ` a morphism of
ring sheaves from `𝒪_Y` to the pushforward along a continuous map `a : P ⟶ Y` of a sheaf of
commutative rings `𝒪_P` on a topological space `P`. Write `pb M` for the double pullback
`φ^* f^* M` and `ν` for the composite of the two adjunction units on sections. Then there is an
isomorphism `ψ` from the double pullback of the explicit TauCeti tensor product `Q ⊗ D` to the
monoidal tensor `pb Q ⊗ pb D`, sending `ν (σ_X (s ⊗ t))` to `σ_P (ν s ⊗ ν t)` for all sections
`s, t` over every open `W`. -/
theorem doublePullbackTensorIso_sections {X Y : Scheme.{u}} (f : Y ⟶ X) (Q D : X.Modules)
    {P : TopCat.{u}} (a : P ⟶ Y.toTopCat)
    [(Opens.map a).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology P)]
    {𝒪P : Sheaf (Opens.grothendieckTopology P) CommRingCat.{u}}
    (φ : TauCeti.SheafOfModules.ringCatSheaf Y.sheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat.{u} _ _).obj
        (TauCeti.SheafOfModules.ringCatSheaf 𝒪P))
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    let S_X := X.sheaf
    let R_X := TauCeti.SheafOfModules.ringCatSheaf S_X
    let R_P := TauCeti.SheafOfModules.ringCatSheaf 𝒪P
    letI : MonoidalCategory (SheafOfModules R_X) := inferInstance
    letI : MonoidalCategory (PresheafOfModules R_X.obj) := inferInstance
    letI : (SheafOfModules.forget R_X).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal S_X
    letI : MonoidalCategory (SheafOfModules R_P) := inferInstance
    letI : MonoidalCategory (PresheafOfModules R_P.obj) := inferInstance
    letI : (SheafOfModules.forget R_P).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal 𝒪P
    let σX := fun (Q S' : X.Modules) (W : (Opens X)ᵒᵖ) (x : (Q.val ⊗ S'.val).obj W) =>
      (((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso S_X Q S').inv).val.app W).hom
          (((Functor.LaxMonoidal.μ (SheafOfModules.forget R_X) Q S').app W).hom x)
    let σP := fun (Q S' : SheafOfModules R_P) (W : (Opens P)ᵒᵖ)
        (x : (Q.val ⊗ S'.val).obj W) =>
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_P) Q S').app W).hom x
    let pb := fun M : X.Modules =>
      (SheafOfModules.pullback (F := Opens.map a) φ).obj ((Scheme.Modules.pullback f).obj M)
    let η_f := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
    let η_φ := (SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map a) φ).unit
    let ν := fun (M : X.Modules) (W : X.Opens) (s : Γ(M, W)) =>
      ((η_φ.app ((Scheme.Modules.pullback f).obj M)).val.app (op (f ⁻¹ᵁ W))).hom
        (((η_f.app M).val.app (op W)).hom s)
    ∃ ψ : pb (TauCeti.SheafOfModules.tensorProduct S_X Q D) ≅ pb Q ⊗ pb D,
      ∀ (W : X.Opens) (s : Γ(Q, W)) (t : Γ(D, W)),
        (ψ.hom.val.app (op ((Opens.map a).obj (f ⁻¹ᵁ W)))).hom
            (ν (TauCeti.SheafOfModules.tensorProduct S_X Q D) W (σX Q D (op W) (s ⊗ₜ t))) =
          σP (pb Q) (pb D) (op ((Opens.map a).obj (f ⁻¹ᵁ W))) (ν Q W s ⊗ₜ ν D W t) := by
  intro S_X R_X R_P σX σP pb η_f η_φ ν
  let R_Y := TauCeti.SheafOfModules.ringCatSheaf Y.sheaf
  let Q' : SheafOfModules R_X := Q
  let D' : SheafOfModules R_X := D
  let T : SheafOfModules R_X := TauCeti.SheafOfModules.tensorProduct S_X Q D
  let τ : T ≅ Q' ⊗ D' :=
    TauCeti.SheafOfModules.tensorProductIso S_X Q D ≪≫ (Q'.tensorUnderlyingIso D').symm
  let fQ : SheafOfModules R_Y := (Scheme.Modules.pullback f).obj Q
  let fD : SheafOfModules R_Y := (Scheme.Modules.pullback f).obj D
  let δf := Functor.OplaxMonoidal.δ
    (SheafOfModules.pullback f.toRingCatSheafHom) Q' D'
  let δφ := Functor.OplaxMonoidal.δ (SheafOfModules.pullback (F := Opens.map a) φ) fQ fD
  have h2 : IsIso δf := SheafOfModules.isIso_pullback_δ f.toRingCatSheafHom Q' D'
  have h3 : IsIso δφ := SheafOfModules.isIso_pullback_δ φ fQ fD
  refine ⟨(SheafOfModules.pullback (F := Opens.map a) φ).mapIso
      ((Scheme.Modules.pullback f).mapIso τ ≪≫ @asIso _ _ _ _ δf h2) ≪≫
    @asIso _ _ _ _ δφ h3, ?_⟩
  intro W s t
  let V : Y.Opens := f ⁻¹ᵁ W
  let μX := ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_X) Q' D').app (op W)).hom (s ⊗ₜ t)
  let y0 := ((η_f.app T).val.app (op W)).hom (σX Q D (op W) (s ⊗ₜ t))
  let sY := ((η_f.app Q).val.app (op W)).hom s
  let tY := ((η_f.app D).val.app (op W)).hom t
  -- the explicit tensor comparison τ undoes σX
  have e1 : (τ.hom.val.app (op W)).hom (σX Q D (op W) (s ⊗ₜ t)) = μX :=
    congrArg (fun k => (k.val.app (op W)).hom μX) τ.inv_hom_id
  -- naturality of the unit of f
  have e2 : (((Scheme.Modules.pullback f).map τ.hom).val.app (op V)).hom y0 =
      ((η_f.app (Q' ⊗ D')).val.app (op W)).hom μX := by
    rw [← e1]
    exact (congrArg (fun k => (k.val.app (op W)).hom (σX Q D (op W) (s ⊗ₜ t)))
      (η_f.naturality τ.hom)).symm
  -- the tensor comparison of f on unit images of pure tensors
  have e3 : (δf.val.app (op V)).hom (((η_f.app (Q' ⊗ D')).val.app (op W)).hom μX) =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_Y) fQ fD).app (op V)).hom (sY ⊗ₜ tY) :=
    SheafOfModules.pullback_δ_app_unit_tmul (S := X.sheaf) (R := Y.sheaf)
      f.toRingCatSheafHom Q' D' (op W) s t
  have eB : ((((Scheme.Modules.pullback f).map τ.hom ≫ δf).val.app (op V)).hom y0) =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget R_Y) fQ fD).app (op V)).hom (sY ⊗ₜ tY) :=
    (congrArg (fun z => (δf.val.app (op V)).hom z) e2).trans e3
  -- naturality of the unit of φ
  have e4 := (congrArg (fun k => (k.val.app (op V)).hom y0)
    (η_φ.naturality ((Scheme.Modules.pullback f).map τ.hom ≫ δf))).symm
  -- the tensor comparison of φ on unit images of pure tensors
  have e5 := SheafOfModules.pullback_δ_app_unit_tmul φ fQ fD (op V) sY tY
  exact (congrArg (fun z => (δφ.val.app (op ((Opens.map a).obj V))).hom z) e4).trans
    ((congrArg (fun z => (δφ.val.app (op ((Opens.map a).obj V))).hom
      (((η_φ.app (fQ ⊗ fD)).val.app (op V)).hom z)) eB).trans e5)

end HodgeAtoms
