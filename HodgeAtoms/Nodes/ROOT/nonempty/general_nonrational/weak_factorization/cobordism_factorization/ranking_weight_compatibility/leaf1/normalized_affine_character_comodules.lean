module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Oka.AlgebraicGeometry.Modules.QuasicoherentCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_coassoc

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))

theorem affinePullbackTensorComparison {A : Type} [CommRing A] [Algebra R A]
    {B D : Scheme} [B.Over S] [D.Over S] [D.Over (Spec (CommRingCat.of A))]
    (g : D ⟶ B) (P : B.Modules) [P.IsQuasicoherent] (V : B.Opens)
    (H₀ : IsPullback g (D ↘ Spec (CommRingCat.of A)) (B ↘ S)
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (h₀ : (D ↘ Spec (CommRingCat.of A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      (D ↘ S)) (hV : IsAffineOpen V) :
    letI : Module R Γ(P, V) := Scheme.Modules.sectionsBaseModule R P V
    letI : Module R Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ V) :=
      Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback g).obj P) (g ⁻¹ᵁ V)
    ∃ e : (Γ(P, V) ⊗[R] A) ≃ₗ[R] Γ((Scheme.Modules.pullback g).obj P, g ⁻¹ᵁ V),
      ∀ (s : Γ(P, V)) (z : A),
        e (s ⊗ₜ[R] z) =
          (D.baseRingToStructurePresheaf A).app (op (g ⁻¹ᵁ V)) z • g.pullbackSections P V s := by
  let W := g ⁻¹ᵁ V
  let F₀ : D.Modules := (Scheme.Modules.pullback g).obj P
  let : Module R Γ(P, V) := Scheme.Modules.sectionsBaseModule R P V
  let : Module R Γ(F₀, W) := Scheme.Modules.sectionsBaseModule R F₀ W
  let : Module A Γ(F₀, W) := Scheme.Modules.sectionsBaseModule A F₀ W
  let : Algebra R Γ(B, V) := ((B.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  let : Algebra A Γ(D, W) := ((D.baseRingToStructurePresheaf A).app (op W)).hom.toAlgebra
  have : IsScalarTower R Γ(B, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A Γ(D, W) Γ(F₀, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A Γ(F₀, W) := .of_algebraMap_smul fun r s ↦ by
    change (D.baseRingToStructurePresheaf A).app (op W) (algebraMap R A r) • s =
      (D.baseRingToStructurePresheaf R).app (op W) r • s
    rw [Scheme.baseRingToStructurePresheaf_app_algebraMap D h₀]
  have hb := g.isBaseChange_pullbackSections (R := R) («S» := A) P V H₀ hV
  refine ⟨(TensorProduct.comm R Γ(P, V) A).trans (hb.equiv.restrictScalars R), ?_⟩
  intro s z
  change hb.equiv (z ⊗ₜ[R] s) = _
  refine (hb.equiv_tmul z s).trans ?_
  have hs := g.pullbackSectionsBaseLinear_apply (R := R) («S» := A) P V H₀.toCommSq s
  exact congrArg (fun x : Γ(F₀, W) ↦ z • x) hs


/-- Pulling a transport along an equality of scheme morphisms back once more is the
transport along the composed equality. -/
theorem normalizedCounit
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) : 
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of H) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    letI : Y.Over (Spec (CommRingCat.of H)) := ⟨π ≫ eqToHom hG⟩
    ∀ (κ : (U : A) → (M U ⊗[R] H) ≃ₗ[R] N U)
      (hκ : ∀ (U : A) (s : M U) (z : H),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
              (q.pullbackSections E U.1 s))
      (hscalar : ∀ (W : Y.Opens) (z : H),
        (Y.baseRingToStructurePresheaf H).app (op W) z =
          Y.presheaf.map W.leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)))
      (ρ₀ : (U : A) → M U →ₗ[R] M U ⊗[R] H)
      (hρdef : ∀ (U : A) (s : M U), κ U (ρ₀ U s) =
        L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
            (q.pullbackSections E U.1 s)))
      (U : A),
    Coalgebra.counit.lTensor (M U) ∘ₗ ρ₀ U =
      (TensorProduct.mk R (M U) R).flip 1 := by
  intro Y q π hG A M N κ hκ hscalar ρ₀ hρdef U
  let : X.Over S := ⟨p⟩
  let : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    Scheme.Modules.sectionsBaseModule R E U
  letI : ∀ U : X.Opens,
      Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
  haveI : SheafOfModules.IsCoherent E := L.isCoherent
  haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let qC : Y ⟶ Spec (CommRingCat.of H) := π ≫ eqToHom hG
  letI : Y.Over (Spec (CommRingCat.of H)) := ⟨qC⟩
  let F : Y.Modules := (Scheme.Modules.pullback q).obj E
  let Λ : F ⟶ F := (Scheme.Modules.pullbackCongr haq).inv.app E ≫ L.pullbackIso.hom
  have hρ : ∀ (U : A) (s : M U),
      κ U (ρ₀ U s) = Λ.app (q ⁻¹ᵁ U.1) (q.pullbackSections E U.1 s) := hρdef
  let u : X ⟶ Y := (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p)))
  have huq : u ≫ q = 𝟙 X := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫ snd G (Over.mk p)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have huπ : u ≫ π = p ≫ η[G].left := by
    change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫ fst G (Over.mk p)).left) = _
    rw [Category.assoc, whiskerRight_fst, leftUnitor_inv_fst_assoc]
    rfl
  let ε := Bialgebra.counitAlgHom R H
  have hη : η[G].left ≫ eqToHom hG = Spec.map (CommRingCat.ofHom ε) := by
    apply (comp_eqToHom_iff hG _ _).2
    apply (conj_eqToHom_iff_heq η[G].left (Spec.map (CommRingCat.ofHom ε)) rfl hG).2
    change η[(TauCeti.DiagonalizableGroup.groupScheme R
      (TauCeti.SplitTorus.characterGroup (Fin 1))).X].left ≍ _
    rw [TauCeti.DiagonalizableGroup.groupScheme_def]
    let D := (TauCeti.DiagonalizableGroup.coordinateRing R
      (TauCeti.SplitTorus.characterGroup (Fin 1))).obj
    apply (conj_eqToHom_iff_heq _ _ rfl (TauCeti.hopfSpec_obj_X_left R D)).1
    simpa only [eqToHom_refl, Category.id_comp] using TauCeti.hopfSpec_obj_one_left R D
  have huC : u ≫ qC = p ≫ Spec.map (CommRingCat.ofHom ε) := by
    change u ≫ π ≫ eqToHom hG = _
    rw [← Category.assoc, huπ, Category.assoc, hη]
  let W := q ⁻¹ᵁ U.1
  let : Module Γ(X, U.1) (M U) := (M U).isModule
  let : Module Γ(Y, W) (N U) := (N U).isModule
  have he : U.1 ≤ u ⁻¹ᵁ W := by
    change U.1 ≤ (u ≫ q) ⁻¹ᵁ U.1
    rw [huq, Scheme.Hom.id_preimage]
  let Ξ : (Scheme.Modules.pullback u).obj F ≅ E :=
    (Scheme.Modules.pullbackComp u q).app E ≪≫
      (Scheme.Modules.pullbackCongr huq).app E ≪≫ (Scheme.Modules.pullbackId X).app E
  let ev : N U →+ M U :=
    (Ξ.hom.app U.1).hom.comp (u.pullbackSectionsLE F W U.1 he).toAddMonoidHom
  have hid (s : M U) :
      ((Scheme.Modules.pullbackId X).hom.app E).app U.1
        (Scheme.Hom.pullbackSectionsLE (𝟙 X) E U.1 U.1 le_rfl s) = s := by
    refine (congrArg (((Scheme.Modules.pullbackId X).hom.app E).app U.1)
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) E U.1 s)).trans ?_
    refine (congrArg (((Scheme.Modules.pullbackId X).hom.app E).app U.1)
      (Scheme.Hom.pullbackSections_apply (𝟙 X) E U.1 s)).trans ?_
    have h := unit_conjugateEquiv .id (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
      (Scheme.Modules.pullbackId X).hom E
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
    simp only [Adjunction.id_unit, NatTrans.id_app, Category.id_comp] at h
    have hn := (Scheme.Modules.pushforwardId X).hom.naturality
      ((Scheme.Modules.pullbackId X).hom.app E)
    simp only [Functor.id_map] at hn
    have hh : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E ≫
        (Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj E) ≫
        (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E := by
      rw [← hn, ← Category.assoc, ← h]
      exact Iso.inv_hom_id_app _ _
    have hs := congrArg (fun f : E ⟶ E ↦ f.app U.1 s) hh
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      Scheme.Modules.pushforwardId_hom_app_app] at hs
    exact hs
  have hev_pull (s : M U) : ev (q.pullbackSections E U.1 s) = s := by
    change Ξ.hom.app U.1 (u.pullbackSectionsLE F W U.1 he (q.pullbackSections E U.1 s)) = _
    simp only [Ξ, Iso.trans_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hc := q.pullbackSectionsLE_comp_hom E U.1 u W le_rfl he s
    have hself := q.pullbackSectionsLE_self E U.1 s
    have hc' := (congrArg (fun x ↦ ((Scheme.Modules.pullbackComp u q).hom.app E).app U.1
      (u.pullbackSectionsLE F W U.1 he x)) hself.symm).trans hc
    refine (congrArg (fun x ↦ ((Scheme.Modules.pullbackId X).hom.app E).app U.1
      (((Scheme.Modules.pullbackCongr huq).hom.app E).app U.1 x)) hc').trans ?_
    exact (congrArg (((Scheme.Modules.pullbackId X).hom.app E).app U.1)
      ((u ≫ q).pullbackSectionsLE_congr E U.1 U.1 _ huq s)).trans (hid s)
  have hunit (a : Y ⟶ X) (ha : a = q)
      (l : (Scheme.Modules.pullback a).obj E ≅ F) (hua : u ≫ a = 𝟙 X)
      (h : (Scheme.Modules.pullbackId X).inv.app E ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp u a).inv.app E ≫
        (Scheme.Modules.pullback u).map l.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app E ≫
        (Scheme.Modules.pullbackCongr huq).hom.app E ≫
        (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E) :
      Ξ.inv ≫ (Scheme.Modules.pullback u).map
        ((Scheme.Modules.pullbackCongr ha).inv.app E ≫ l.hom) ≫ Ξ.hom = 𝟙 E := by
    subst a
    have invCongr {f g : X ⟶ X} (hfg : f = g) :
        (Scheme.Modules.pullbackCongr hfg).inv =
          (Scheme.Modules.pullbackCongr hfg.symm).hom := by
      cases hfg
      rfl
    have hh : (Scheme.Modules.pullbackCongr (rfl : q = q)).inv.app E ≫ l.hom = l.hom :=
      Category.id_comp _
    rw [hh]
    simpa only [Ξ, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv, invCongr,
      Category.assoc] using h
  have hev_lin (s : M U) : ev (Λ.app W (q.pullbackSections E U.1 s)) = s := by
    have hua := (congrArg (u ≫ ·) haq).trans huq
    have huEq := hunit _ haq L.pullbackIso hua L.unit
    have huVal := congrArg (fun f : E ⟶ E ↦ f.app U.1 s) huEq
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at huVal
    have hin : Ξ.inv.app U.1 s =
        u.pullbackSectionsLE F W U.1 he (q.pullbackSections E U.1 s) := by
      apply (ConcreteCategory.bijective_of_isIso (Ξ.hom.app U.1)).injective
      have h := congrArg (fun f : E ⟶ E ↦ f.app U.1 s) Ξ.inv_hom_id
      simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
      exact h.trans (hev_pull s).symm
    change Ξ.hom.app U.1
      (u.pullbackSectionsLE F W U.1 he (Λ.app W (q.pullbackSections E U.1 s))) = s
    refine (congrArg (Ξ.hom.app U.1)
      (u.pullbackSectionsLE_naturality F W U.1 he Λ (q.pullbackSections E U.1 s)).symm).trans ?_
    rw [← hin]
    exact huVal
  have hev_tmul (s : M U) (z : H) : ev (κ U (s ⊗ₜ[R] z)) = ε z • s := by
    have hspec {R A : CommRingCat} (f : R ⟶ A) (x : R) :
        (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) =
          (Scheme.ΓSpecIso A).inv (f x) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f).symm x
    have hcoef : u.appLE W U.1 he ((Y.baseRingToStructurePresheaf H).app (op W) z) =
        (X.baseRingToStructurePresheaf R).app (op U.1) (ε z) := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      change u.appLE W U.1 he (qC.appLE ⊤ W le_top ((Scheme.ΓSpecIso _).inv z)) =
        p.appLE ⊤ U.1 le_top ((Scheme.ΓSpecIso _).inv (ε z))
      refine (ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE u qC ⊤ W U.1 le_top he) _).trans ?_
      have h := congrArg (fun f : X ⟶ Spec (CommRingCat.of H) ↦ f.appLE ⊤ U.1 le_top) huC
      refine (ConcreteCategory.congr_hom h _).trans ?_
      let φ : CommRingCat.of H ⟶ CommRingCat.of R := CommRingCat.ofHom ε.toRingHom
      let fε : S ⟶ Spec (CommRingCat.of H) := Spec.map φ
      let v : Γ(Spec (CommRingCat.of H), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of H)).inv z
      have h₁ : (p ≫ fε).appLE ⊤ U.1 le_top v =
          p.appLE ⊤ U.1 le_top (fε.appTop v) :=
        ConcreteCategory.congr_hom (Scheme.Hom.comp_appLE p fε ⊤ U.1 le_top) v
      have h₂ : fε.appTop v = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (ε z) :=
        hspec φ z
      exact h₁.trans (congrArg (p.appLE ⊤ U.1 le_top) h₂)
    rw [hκ, ← hscalar]
    calc
      _ = (X.baseRingToStructurePresheaf R).app (op U.1) (ε z) •
            ev (q.pullbackSections E U.1 s) := by
        change Ξ.hom.app U.1 (u.pullbackSectionsLE F W U.1 he
          ((Y.baseRingToStructurePresheaf H).app (op W) z • q.pullbackSections E U.1 s)) = _
        rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, hcoef]
        rfl
      _ = ε z • s := by rw [hev_pull]; rfl
  have hev (t : M U ⊗[R] H) :
      ev (κ U t) =
        TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul s z =>
      calc ev (κ U (s ⊗ₜ[R] z)) = ε z • s := hev_tmul s z
        _ = TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) (s ⊗ₜ[R] z)) := by
          rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
          rfl
    | add x y ha hb =>
      calc ev (κ U (x + y)) = ev (κ U x) + ev (κ U y) :=
          (congrArg ev (map_add (κ U) x y)).trans (map_add ev _ _)
        _ = TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) x) +
            TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) y) := by
            rw [ha, hb]
        _ = TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) (x + y)) := by
            simp only [← map_add]
  apply LinearMap.ext
  intro s
  apply (TensorProduct.rid R (M U)).injective
  change TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) (ρ₀ U s)) =
    TensorProduct.rid R (M U) (s ⊗ₜ[R] (1 : R))
  calc TensorProduct.rid R (M U) ((Coalgebra.counit.lTensor (M U)) (ρ₀ U s))
      = ev (κ U (ρ₀ U s)) := (hev (ρ₀ U s)).symm
    _ = ev (Λ.app W (q.pullbackSections E U.1 s)) := congrArg ev (hρ U s)
    _ = s := hev_lin s
    _ = TensorProduct.rid R (M U) (s ⊗ₜ[R] (1 : R)) := by
        rw [TensorProduct.rid_tmul, one_smul]

/-- For a trivial torus action, a coherent linearization induces right coactions
of the coordinate Hopf algebra `H` on affine sections of `E`. The comparisons with
pullback sections identify the coactions with the linearization, and restriction
between affine opens preserves them. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_character_comodules"]
theorem normalized_affine_character_comodules
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) :
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of H) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    ∃ ρ : (U : A) → TauCeti.Comodule R H (M U),
      ∃ κ : (U : A) → (M U ⊗[R] H) ≃ₗ[R] N U,
        (∀ (U : A) (s : M U) (z : H),
          κ U (s ⊗ₜ[R] z) =
            (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
              (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
                (q.pullbackSections E U.1 s)) ∧
        (∀ (U : A) (s : M U),
          κ U ((ρ U).coact s) =
            L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
              (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
                (q.pullbackSections E U.1 s))) ∧
        (∀ (U V : A) (hVU : V.1 ≤ U.1),
          letI : TauCeti.Comodule R H (M U) := ρ U
          letI : TauCeti.Comodule R H (M V) := ρ V
          ∃ r : TauCeti.Comodule.Hom R H (M U) (M V),
            ∀ s : M U, r.toLinearMap s = (E.val.map (homOfLE hVU).op).hom s) := by
  classical
  intro Y q π hG A M N
  let : X.Over S := ⟨p⟩
  let : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    Scheme.Modules.sectionsBaseModule R E U
  letI : ∀ U : X.Opens,
      Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U)
  haveI : SheafOfModules.IsCoherent E := L.isCoherent
  haveI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let qC : Y ⟶ Spec (CommRingCat.of H) := π ≫ eqToHom hG
  let : Y.Over (Spec (CommRingCat.of H)) := ⟨qC⟩
  have hGhom : (G).hom = eqToHom hG ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) := by
    apply (conj_eqToHom_iff_heq (G).hom
      (Spec.map (CommRingCat.ofHom (algebraMap R H))) hG rfl).2
    let D := (TauCeti.DiagonalizableGroup.coordinateRing R
      (TauCeti.SplitTorus.characterGroup (Fin 1))).obj
    change (TauCeti.DiagonalizableGroup.groupScheme R
      (TauCeti.SplitTorus.characterGroup (Fin 1))).X.hom ≍ _
    rw [TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (conj_eqToHom_iff_heq _ _ (TauCeti.hopfSpec_obj_X_left R D) rfl).1
      (TauCeti.hopfSpec_obj_X_hom R D)
  have hPB : IsPullback q qC p (Spec.map (CommRingCat.ofHom (algebraMap R H))) := by
    exact (IsPullback.of_hasPullback (G).hom p).flip.of_iso
      (Iso.refl Y) (Iso.refl X) (eqToIso hG) (Iso.refl S)
      (by simp; rfl) (by simp [qC]; rfl) (by simp) (by simpa using hGhom)
  have hstruct : qC ≫ Spec.map (CommRingCat.ofHom (algebraMap R H)) =
      (G ⊗ Over.mk p).hom := by
    change (π ≫ eqToHom hG) ≫ _ = π ≫ (G).hom
    rw [Category.assoc, ← hGhom]
  have htransport (T T' : Scheme) (h : T = T') (z : Γ(T', ⊤)) :
      (eqToHom h : T ⟶ T').appTop z = (h.symm ▸ z : Γ(T, ⊤)) := by
    subst T'
    simp
  have hscalar (W : Y.Opens) (z : H) :
      (Y.baseRingToStructurePresheaf H).app (op W) z =
        Y.presheaf.map W.leTop.op
          (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) := by
    rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply,
      CommRingCat.ofHom_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    change Y.presheaf.map W.leTop.op
      (qC.appTop ((Scheme.ΓSpecIso (CommRingCat.of H)).inv z)) = _
    rw [show qC = π ≫ eqToHom hG from rfl, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, htransport]
  have hcompare : ∀ U : A, ∃ e : (M U ⊗[R] H) ≃ₗ[R] N U,
      ∀ (s : M U) (z : H),
        e (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z))) •
              (q.pullbackSections E U.1 s) := by
    intro U
    obtain ⟨e, he⟩ := affinePullbackTensorComparison q E U.1 hPB hstruct U.2
    exact ⟨e, fun s z ↦ (he s z).trans
      (congrArg (fun r : Γ(Y, q ⁻¹ᵁ U.1) ↦ r • q.pullbackSections E U.1 s)
        (hscalar (q ⁻¹ᵁ U.1) z))⟩
  choose κ hκ using hcompare
  let F : Y.Modules := (Scheme.Modules.pullback q).obj E
  let Λ : F ⟶ F := (Scheme.Modules.pullbackCongr haq).inv.app E ≫ L.pullbackIso.hom
  let ρ₀ (U : A) : M U →ₗ[R] M U ⊗[R] H :=
    let W := q ⁻¹ᵁ U.1
    let l := (((Scheme.Modules.sectionsBasePresheafFunctor (X := Y) R).map Λ).app (op W)).hom
    (κ U).symm.toLinearMap ∘ₗ l ∘ₗ (κ U).toLinearMap ∘ₗ
      (TensorProduct.mk R (M U) H).flip 1
  have hρ : ∀ (U : A) (s : M U),
      κ U (ρ₀ U s) = Λ.app (q ⁻¹ᵁ U.1) (q.pullbackSections E U.1 s) := by
    intro U s
    change κ U ((κ U).symm (Λ.app _ (κ U (s ⊗ₜ[R] (1 : H))))) = _
    refine (κ U).apply_symm_apply _ |>.trans (congrArg (Λ.app _) ?_)
    exact (hκ U s 1).trans (by rw [← hscalar, map_one, one_smul])
  have hρdef : ∀ (U : A) (s : M U), κ U (ρ₀ U s) =
      L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
          (q.pullbackSections E U.1 s)) := hρ
  have hcoassoc := normalized_affine_coassoc p E L haq κ hκ hGhom hPB hscalar ρ₀ hρdef
  have hcounit := normalizedCounit p E L haq κ hκ hscalar ρ₀ hρdef
  let ρ (U : A) : TauCeti.Comodule R H (M U) := ⟨ρ₀ U, hcoassoc U, hcounit U⟩
  refine ⟨ρ, κ, hκ, ?_, ?_⟩
  · exact hρ
  · intro U V hVU
    let i : V.1 ⟶ U.1 := homOfLE hVU
    let j := (TopologicalSpace.Opens.map q.base).map i
    let rE : M U →ₗ[R] M V :=
      (((Scheme.Modules.sectionsBasePresheafFunctor (X := X) R).obj E).map i.op).hom
    let rF : N U →ₗ[R] N V :=
      (((Scheme.Modules.sectionsBasePresheafFunctor (X := Y) R).obj F).map j.op).hom
    let rT := TensorProduct.map rE (LinearMap.id : H →ₗ[R] H)
    have hres : (κ V).toLinearMap ∘ₗ rT = rF ∘ₗ (κ U).toLinearMap := by
      apply TensorProduct.ext'
      intro s z
      change κ V (rE s ⊗ₜ[R] z) = rF (κ U (s ⊗ₜ[R] z))
      rw [hκ, hκ]
      let f := π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of H)).inv z)
      change (Y.presheaf.map (q ⁻¹ᵁ V.1).leTop.op f) •
        q.pullbackSections E V.1 (E.presheaf.map i.op s) =
          F.presheaf.map j.op
            ((Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op f) • q.pullbackSections E U.1 s)
      have hs := PresheafOfModules.map_smul F.val j.op
        (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op f) (q.pullbackSections E U.1 s)
      refine Eq.trans ?_ hs.symm
      change _ = (Y.presheaf.map j.op (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op f)) •
        F.presheaf.map j.op (q.pullbackSections E U.1 s)
      refine congrArg₂ (fun (a : Γ(Y, q ⁻¹ᵁ V.1)) (b : Γ(F, q ⁻¹ᵁ V.1)) ↦ a • b)
        ?_ (q.pullbackSections_restrict E U.1 i s).symm
      have hmap : Y.presheaf.map (q ⁻¹ᵁ V.1).leTop.op =
          Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op ≫ Y.presheaf.map j.op := by
        rw [← Functor.map_comp]
        rfl
      exact ConcreteCategory.congr_hom hmap f
    let : TauCeti.Comodule R H (M U) := ρ U
    let : TauCeti.Comodule R H (M V) := ρ V
    refine ⟨(show TauCeti.Comodule.Hom R H (M U) (M V) from
      { toLinearMap := rE, map_coact := ?_ }), fun _ ↦ rfl⟩
    apply LinearMap.ext
    intro s
    change rT (ρ₀ U s) = ρ₀ V (rE s)
    apply (κ V).injective
    have h := LinearMap.congr_fun hres (ρ₀ U s)
    change κ V (rT (ρ₀ U s)) = rF (κ U (ρ₀ U s)) at h
    rw [h, hρ, hρ]
    exact (PresheafOfModules.naturality_apply Λ.val j.op
      (q.pullbackSections E U.1 s)).symm.trans
      (congrArg (Λ.app (q ⁻¹ᵁ V.1)) (q.pullbackSections_restrict E U.1 i s))


end

end HodgeAtoms
