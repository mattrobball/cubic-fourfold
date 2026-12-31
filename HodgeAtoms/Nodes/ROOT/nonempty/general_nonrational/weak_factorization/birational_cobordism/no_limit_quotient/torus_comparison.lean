module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point

/-!
# The multiplicative group and the rank-one split torus

The standard morphism from the multiplicative group to the rank-one split torus is an isomorphism
that preserves the coordinate of a rational point, and the translation by a unit `u` multiplies a
function of weight `d` by `u ^ d`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti (FGCommGrpCat)
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable (K : Type) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- The standard morphism from the multiplicative group to the rank-one split torus is an
isomorphism. -/
theorem isIso_gmToSplit : IsIso (gmHom) := by
  let M := TauCeti.SplitTorus.characterGroup (Fin 1)
  let ψ : M ≃* Multiplicative ℤ := ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative
  let e : M ≃* ULift (Multiplicative ℤ) := ψ.trans MulEquiv.ulift.symm
  let f : M ⟶ multiplicativeCharacterGroup := FGCommGrpCat.ofHom e.toMonoidHom
  let g : multiplicativeCharacterGroup ⟶ M := FGCommGrpCat.ofHom e.symm.toMonoidHom
  have hfg : f ≫ g = 𝟙 _ := by
    apply FGCommGrpCat.hom_ext
    exact MonoidHom.ext fun m => e.symm_apply_apply m
  have hgf : g ≫ f = 𝟙 _ := by
    apply FGCommGrpCat.hom_ext
    exact MonoidHom.ext fun m => e.apply_symm_apply m
  have h : gmHom = groupSchemeMap K f := by
    rw [TauCeti.SplitTorus.cocharacterGroupSchemeMap_def, cocharacterGroupSchemeMap_def]
    rfl
  rw [h]
  exact ⟨groupSchemeMap K g, by rw [← groupSchemeMap_comp, hgf, groupSchemeMap_id],
    by rw [← groupSchemeMap_comp, hfg, groupSchemeMap_id]⟩

/-- The standard morphism from the multiplicative group to the rank-one split torus sends the
rational point with coordinate `u` to the rational point with coordinate `u`. -/
theorem gmToSplit_unitPoint (t : 𝟙_ (Over 𝐒) ⟶ (multiplicativeGroupScheme K).X) (u : Kˣ)
    (ht : multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
      (toUnit (Scheme.asOver (Spec (CommRingCat.of K)) 𝐒) ≫ t) = u) :
    t ≫ (gmHom).hom.hom = pointsEquiv.symm u := by
  apply (pointsEquiv (R := K)).injective
  rw [MulEquiv.apply_symm_apply]
  have h1 := schemePointsMulEquiv_baseIso_pointsEquiv_symm (R := K)
    (pointsEquiv (t ≫ (gmHom).hom.hom))
  rw [MulEquiv.symm_apply_apply, ← Category.assoc,
    TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap] at h1
  have h2 : (baseIso (R := K)).hom = toUnit _ := Subsingleton.elim _ _
  have h3 : TauCeti.SplitTorus.cocharEquiv ψ₁ 0 = 1 := by
    rw [TauCeti.SplitTorus.cocharEquiv_apply]
    change (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)) (Finsupp.single 0 1)) = 1
    rw [Finsupp.linearEquivFunOnFinite_single]
    exact Pi.single_eq_same (M := fun _ : Fin 1 => ℤ) 0 1
  rw [h2, ht, h3, zpow_one] at h1
  exact h1.symm

/-- Let the multiplicative group act through the rank-one split torus. Translation by its rational
point with coordinate `u` is the translation by `u`. -/
theorem translation_gmToSplit {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (t : 𝟙_ (Over 𝐒) ⟶ (multiplicativeGroupScheme K).X) (u : Kˣ)
    (ht : multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
      (toUnit (Scheme.asOver (Spec (CommRingCat.of K)) 𝐒) ≫ t) = u) :
    let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
    (TauCeti.translation (Over.mk v) t).hom = (translation v u).hom := by
  intro act
  have h1 : (TauCeti.translation (Over.mk v) t).hom =
      lift (toUnit (Over.mk v) ≫ t) (𝟙 (Over.mk v)) ≫
        (gmHom).hom.hom ▷ Over.mk v ≫ γ[(TauCeti.SplitTorus.groupScheme K (Fin 1)).X, Over.mk v] := by
    rw [← Category.id_comp (TauCeti.translation (Over.mk v) t).hom, TauCeti.comp_translation_hom,
      Hom.smul_def]
    rfl
  have h2 : (translation v u).hom = lift (toUnit (Over.mk v) ≫ pointsEquiv.symm u)
      (𝟙 (Over.mk v)) ≫ γ[(TauCeti.SplitTorus.groupScheme K (Fin 1)).X, Over.mk v] := by
    rw [translation_eq, ← Category.id_comp (TauCeti.translation (Over.mk v) _).hom,
      TauCeti.comp_translation_hom, Hom.smul_def]
  rw [h1, h2, lift_whiskerRight_assoc, Category.assoc, gmToSplit_unitPoint K t u ht]

/-- Let the multiplicative group act on an affine scheme `V`, and let `t` be its rational point with
coordinate `u`. The translation by `t` multiplies a function of weight `d` by the constant
`u ^ d`. -/
theorem translation_unitPoint_appTop (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [ModObj (multiplicativeGroupScheme K).X V]
    (t : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ (multiplicativeGroupScheme K).X) (u : Kˣ)
    (ht : ∀ (C : Type) [CommRing C] [Algebra K C],
      multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) (Spec (CommRingCat.of K))) ≫ t) =
        Units.map (algebraMap K C).toMonoidHom u) {d : ℤ} {a : Γ(V.left, ⊤)}
    (ha : IsWeightFunction K V d a) :
    (TauCeti.translation V t).hom.left.appTop a =
      V.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((u ^ d : Kˣ) : K)) * a := by
  obtain ⟨C, _, _, ⟨κ⟩⟩ := exists_specOver_iso K V
  let c : C := (Scheme.ΓSpecIso (CommRingCat.of C)).hom (κ.hom.left.appTop a)
  have hc : κ.hom.left.appTop a = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of C)).hom_inv_id _).symm
  have h2 := isWeightFunction_iff.mp ha C (toUnit _ ≫ t) κ.hom c hc
  have h3 : κ.hom ≫ (TauCeti.translation V t).hom =
      (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ t) • κ.hom := by
    rw [TauCeti.comp_translation_hom]
  have hbij : Function.Injective κ.hom.left.appTop := by
    have : IsIso κ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map κ.hom))
    have : IsIso κ.hom.left.appTop := inferInstanceAs (IsIso (Scheme.Γ.map κ.hom.left.op))
    exact (asIso κ.hom.left.appTop).commRingCatIsoToRingEquiv.injective
  apply hbij
  have h4 : κ.hom.left.appTop ((TauCeti.translation V t).hom.left.appTop a) =
      (κ.hom ≫ (TauCeti.translation V t).hom).left.appTop a := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have h5 : κ.hom.left.appTop (V.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv
      ((u ^ d : Kˣ) : K))) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
        (algebraMap K C ((u ^ d : Kˣ) : K)) := by
    have h6 : κ.hom.left ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap K C)) := Over.w κ.hom
    have h7 : κ.hom.left.appTop (V.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv
        ((u ^ d : Kˣ) : K))) = (κ.hom.left ≫ V.hom).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((u ^ d : Kˣ) : K)) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [h7, h6]
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K C))) _).symm
  rw [h4, h3, h2, ht C]
  refine Eq.trans ?_ (map_mul _ _ _).symm
  rw [h5, hc]
  refine Eq.trans ?_ (map_mul (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom _ _)
  congr 2
  rw [← map_zpow]
  rfl

/-- Let the multiplicative group act on an affine scheme through the rank-one split torus. The
translation by `u` multiplies a function of weight `d` by the constant `u ^ d`. -/
theorem translation_appTop_of_isWeightFunction {V : Scheme} [IsAffine V]
    (v : V ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] (u : Kˣ) {d : ℤ}
    {a : Γ(V, ⊤)}
    (ha : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      IsWeightFunction K (Over.mk v) d a) :
    (translation v u).hom.left.appTop a =
      v.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((u ^ d : Kˣ) : K)) * a := by
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  obtain ⟨t, ht, -⟩ := exists_groupPoint_of_unit K u
  have hV : IsAffine (Over.mk v).left := ‹IsAffine V›
  rw [← translation_gmToSplit K v t u ((ht K).trans (Units.ext rfl))]
  exact translation_unitPoint_appTop K (Over.mk v) t u ht ha

end

end HodgeAtoms
